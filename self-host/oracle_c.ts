#!/usr/bin/env bun
import * as child from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

const ROOT = path.resolve(import.meta.dir, "..");
const MAX_RSS_BYTES = 2 * 1024 * 1024 * 1024; // 2 GiB hard RSS cap
const MAX_AS_BYTES = 24 * 1024 * 1024 * 1024; // 24 GiB virtual cap (allows BendRT initial virtual reservation, blocks unbounded growth)

function arg(flag: string, def = ""): string {
  const i = process.argv.indexOf(flag);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1]! : def;
}

const suite = arg("--suite", "compile");
const bin = arg("--bin", "/dev/shm/sh-c-bin");
const workers = Math.min(4, Math.max(1, Number(arg("--workers", "2"))));
const limit = Number(arg("--limit", "0"));
const filter = arg("--filter", "");
const optFlag = arg("--opt", "-O1");

function listTests(s: string): string[] {
  const dirs =
    s === "all"
      ? ["tests/compile", "tests/base", "tests/io"]
      : s.split(",").map((x) => (x.includes("/") ? x : `tests/${x}`));
  const out: string[] = [];
  for (const d of dirs) {
    const abs = path.resolve(ROOT, d);
    if (!fs.existsSync(abs)) continue;
    for (const f of fs.readdirSync(abs).sort()) {
      if (f.endsWith(".bend")) out.push(path.join(d, f));
    }
  }
  const filtered = filter ? out.filter((f) => f.includes(filter)) : out;
  return limit > 0 ? filtered.slice(0, limit) : filtered;
}

type RunRes = {
  status: number | null;
  stdout: string;
  stderr: string;
  ms: number;
  oom: boolean;
  timedOut: boolean;
};

function readRssBytes(pid: number): number {
  try {
    const parts = fs.readFileSync(`/proc/${pid}/statm`, "utf8").trim().split(/\s+/);
    return Number(parts[1] ?? "0") * 4096;
  } catch {
    return 0;
  }
}

function runAsync(cmd: string, args: string[], timeoutMs: number, rssCapBytes = 0): Promise<RunRes> {
  return new Promise((resolve) => {
    const t0 = performance.now();
    const usePrlimit = rssCapBytes > 0;
    const realCmd = usePrlimit ? "prlimit" : cmd;
    const realArgs = usePrlimit ? [`--as=${MAX_AS_BYTES}`, "--", cmd, ...args] : args;
    const p = child.spawn(realCmd, realArgs, {
      cwd: ROOT,
      stdio: ["ignore", "pipe", "pipe"],
    });
    const outChunks: Buffer[] = [];
    const errChunks: Buffer[] = [];
    let outLen = 0;
    let errLen = 0;
    const maxBuf = 16 * 1024 * 1024;
    p.stdout.on("data", (d: Buffer) => {
      if (outLen < maxBuf) { outChunks.push(d); outLen += d.length; }
    });
    p.stderr.on("data", (d: Buffer) => {
      if (errLen < maxBuf) { errChunks.push(d); errLen += d.length; }
    });

    let oom = false;
    let timedOut = false;
    const timer = setTimeout(() => {
      timedOut = true;
      try { p.kill("SIGKILL"); } catch {}
    }, timeoutMs);

    const rssTimer = rssCapBytes > 0 && p.pid ? setInterval(() => {
      if (p.pid && readRssBytes(p.pid) > rssCapBytes) {
        oom = true;
        try { p.kill("SIGKILL"); } catch {}
      }
    }, 25) : null;

    p.on("close", (code) => {
      clearTimeout(timer);
      if (rssTimer) clearInterval(rssTimer);
      resolve({
        status: code,
        stdout: Buffer.concat(outChunks).toString("utf8"),
        stderr: Buffer.concat(errChunks).toString("utf8"),
        ms: performance.now() - t0,
        oom,
        timedOut,
      });
    });
    p.on("error", (err) => {
      clearTimeout(timer);
      if (rssTimer) clearInterval(rssTimer);
      resolve({ status: -1, stdout: "", stderr: String(err), ms: performance.now() - t0, oom, timedOut });
    });
  });
}

async function ccCompile(cPath: string, binPath: string): Promise<{ ok: boolean; err: string }> {
  const c = fs.readFileSync(cPath, "utf8");
  const libs: string[] = [];
  if (c.includes("#include <X11/")) libs.push("-lX11", "-ldl");
  if (c.includes("#include <alsa/")) libs.push("-lasound");
  const r = await runAsync("clang-19", ["-std=c11", optFlag, cPath, "-lpthread", "-lm", ...libs, "-o", binPath], 30000);
  return { ok: r.status === 0, err: (r.stderr || r.stdout).slice(0, 600) };
}

type Res = {
  file: string;
  kind: "PASS" | "SKIP_REF" | "ERR_EMIT" | "ERR_OOM" | "ERR_CC" | "DIFF" | "TIMEOUT";
  detail?: string;
  refEmitMs: number;
  shEmitMs: number;
};

async function testOne(relFile: string, wid: number): Promise<Res> {
  const pfx = `/dev/shm/sh-c-ora-${process.pid}-${wid}`;
  const refC = `${pfx}-ref.c`;
  const refBin = `${pfx}-ref`;
  const shC = `${pfx}-sh.c`;
  const shBin = `${pfx}-sh`;
  const cleanup = () => {
    for (const p of [refC, refBin, shC, shBin]) {
      try { fs.unlinkSync(p); } catch {}
    }
  };
  try {
    const refEmit = await runAsync(process.execPath, ["bend2/main.ts", relFile, "-o", refC], 20000);
    if (refEmit.status !== 0 || !fs.existsSync(refC)) {
      return { file: relFile, kind: "SKIP_REF", detail: "ref emit failed", refEmitMs: refEmit.ms, shEmitMs: 0 };
    }
    const refCC = await ccCompile(refC, refBin);
    if (!refCC.ok) {
      return { file: relFile, kind: "SKIP_REF", detail: "ref cc failed", refEmitMs: refEmit.ms, shEmitMs: 0 };
    }
    const refRun = await runAsync(refBin, [], 8000, MAX_RSS_BYTES);
    if (refRun.timedOut || refRun.oom || refRun.status === null) {
      return { file: relFile, kind: "SKIP_REF", detail: "ref timeout/oom", refEmitMs: refEmit.ms, shEmitMs: 0 };
    }

    const shEmit = await runAsync(bin, ["--to-c", relFile, "-o", shC], 10000, MAX_RSS_BYTES);
    if (shEmit.oom) {
      return { file: relFile, kind: "ERR_OOM", detail: "sh-c-bin exceeded 2GB RSS during emit", refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    if (shEmit.timedOut) {
      return { file: relFile, kind: "TIMEOUT", detail: "sh-c-bin timed out (>10s) during emit", refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    if (shEmit.status !== 0 || !fs.existsSync(shC)) {
      return { file: relFile, kind: "ERR_EMIT", detail: (shEmit.stderr || shEmit.stdout).slice(0, 300), refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    const shCC = await ccCompile(shC, shBin);
    if (!shCC.ok) {
      return { file: relFile, kind: "ERR_CC", detail: shCC.err, refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    const shRun = await runAsync(shBin, [], 8000, MAX_RSS_BYTES);
    if (shRun.oom) {
      return { file: relFile, kind: "ERR_OOM", detail: "sh bin exceeded 2GB RSS at runtime", refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    if (shRun.timedOut || shRun.status === null) {
      return { file: relFile, kind: "TIMEOUT", detail: "sh bin timeout", refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    if (shRun.status !== refRun.status || shRun.stdout !== refRun.stdout) {
      const detail = `exit ref=${refRun.status} sh=${shRun.status} | refOut=${JSON.stringify(refRun.stdout.slice(0, 120))} | shOut=${JSON.stringify(shRun.stdout.slice(0, 120))} | shErr=${JSON.stringify(shRun.stderr.slice(0, 120))}`;
      return { file: relFile, kind: "DIFF", detail, refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    return { file: relFile, kind: "PASS", refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
  } finally {
    cleanup();
  }
}

async function main() {
  const files = listTests(suite);
  const results: Res[] = [];
  let idx = 0;

  async function worker(wid: number) {
    while (true) {
      const i = idx++;
      if (i >= files.length) break;
      const r = await testOne(files[i]!, wid);
      results.push(r);
    }
  }

  await Promise.all(Array.from({ length: Math.min(workers, files.length) }, (_, w) => worker(w)));
  results.sort((a, b) => a.file.localeCompare(b.file));

  const counts = { PASS: 0, SKIP_REF: 0, ERR_EMIT: 0, ERR_OOM: 0, ERR_CC: 0, DIFF: 0, TIMEOUT: 0 };
  for (const r of results) counts[r.kind]++;
  const active = results.length - counts.SKIP_REF;
  console.log(`Suite: ${suite} | Total: ${results.length} | Active: ${active} | PASS: ${counts.PASS}/${active} | SKIP_REF: ${counts.SKIP_REF} | ERR_EMIT: ${counts.ERR_EMIT} | ERR_OOM: ${counts.ERR_OOM} | ERR_CC: ${counts.ERR_CC} | DIFF: ${counts.DIFF} | TIMEOUT: ${counts.TIMEOUT}`);

  const passRes = results.filter((r) => r.kind === "PASS");
  if (passRes.length > 0) {
    const refAvg = passRes.reduce((s, r) => s + r.refEmitMs, 0) / passRes.length;
    const shAvg = passRes.reduce((s, r) => s + r.shEmitMs, 0) / passRes.length;
    console.log(`Emit C avg ms: ref=${refAvg.toFixed(1)}ms sh=${shAvg.toFixed(1)}ms (${(refAvg / Math.max(0.1, shAvg)).toFixed(2)}x)`);
  }

  const fails = results.filter((r) => r.kind !== "PASS" && r.kind !== "SKIP_REF");
  for (const f of fails.slice(0, 30)) {
    console.log(`[${f.kind}] ${f.file}: ${f.detail}`);
  }
  if (fails.length > 30) console.log(`... and ${fails.length - 30} more failures`);
  if (fails.length > 0) process.exit(1);
}

main();
