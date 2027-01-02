#!/usr/bin/env bun
// Differential Runtime Oracle for Pure Bend 2 JS Backend (proto/sh-emit-js)
// Compiles and executes tests/compile/*.bend, tests/base/*.bend, and non-interactive/non-network
// tests/io/*.bend via BOTH:
//   Reference: bun bend2/main.ts <file> -o <ref.js> -> bun <ref.js>
//   Ours:      /dev/shm/sh-js-bin --to-js --base bend2/base.bend <file> -> bun <ours.js>
// Compares exact stdout + exit code!

import * as child from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

const ROOT = path.resolve(import.meta.dir, "..");

function arg(flag: string, def = ""): string {
  const i = process.argv.indexOf(flag);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1]! : def;
}

const BIN = arg("--bin", "/dev/shm/sh-js-bin");
const WORKERS = Math.min(4, Math.max(1, Number(arg("--workers", "4"))));
const SUITE = arg("--suite", "all"); // compile | base | io | all
const TIMEOUT_MS = Number(arg("--timeout", "15000"));
const FILTER = arg("--filter", "");
const TMP_DIR = "/dev/shm/sh-js-oracle";

fs.mkdirSync(TMP_DIR, { recursive: true });

// Patterns in tests/io/* that require GUI/window/audio/mic/network/interactive/bundle/build-subprocess
const SKIP_IO_RE = /(?:window_|audio_|mic_|tcp_|udp_|net_|bundle_|build_stop|stdin|tty|sigpipe|process_run|sleep|now|zone|random|thread_count)/i;

function listSuite(dir: string): string[] {
  const abs = path.join(ROOT, dir);
  if (!fs.existsSync(abs)) return [];
  return fs
    .readdirSync(abs)
    .filter((f) => f.endsWith(".bend"))
    .sort()
    .map((f) => path.join(dir, f));
}

function shouldSkipIo(rel: string): string | null {
  const base = path.basename(rel);
  if (SKIP_IO_RE.test(base)) return "interactive/network/nondeterministic";
  const src = fs.readFileSync(path.join(ROOT, rel), "utf8");
  if (/(?:Window\.|Audio\.|Mic\.|Tcp\.|Udp\.|IO\.now|IO\.random|IO\.sleep|IO\.zone|IO\.thread_count|Process\.run)/.test(src)) {
    return "uses window/audio/net/nondeterministic IO";
  }
  return null;
}

type RunResult = {
  ok: boolean;
  code: number;
  stdout: string;
  stderr: string;
  ms: number;
  timedOut: boolean;
};

function spawnCap(cmd: string, args: string[], cwd: string, timeoutMs: number): RunResult {
  const t0 = performance.now();
  const r = child.spawnSync(cmd, args, {
    cwd,
    env: { ...process.env, BEND_NO_TELEMETRY: "1" },
    encoding: "utf8",
    timeout: timeoutMs,
    maxBuffer: 16 * 1024 * 1024,
  });
  const ms = performance.now() - t0;
  const timedOut = (r.error as any)?.code === "ETIMEDOUT";
  return {
    ok: !timedOut && r.status === 0,
    code: r.status ?? (timedOut ? 124 : 1),
    stdout: r.stdout ?? "",
    stderr: r.stderr ?? "",
    ms,
    timedOut,
  };
}

type TestOutcome = {
  file: string;
  suite: string;
  status: "pass" | "ref_skip" | "skip" | "fail";
  reason?: string;
  refCompileMs?: number;
  ourCompileMs?: number;
};

async function testOne(file: string, suite: string, wid: number): Promise<TestOutcome> {
  if (suite === "io") {
    const sk = shouldSkipIo(file);
    if (sk) return { file, suite, status: "skip", reason: sk };
  }
  const refJs = path.join(TMP_DIR, `ref_${wid}.js`);
  const ourJs = path.join(TMP_DIR, `our_${wid}.js`);
  const bunBin = process.execPath;

  const refComp = spawnCap(bunBin, ["bend2/main.ts", file, "-o", refJs], ROOT, TIMEOUT_MS);
  if (!refComp.ok) {
    // Expected compile-error / type-error / unrunnable test in upstream bend2
    return {
      file,
      suite,
      status: "ref_skip",
      reason: refComp.timedOut ? "ref compile timeout" : refComp.stderr.split("\n")[0]?.slice(0, 120) || "ref compile err",
    };
  }

  const refRun = spawnCap(bunBin, [refJs], ROOT, TIMEOUT_MS);
  if (refRun.timedOut) {
    return { file, suite, status: "skip", reason: "ref run timeout" };
  }

  const ourComp = spawnCap(BIN, ["--to-js", "--base", "bend2/base.bend", file], ROOT, TIMEOUT_MS);
  if (!ourComp.ok) {
    return {
      file,
      suite,
      status: "fail",
      reason: `our compile failed (exit ${ourComp.code}): ${ourComp.stderr.slice(0, 200) || ourComp.stdout.slice(0, 200)}`,
      refCompileMs: refComp.ms,
      ourCompileMs: ourComp.ms,
    };
  }
  fs.writeFileSync(ourJs, ourComp.stdout);

  const ourRun = spawnCap(bunBin, [ourJs], ROOT, TIMEOUT_MS);
  if (ourRun.timedOut) {
    return {
      file,
      suite,
      status: "fail",
      reason: "our JS run timed out",
      refCompileMs: refComp.ms,
      ourCompileMs: ourComp.ms,
    };
  }

  if (ourRun.code !== refRun.code) {
    return {
      file,
      suite,
      status: "fail",
      reason: `exit code mismatch: ref=${refRun.code} ours=${ourRun.code} | ref_err=${JSON.stringify(refRun.stderr.slice(0, 120))} our_err=${JSON.stringify(ourRun.stderr.slice(0, 120))}`,
      refCompileMs: refComp.ms,
      ourCompileMs: ourComp.ms,
    };
  }
  if (ourRun.stdout !== refRun.stdout) {
    return {
      file,
      suite,
      status: "fail",
      reason: `stdout mismatch: ref=${JSON.stringify(refRun.stdout.slice(0, 120))} ours=${JSON.stringify(ourRun.stdout.slice(0, 120))}`,
      refCompileMs: refComp.ms,
      ourCompileMs: ourComp.ms,
    };
  }

  return {
    file,
    suite,
    status: "pass",
    refCompileMs: refComp.ms,
    ourCompileMs: ourComp.ms,
  };
}

async function main() {
  const suites = SUITE === "all" ? ["compile", "base", "io"] : [SUITE];
  const jobs: { file: string; suite: string }[] = [];
  for (const s of suites) {
    for (const f of listSuite(`tests/${s}`)) {
      if (FILTER && !f.includes(FILTER)) continue;
      jobs.push({ file: f, suite: s });
    }
  }

  const results: TestOutcome[] = new Array(jobs.length);
  let nextIdx = 0;

  async function worker(wid: number) {
    while (true) {
      const idx = nextIdx++;
      if (idx >= jobs.length) break;
      const job = jobs[idx]!;
      results[idx] = await testOne(job.file, job.suite, wid);
    }
  }

  await Promise.all(Array.from({ length: WORKERS }, (_, i) => worker(i)));

  const bySuite: Record<string, { total: number; pass: number; ref_skip: number; skip: number; fail: number }> = {};
  const fails: TestOutcome[] = [];
  for (const r of results) {
    const st = (bySuite[r.suite] ??= { total: 0, pass: 0, ref_skip: 0, skip: 0, fail: 0 });
    st.total++;
    st[r.status]++;
    if (r.status === "fail") fails.push(r);
  }

  for (const [s, st] of Object.entries(bySuite)) {
    const runnable = st.pass + st.fail;
    console.log(`[${s}] runnable=${st.pass}/${runnable} pass=${st.pass} fail=${st.fail} ref_err=${st.ref_skip} skipped=${st.skip} total=${st.total}`);
  }
  const totPass = results.filter((r) => r.status === "pass").length;
  const totFail = fails.length;
  console.log(`TOTAL runnable=${totPass}/${totPass + totFail} fail=${totFail}`);

  if (fails.length > 0) {
    console.log("\nFAILURES:");
    for (const f of fails.slice(0, 40)) {
      console.log(`  FAIL ${f.file}: ${f.reason}`);
    }
    if (fails.length > 40) console.log(`  ... and ${fails.length - 40} more`);
    process.exit(1);
  }
}

await main();
