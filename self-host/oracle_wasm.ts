#!/usr/bin/env bun
// Differential Runtime Oracle & Native WASM32 Runner for Pure Bend 2 WASM Backend (--to-wasm)
// Modes:
//   bun self-host/oracle_wasm.ts --run <file.wasm>                  (execute a .wasm module directly)
//   bun self-host/oracle_wasm.ts --bench <file1.bend> [...]         (benchmark emit & exec vs JS)
//   bun self-host/oracle_wasm.ts [--suite compile,base] [--workers 2] [--bin /dev/shm/sh-wasm-bin]

import * as child from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";

const ROOT = path.resolve(import.meta.dir, "..");
const MAX_RSS_BYTES = 2 * 1024 * 1024 * 1024;
const MAX_AS_BYTES = 24 * 1024 * 1024 * 1024;

// ---- Exact Bend2 F32 Helpers (matching bend2/RuntimeJS) ----

const f32Buf = new ArrayBuffer(4);
const f32View = new Float32Array(f32Buf);
const u32View = new Uint32Array(f32Buf);

function f32_bits(x: number): number {
  f32View[0] = x;
  return u32View[0]!;
}

function f32_from_bits(u: number): number {
  u32View[0] = u >>> 0;
  return f32View[0]!;
}

function f32_round(s: string): number {
  const d = Number(s);
  const a = Math.abs(d);
  const f = Math.fround(a);
  const g = 2 * a - Math.min(f, 340282366920938500000000000000000000000);
  if (g === f || Math.fround(g) !== g || g === 1 / 0) return Math.sign(d) * f;
  let k = 0;
  while ((a * 2 ** k) % 1 !== 0) k += 1;
  const m = /(\d*)\.?(\d*)(?:e([+-]?[\d]+))?$/i.exec(s);
  if (!m) return Math.sign(d) * f;
  const i = m[1] ?? "";
  const r = m[2] ?? "";
  const e = m[3];
  const n = Number(e ?? 0) - r.length;
  const x = BigInt(i + r) * 2n ** BigInt(k) * 10n ** BigInt(Math.max(n, 0));
  const y = BigInt(a * 2 ** k) * 10n ** BigInt(Math.max(-n, 0));
  return Math.sign(d) * (x === y || (x > y) !== (g > f) ? f : g);
}

function f32_show(x: number): string {
  let s = "nan";
  for (let p = 1; x === x && p <= 9 && f32_round(s) !== x; p += 1) {
    s = String(Number(x.toExponential(p - 1)));
  }
  return (Object.is(x, -0) ? "-0" : s).replace("Infinity", "inf");
}

function show_f32(x: number): string {
  const s = f32_show(x);
  if (/[.ni]/.test(s)) return s;
  const e = s.indexOf("e");
  return e >= 0 ? s.slice(0, e) + ".0" + s.slice(e) : s + ".0";
}

function f32_read(s: string): number | null {
  const re = /^[\t\n\v\f\r ]*[+-]?((\d+(?:\.\d*)?|\.\d+)(e[+-]?\d+)?|inf(inity)?|nan)$/i;
  return re.test(s) ? f32_round(s.replace(/inf\w*/i, "Infinity")) : null;
}

function cpToChar(cp: number): string {
  const u = cp >>> 0;
  if (u < 0xd800 || (u >= 0xe000 && u <= 0x10ffff)) return String.fromCodePoint(u);
  return "\uFFFD";
}

// ---- Native WASM32 Execution Harness ----

export async function runWasmBytes(bytes: Uint8Array): Promise<{ code: number; stdout: string; stderr: string; ms: number }> {
  let mem: WebAssembly.Memory | null = null;
  const outParts: string[] = [];
  const errParts: string[] = [];

  function readU32Str(ptr: number, len: number): string {
    const view = new Uint32Array(mem!.buffer, ptr >>> 0, len >>> 0);
    let s = "";
    for (let i = 0; i < view.length; i++) s += cpToChar(view[i]!);
    return s;
  }

  function writeU32Str(s: string, dst: number): number {
    const cps: number[] = [];
    for (const ch of s) cps.push(ch.codePointAt(0)!);
    const view = new Uint32Array(mem!.buffer, dst >>> 0, cps.length);
    for (let i = 0; i < cps.length; i++) view[i] = cps[i]!;
    return cps.length;
  }

  const imports: WebAssembly.Imports = {
    env: {
      out_cp(cp: number) {
        outParts.push(cpToChar(cp));
      },
      err_cp(cp: number) {
        errParts.push(cpToChar(cp));
      },
      out_flush() {},
      out_f32(bits: number) {
        outParts.push(show_f32(f32_from_bits(bits >>> 0)));
      },
      f32_show(bits: number, dst: number): number {
        return writeU32Str(f32_show(f32_from_bits(bits >>> 0)), dst);
      },
      f32_read(ptr: number, len: number): bigint {
        const s = readU32Str(ptr, len);
        const v = f32_read(s);
        if (v === null) return 0n;
        return (1n << 32n) | BigInt(f32_bits(v));
      },
      f32_exp(x: number) { return Math.fround(Math.exp(x)); },
      f32_log(x: number) { return Math.fround(Math.log(x)); },
      f32_log2(x: number) { return Math.fround(Math.log2(x)); },
      f32_log10(x: number) { return Math.fround(Math.log10(x)); },
      f32_sin(x: number) { return Math.fround(Math.sin(x)); },
      f32_cos(x: number) { return Math.fround(Math.cos(x)); },
      f32_tan(x: number) { return Math.fround(Math.tan(x)); },
      f32_asin(x: number) { return Math.fround(Math.asin(x)); },
      f32_acos(x: number) { return Math.fround(Math.acos(x)); },
      f32_atan(x: number) { return Math.fround(Math.atan(x)); },
      f32_sinh(x: number) { return Math.fround(Math.sinh(x)); },
      f32_cosh(x: number) { return Math.fround(Math.cosh(x)); },
      f32_tanh(x: number) { return Math.fround(Math.tanh(x)); },
      f32_atan2(x: number, y: number) { return Math.fround(Math.atan2(x, y)); },
      f32_pow(x: number, y: number) {
        return x === 1 || (x === -1 && Math.abs(y) === Infinity) ? 1 : Math.fround(Math.pow(x, y));
      },
      f32_mod(x: number, y: number) { return Math.fround(x % y); },
      now(): bigint {
        return BigInt(Math.floor(performance.now()));
      },
      trap(code: number) {
        if (code === 1) throw "bend: a Nat past the largest immediate 2^48-1";
        if (code === 2) throw "bend: an array past the deepest block class 31 (depth + log2 words per cell)";
        throw "bend: runtime fail-stop";
      },
      file_open(pPtr: number, pLen: number, mPtr: number, mLen: number): number {
        const pView = new Uint32Array(mem!.buffer, pPtr >>> 0, pLen >>> 0);
        for (let i = 0; i < pView.length; i++) {
          if (pView[i] === 0) return -84;
        }
        const filePath = readU32Str(pPtr, pLen);
        const mode = readU32Str(mPtr, mLen);
        if (!["r", "r+", "w", "a", "x"].includes(mode)) return -22;
        try {
          return fs.openSync(filePath, mode === "x" ? "wx" : mode, 0o644);
        } catch (e: any) {
          return -(Math.abs(e?.errno ?? 2));
        }
      },
      file_close(fd: number) {
        try { fs.closeSync(fd); } catch {}
      },
      errno_str(code: number, dst: number): number {
        const msgs: Record<number, string> = {
          2: "No such file or directory",
          13: "Permission denied",
          17: "File exists",
          21: "Is a directory",
          22: "Invalid argument",
          84: "Invalid or incomplete multibyte or wide character",
        };
        return writeU32Str(msgs[code] ?? `errno ${code}`, dst);
      },
    },
  };

  const t0 = performance.now();
  const { instance } = await WebAssembly.instantiate(bytes, imports);
  mem = instance.exports.memory as WebAssembly.Memory;
  const mainFn = instance.exports.main as () => number;
  try {
    const code = mainFn() | 0;
    return { code, stdout: outParts.join(""), stderr: errParts.join(""), ms: performance.now() - t0 };
  } catch (e: any) {
    const msg = typeof e === "string" ? e : (e instanceof RangeError ? "bend: memory fault (machine stack overflow?)" : String(e));
    errParts.push(msg + "\n");
    return { code: 1, stdout: outParts.join(""), stderr: errParts.join(""), ms: performance.now() - t0 };
  }
}

// ---- Subprocess Runner with 2 GiB RSS Watchdog + Timeout ----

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
      env: { ...process.env, BEND_NO_TELEMETRY: "1" },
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

function arg(flag: string, def = ""): string {
  const i = process.argv.indexOf(flag);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1]! : def;
}

// ---- --run Mode (standalone WASM executor) ----

if (process.argv.includes("--run")) {
  const wasmPath = arg("--run");
  const bytes = new Uint8Array(fs.readFileSync(wasmPath));
  if (!WebAssembly.validate(bytes)) {
    process.stderr.write("INVALID WASM\n");
    process.exit(99);
  }
  const r = await runWasmBytes(bytes);
  if (r.stdout) process.stdout.write(r.stdout);
  if (r.stderr) process.stderr.write(r.stderr);
  process.exit(r.code);
}

// ---- --bench Mode ----

if (process.argv.includes("--bench")) {
  const bin = arg("--bin", "/dev/shm/sh-wasm-bin");
  const idx = process.argv.indexOf("--bench");
  const files = process.argv.slice(idx + 1).filter((a) => !a.startsWith("--") && a !== bin);
  for (const f of files) {
    const pfx = `/dev/shm/sh-wasm-bench-${process.pid}`;
    const refJs = `${pfx}-ref.js`;
    const wasmFile = `${pfx}.wasm`;
    try {
      const refEmit = await runAsync(process.execPath, ["bend2/main.ts", f, "-o", refJs], 20000);
      const refRun = await runAsync(process.execPath, [refJs], 10000);
      const shEmit = await runAsync(bin, ["--to-wasm", "--base", "bend2/base.bend", "-o", wasmFile, f], 10000, MAX_RSS_BYTES);
      const bytes = new Uint8Array(fs.readFileSync(wasmFile));
      const valid = WebAssembly.validate(bytes);
      // Warmup + timed in-process WASM run
      await runWasmBytes(bytes);
      const runs = 5;
      let wasmMs = 0;
      let wasmOut = "";
      for (let i = 0; i < runs; i++) {
        const r = await runWasmBytes(bytes);
        wasmMs += r.ms;
        wasmOut = r.stdout;
      }
      wasmMs /= runs;
      const parity = wasmOut === refRun.stdout;
      console.log(`${f}: valid=${valid} parity=${parity} size=${bytes.length}B | emit: js=${refEmit.ms.toFixed(1)}ms wasm=${shEmit.ms.toFixed(1)}ms | run: js=${refRun.ms.toFixed(1)}ms wasm=${wasmMs.toFixed(2)}ms`);
    } finally {
      try { fs.unlinkSync(refJs); } catch {}
      try { fs.unlinkSync(wasmFile); } catch {}
    }
  }
  process.exit(0);
}

// ---- Differential Oracle Mode ----

const suite = arg("--suite", "compile,base");
const bin = arg("--bin", "/dev/shm/sh-wasm-bin");
const workers = Math.min(2, Math.max(1, Number(arg("--workers", "2"))));
const filter = arg("--filter", "");
const limit = Number(arg("--limit", "0"));

function listTests(s: string): { file: string; suite: string }[] {
  const dirs = s.split(",").map((x) => x.trim()).filter(Boolean);
  const out: { file: string; suite: string }[] = [];
  for (const d of dirs) {
    const relDir = d.includes("/") ? d : `tests/${d}`;
    const abs = path.resolve(ROOT, relDir);
    if (!fs.existsSync(abs)) continue;
    for (const f of fs.readdirSync(abs).sort()) {
      if (f.endsWith(".bend")) out.push({ file: path.join(relDir, f), suite: d });
    }
  }
  const filtered = filter ? out.filter((x) => x.file.includes(filter)) : out;
  return limit > 0 ? filtered.slice(0, limit) : filtered;
}

type Res = {
  file: string;
  suite: string;
  kind: "PASS" | "SKIP_REF" | "ERR_EMIT" | "ERR_INVALID" | "ERR_OOM" | "DIFF" | "TIMEOUT";
  detail?: string;
  valid: boolean;
  wasmBytes: number;
  refEmitMs: number;
  shEmitMs: number;
};

async function testOne(relFile: string, st: string, wid: number): Promise<Res> {
  const pfx = `/dev/shm/sh-wasm-ora-${process.pid}-${wid}`;
  const refJs = `${pfx}-ref.js`;
  const shWasm = `${pfx}-sh.wasm`;
  const cleanup = () => {
    for (const p of [refJs, shWasm]) {
      try { fs.unlinkSync(p); } catch {}
    }
  };
  try {
    const refEmit = await runAsync(process.execPath, ["bend2/main.ts", relFile, "-o", refJs], 20000);
    if (refEmit.status !== 0 || !fs.existsSync(refJs)) {
      return { file: relFile, suite: st, kind: "SKIP_REF", valid: false, wasmBytes: 0, refEmitMs: refEmit.ms, shEmitMs: 0 };
    }
    const refRun = await runAsync(process.execPath, [refJs], 10000);
    if (refRun.timedOut || refRun.status === null) {
      return { file: relFile, suite: st, kind: "SKIP_REF", valid: false, wasmBytes: 0, refEmitMs: refEmit.ms, shEmitMs: 0 };
    }

    const shEmit = await runAsync(bin, ["--to-wasm", "--base", "bend2/base.bend", "-o", shWasm, relFile], 10000, MAX_RSS_BYTES);
    if (shEmit.oom) {
      return { file: relFile, suite: st, kind: "ERR_OOM", detail: "emit >2GiB RSS", valid: false, wasmBytes: 0, refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    if (shEmit.timedOut) {
      return { file: relFile, suite: st, kind: "TIMEOUT", detail: "emit >10s", valid: false, wasmBytes: 0, refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    if (shEmit.status !== 0 || !fs.existsSync(shWasm)) {
      return { file: relFile, suite: st, kind: "ERR_EMIT", detail: (shEmit.stderr || shEmit.stdout).trim().slice(0, 220), valid: false, wasmBytes: 0, refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }

    const bytes = new Uint8Array(fs.readFileSync(shWasm));
    const valid = WebAssembly.validate(bytes);
    if (!valid) {
      let errMsg = "WebAssembly.validate returned false";
      try { new WebAssembly.Module(bytes); } catch (e: any) { errMsg = String(e?.message ?? e); }
      return { file: relFile, suite: st, kind: "ERR_INVALID", detail: errMsg.slice(0, 220), valid: false, wasmBytes: bytes.length, refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }

    const shRun = await runAsync(process.execPath, [import.meta.path, "--run", shWasm], 10000, MAX_RSS_BYTES);
    if (shRun.oom) {
      return { file: relFile, suite: st, kind: "ERR_OOM", detail: "runtime >2GiB RSS", valid: true, wasmBytes: bytes.length, refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    if (shRun.timedOut || shRun.status === null) {
      return { file: relFile, suite: st, kind: "TIMEOUT", detail: "runtime >10s", valid: true, wasmBytes: bytes.length, refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    if (shRun.status !== refRun.status || shRun.stdout !== refRun.stdout) {
      const detail = `exit ref=${refRun.status} sh=${shRun.status} | refOut=${JSON.stringify(refRun.stdout.slice(0, 100))} | shOut=${JSON.stringify(shRun.stdout.slice(0, 100))} | shErr=${JSON.stringify(shRun.stderr.slice(0, 100))}`;
      return { file: relFile, suite: st, kind: "DIFF", detail, valid: true, wasmBytes: bytes.length, refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
    }
    return { file: relFile, suite: st, kind: "PASS", valid: true, wasmBytes: bytes.length, refEmitMs: refEmit.ms, shEmitMs: shEmit.ms };
  } finally {
    cleanup();
  }
}

const jobs = listTests(suite);
const results: Res[] = [];
let idx = 0;

async function worker(wid: number) {
  while (true) {
    const i = idx++;
    if (i >= jobs.length) break;
    const j = jobs[i]!;
    results.push(await testOne(j.file, j.suite, wid));
  }
}

await Promise.all(Array.from({ length: Math.min(workers, jobs.length) }, (_, w) => worker(w)));
results.sort((a, b) => a.file.localeCompare(b.file));

const suitesSeen = Array.from(new Set(results.map((r) => r.suite)));
for (const s of suitesSeen) {
  const rs = results.filter((r) => r.suite === s);
  const active = rs.filter((r) => r.kind !== "SKIP_REF");
  const validCnt = active.filter((r) => r.valid).length;
  const passCnt = active.filter((r) => r.kind === "PASS").length;
  const emitErr = active.filter((r) => r.kind === "ERR_EMIT").length;
  const invErr = active.filter((r) => r.kind === "ERR_INVALID").length;
  const diffErr = active.filter((r) => r.kind === "DIFF").length;
  const oomErr = active.filter((r) => r.kind === "ERR_OOM").length;
  const toErr = active.filter((r) => r.kind === "TIMEOUT").length;
  console.log(`[${s}] PASS=${passCnt}/${active.length} VALID=${validCnt}/${active.length} (skip_ref=${rs.length - active.length} emit_err=${emitErr} invalid=${invErr} diff=${diffErr} oom=${oomErr} timeout=${toErr})`);
}

const activeAll = results.filter((r) => r.kind !== "SKIP_REF");
const passAll = activeAll.filter((r) => r.kind === "PASS");
const validAll = activeAll.filter((r) => r.valid);
const avgEmit = passAll.length ? passAll.reduce((a, r) => a + r.shEmitMs, 0) / passAll.length : 0;
const avgSize = passAll.length ? passAll.reduce((a, r) => a + r.wasmBytes, 0) / passAll.length : 0;
console.log(`TOTAL PASS=${passAll.length}/${activeAll.length} VALID=${validAll.length}/${activeAll.length} avgEmit=${avgEmit.toFixed(1)}ms avgSize=${avgSize.toFixed(0)}B`);

const fails = activeAll.filter((r) => r.kind !== "PASS");
for (const f of fails.slice(0, 40)) {
  console.log(`  [${f.kind}] ${f.file}: ${f.detail}`);
}
if (fails.length > 40) console.log(`  ... and ${fails.length - 40} more`);
if (fails.length > 0) process.exit(1);
