#!/usr/bin/env bun
import * as child from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import * as Bend from "../bend2/bend.ts";

const ROOT = path.resolve(import.meta.dir, "..");
const BUN = process.execPath;

function arg(flag: string, def = ""): string {
  const i = process.argv.indexOf(flag);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1]! : def;
}

const bin = arg("--bin", "/dev/shm/sh-check-bin");
const workers = Math.max(1, Math.min(4, Number(arg("--workers", "4"))));
const timeoutMs = Number(arg("--timeout", "15000"));
const limit = Number(arg("--limit", "0"));
const filter = arg("--filter", "");
const bench = process.argv.includes("--bench");

function findAllBend(): string[] {
  const out = child.spawnSync("find", ["tests", "-name", "*.bend"], { cwd: ROOT, encoding: "utf8" });
  return out.stdout.split("\n").filter((l) => l.length > 0).sort();
}

async function spawnAsync(cmd: string[], cwd: string, msLimit: number): Promise<{ status: number | null; ms: number; out: string; timedOut: boolean }> {
  const t0 = performance.now();
  const p = Bun.spawn(cmd, { cwd, stdout: "pipe", stderr: "pipe", env: { ...process.env, BEND_NO_TELEMETRY: "1" } });
  let timedOut = false;
  const timer = setTimeout(() => {
    timedOut = true;
    try { p.kill(); } catch {}
  }, msLimit);
  const [so, se, code] = await Promise.all([
    new Response(p.stdout).text(),
    new Response(p.stderr).text(),
    p.exited,
  ]);
  clearTimeout(timer);
  return { status: timedOut ? null : code, ms: performance.now() - t0, out: (so + se).trim(), timedOut };
}

if (!fs.existsSync(bin)) {
  console.error(`Missing native binary: ${bin}`);
  process.exit(2);
}

if (bench) {
  const benchFiles = [
    "bend2/base.bend",
    "tests/base/list_kit.bend",
    "tests/proof/array_perfect_tree.bend",
    "tests/check/conversion_shared_cells_three_way.bend",
  ];
  for (const rel of benchFiles) {
    const abs = path.resolve(ROOT, rel);
    const bTimes: number[] = [];
    const tTimes: number[] = [];
    for (let r = 0; r < 5; r++) {
      const rb = await spawnAsync([bin, "--check", "--base", Bend.BASE_BEND, abs], ROOT, 30000);
      const rt = await spawnAsync([BUN, "bend2/main.ts", abs, "--check-only"], ROOT, 30000);
      if (rb.status !== 0 || rt.status !== 0) {
        console.error(`BENCH FAIL ${rel}: bend=${rb.status} (${rb.out.slice(0, 80)}) ts=${rt.status}`);
      }
      bTimes.push(rb.ms);
      tTimes.push(rt.ms);
    }
    bTimes.sort((a, b) => a - b);
    tTimes.sort((a, b) => a - b);
    const bm = bTimes[2]!;
    const tm = tTimes[2]!;
    console.log(`${rel}: bend-check=${bm.toFixed(2)}ms | bend.ts=${tm.toFixed(2)}ms | speedup=${(tm / bm).toFixed(2)}x`);
  }
  process.exit(0);
}

let files = ["bend2/base.bend", ...findAllBend()];
if (filter) files = files.filter((f) => f.includes(filter));
if (limit > 0) files = files.slice(0, limit);

let idx = 0;
let bothOk = 0, bothErr = 0, falseAccept = 0, falseReject = 0, timeoutBend = 0, timeoutTs = 0;
let bendMs = 0, tsMs = 0;
const diffs: string[] = [];

async function worker() {
  while (true) {
    const i = idx++;
    if (i >= files.length) break;
    const rel = files[i]!;
    const abs = path.resolve(ROOT, rel);
    const [rb, rt] = await Promise.all([
      spawnAsync([bin, "--check", "--base", Bend.BASE_BEND, abs], ROOT, timeoutMs),
      spawnAsync([BUN, "bend2/main.ts", abs, "--check-only"], ROOT, timeoutMs),
    ]);
    bendMs += rb.ms;
    tsMs += rt.ms;
    if (rt.timedOut) {
      timeoutTs++;
      diffs.push(`TIMEOUT_TS ${rel}`);
      continue;
    }
    if (rb.timedOut) {
      timeoutBend++;
      diffs.push(`TIMEOUT_BEND ${rel} (ts=${rt.status})`);
      continue;
    }
    const bOk = rb.status === 0;
    const tOk = rt.status === 0;
    if (bOk && tOk) {
      bothOk++;
    } else if (!bOk && !tOk) {
      bothErr++;
    } else if (bOk && !tOk) {
      falseAccept++;
      diffs.push(`FALSE_ACCEPT ${rel} | ts_err=${rt.out.replace(/\s+/g, " ").slice(0, 140)}`);
    } else {
      falseReject++;
      diffs.push(`FALSE_REJECT ${rel} | bend_err=${rb.out.replace(/\s+/g, " ").slice(0, 140)}`);
    }
  }
}

const tWall = performance.now();
await Promise.all(Array.from({ length: workers }, () => worker()));
const wall = performance.now() - tWall;
const agreed = bothOk + bothErr;
const pct = ((agreed / files.length) * 100).toFixed(2);
console.log(
  `Oracle Check (${files.length} files, ${workers} workers, wall=${(wall / 1000).toFixed(2)}s): ` +
  `parity=${agreed}/${files.length} (${pct}%) | ` +
  `both_ok=${bothOk} | both_err=${bothErr} | false_accept=${falseAccept} | false_reject=${falseReject} | ` +
  `timeout_bend=${timeoutBend} | timeout_ts=${timeoutTs}`,
);
console.log(
  `Avg time: bend-check=${(bendMs / files.length).toFixed(2)}ms/file | bend.ts=${(tsMs / files.length).toFixed(2)}ms/file`,
);
for (const d of diffs.slice(0, 60)) console.error("  " + d);
if (diffs.length > 60) console.error(`  ... (${diffs.length - 60} more)`);
process.exitCode = falseAccept === 0 && falseReject === 0 && timeoutBend === 0 ? 0 : 1;
