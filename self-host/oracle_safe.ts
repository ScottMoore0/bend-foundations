#!/usr/bin/env bun
// End-to-End Verification Oracle & Benchmark for Pure Bend 2 Core Elaborator (Safe.bend)
// Compares bend2/safe.ts vs native pure-Bend `--emit-bendtt` and verifies emitted `.bendtt`
// directly through the Lean 4 BendTT kernel (`bendtt-sct`).
//
// Usage:
//   bun self-host/oracle_safe.ts --tier 0 --bin /dev/shm/sh-safe-bin --sct <path/to/bendtt-sct> --workers 4
//   bun self-host/oracle_safe.ts --tier 1 --bin /dev/shm/sh-safe-bin --sct <path/to/bendtt-sct> --workers 4
//   bun self-host/oracle_safe.ts --bench --bin /dev/shm/sh-safe-bin

import * as child from "node:child_process";
import * as fs from "node:fs";
import * as path from "node:path";
import * as B from "../bend2/bend.ts";
import { safe_emit } from "../bend2/safe.ts";

const ROOT = path.resolve(import.meta.dir, "..");
const BASE_REL = "bend2/base.bend";
const BASE_ABS = path.resolve(ROOT, BASE_REL);

function arg(flag: string, def = ""): string {
  const i = process.argv.indexOf(flag);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1]! : def;
}

const bin = arg("--bin", "/dev/shm/sh-safe-bin");
const sctBin = arg("--sct", process.env.BENDTT_SCT ?? "bendtt-sct");
const tier = arg("--tier", "0");
const workers = Math.max(1, Math.min(4, Number(arg("--workers", "4"))));
const filter = arg("--filter", "");
const isBench = process.argv.includes("--bench");
const timeoutMs = Number(arg("--timeout", "60000"));
const showFails = Number(arg("--show", "20"));

function findAllBend(): string[] {
  const out = child.spawnSync("find", ["tests", "-name", "*.bend"], { cwd: ROOT, encoding: "utf8" });
  return ["bend2/base.bend", ...out.stdout.split("\n").filter((l) => l.length > 0).sort()];
}

const TIER0_FILES = [
  "bend2/base.bend",
  "tests/base/list_kit.bend",
  "tests/base/map_ops.bend",
  "tests/base/string_ops.bend",
  "tests/base/u32_divmod.bend",
  "tests/base/f32_show.bend",
  "tests/proof/array_perfect_tree.bend",
  "tests/proof/list_reverse.bend",
  "tests/proof/nat_add_comm.bend",
  "tests/check/rewrite_j_eliminator.bend",
  "tests/check/template_quant.bend",
  "tests/check/conversion_shared_cells_three_way.bend",
  "tests/io/args.bend",
  "tests/check/unsafe_def.bend",
].filter((f) => fs.existsSync(path.resolve(ROOT, f)));

// Pre-validate base.bend once for fast TS reference oracle
async function makeBaseBook(): Promise<{ baseBook: B.Book; baseDone: number }> {
  const baseBook = B.book_nil();
  await B.book_load(baseBook, BASE_ABS, "", new Map());
  B.book_valid(baseBook);
  return { baseBook, baseDone: baseBook.order.length };
}

function cloneBase(baseBook: B.Book): B.Book {
  const b = B.book_nil();
  b.tlds = { ...baseBook.tlds };
  b.ctrs = { ...baseBook.ctrs };
  b.order = baseBook.order.slice();
  for (const [k, m] of Object.entries(baseBook.tmps)) b.tmps[k] = new Map(m);
  return b;
}

type TsRes =
  | { kind: "load_fail" }
  | { kind: "valid_fail" }
  | { kind: "oos"; reason: string }
  | { kind: "ok"; text: string };

async function runTsSafe(relFile: string, baseBook: B.Book, baseDone: number, tmpFile: string): Promise<TsRes> {
  const abs = path.resolve(ROOT, relFile);
  const src = fs.readFileSync(abs, "utf8");
  const usesBase = relFile !== BASE_REL && /^import\s+Base\b/m.test(src);
  const book = usesBase ? cloneBase(baseBook) : B.book_nil();
  const seen = new Map<string, string | null>();
  if (usesBase) seen.set(BASE_ABS, "");
  try {
    await B.book_load(book, abs, "", seen);
  } catch {
    return { kind: "load_fail" };
  }
  try {
    B.book_valid(book, usesBase ? baseDone : 0);
  } catch {
    return { kind: "valid_fail" };
  }
  try {
    const oos = safe_emit(book, tmpFile);
    if (oos.length > 0) {
      return { kind: "oos", reason: oos[0]!.trim() };
    }
    const text = fs.readFileSync(tmpFile, "utf8");
    return { kind: "ok", text };
  } catch {
    return { kind: "valid_fail" };
  }
}

type ShRes =
  | { kind: "ok"; text: string; ms: number }
  | { kind: "skip"; reason: string; ms: number }
  | { kind: "err"; msg: string; ms: number }
  | { kind: "timeout"; ms: number };

async function runShSafe(relFile: string): Promise<ShRes> {
  const t0 = performance.now();
  const proc = Bun.spawn([bin, "--emit-bendtt", "--base", BASE_REL, relFile], {
    cwd: ROOT,
    stdout: "pipe",
    stderr: "pipe",
  });
  let timedOut = false;
  const timer = setTimeout(() => {
    timedOut = true;
    try { proc.kill(); } catch {}
  }, timeoutMs);
  const [outBuf, errBuf, code] = await Promise.all([
    new Response(proc.stdout).text(),
    new Response(proc.stderr).text(),
    proc.exited,
  ]);
  clearTimeout(timer);
  const ms = performance.now() - t0;
  if (timedOut) return { kind: "timeout", ms };
  if (code === 0) return { kind: "ok", text: outBuf, ms };
  if (code === 2) return { kind: "skip", reason: outBuf.trim() || errBuf.trim(), ms };
  return { kind: "err", msg: (outBuf + errBuf).trim().slice(0, 200), ms };
}

type SctRes = { pass: boolean; timeout?: boolean; err?: string };

async function runSct(text: string, tmpFile: string): Promise<SctRes> {
  fs.writeFileSync(tmpFile, text);
  const proc = Bun.spawn([sctBin, tmpFile], {
    cwd: ROOT,
    stdout: "pipe",
    stderr: "pipe",
    env: { ...process.env, LEAN_STACK_SIZE_KB: "4194304" },
  });
  let timedOut = false;
  const timer = setTimeout(() => {
    timedOut = true;
    try { proc.kill(); } catch {}
  }, timeoutMs);
  const [outBuf, errBuf, code] = await Promise.all([
    new Response(proc.stdout).text(),
    new Response(proc.stderr).text(),
    proc.exited,
  ]);
  clearTimeout(timer);
  if (timedOut) return { pass: false, timeout: true, err: "sct timeout" };
  const o = outBuf.trim();
  if (code === 0 && o === "ALL PROOFS CHECK") return { pass: true };
  return { pass: false, err: (o + "\n" + errBuf).trim().slice(0, 300) };
}

async function runBench(): Promise<void> {
  const targets = [
    "bend2/base.bend",
    "tests/base/list_kit.bend",
    "tests/proof/array_perfect_tree.bend",
  ];
  const runs = 5;
  const tmpTs = `/dev/shm/sh-safe-bench-ts-${process.pid}.bendtt`;
  console.log(`Cold-CLI Benchmark (median of ${runs} runs):`);
  for (const rel of targets) {
    const shTimes: number[] = [];
    const tsTimes: number[] = [];
    for (let i = 0; i < runs; i++) {
      const t0 = performance.now();
      child.spawnSync(bin, ["--emit-bendtt", "--base", BASE_REL, rel], { cwd: ROOT, stdio: "ignore" });
      shTimes.push(performance.now() - t0);

      const t1 = performance.now();
      child.spawnSync(process.execPath, ["bend2/main.ts", rel, "-o", tmpTs], { cwd: ROOT, stdio: "ignore" });
      tsTimes.push(performance.now() - t1);
    }
    shTimes.sort((a, b) => a - b);
    tsTimes.sort((a, b) => a - b);
    const medSh = shTimes[Math.floor(runs / 2)]!;
    const medTs = tsTimes[Math.floor(runs / 2)]!;
    console.log(
      `  ${rel.padEnd(38)} pure-Bend=${medSh.toFixed(2).padStart(7)}ms  ts-safe=${medTs.toFixed(2).padStart(7)}ms  speedup=${(medTs / medSh).toFixed(2)}x`
    );
  }
  try { fs.unlinkSync(tmpTs); } catch {}
}

async function main(): Promise<void> {
  if (isBench) {
    await runBench();
    return;
  }
  let files = tier === "1" ? findAllBend() : TIER0_FILES;
  if (filter) files = files.filter((f) => f.includes(filter));
  const { baseBook, baseDone } = await makeBaseBook();

  const stats = {
    total: files.length,
    ts_core_ok: 0,
    ts_oos: 0,
    ts_valid_fail: 0,
    ts_load_fail: 0,
    emitted_ok: 0,
    bendtt_sct_pass: 0,
    bendtt_sct_fail: 0,
    exact_text_match: 0,
    sh_skip_on_core: 0,
    sh_err_on_core: 0,
    sh_timeout_on_core: 0,
    sct_timeout_on_core: 0,
    oos_scope_match: 0,
    oos_emitted_sct_pass: 0,
    oos_emitted_sct_fail: 0,
    load_fail_match: 0,
  };

  const coreFails: Array<{ file: string; kind: string; detail: string }> = [];
  const oosMismatches: Array<{ file: string; tsReason: string; shKind: string; detail: string }> = [];

  let nextIdx = 0;
  const t0 = performance.now();

  async function worker(wid: number): Promise<void> {
    const tmpTs = `/dev/shm/sh-safe-ora-ts-${process.pid}-${wid}.bendtt`;
    const tmpSh = `/dev/shm/sh-safe-ora-sh-${process.pid}-${wid}.bendtt`;
    try {
      while (true) {
        const i = nextIdx++;
        if (i >= files.length) break;
        const rel = files[i]!;
        let ts: TsRes;
        try {
          ts = await runTsSafe(rel, baseBook, baseDone, tmpTs);
        } catch {
          ts = { kind: "valid_fail" };
        }
        const sh = await runShSafe(rel);

        if (ts.kind === "load_fail") {
          stats.ts_load_fail++;
          if (sh.kind === "err") stats.load_fail_match++;
        } else if (ts.kind === "valid_fail") {
          stats.ts_valid_fail++;
        } else if (ts.kind === "oos") {
          stats.ts_oos++;
          if (sh.kind === "skip" || sh.kind === "err") {
            stats.oos_scope_match++;
          } else if (sh.kind === "ok") {
            const sct = await runSct(sh.text, tmpSh);
            if (sct.pass) stats.oos_emitted_sct_pass++;
            else stats.oos_emitted_sct_fail++;
            oosMismatches.push({ file: rel, tsReason: ts.reason, shKind: sct.pass ? "ok+sct_pass" : "ok+sct_fail", detail: sct.err ?? "" });
          }
        } else {
          stats.ts_core_ok++;
          if (sh.kind === "timeout") {
            stats.sh_timeout_on_core++;
            coreFails.push({ file: rel, kind: "sh_timeout", detail: `${Math.round(sh.ms)}ms` });
          } else if (sh.kind === "err") {
            stats.sh_err_on_core++;
            coreFails.push({ file: rel, kind: "sh_err", detail: sh.msg });
          } else if (sh.kind === "skip") {
            stats.sh_skip_on_core++;
            coreFails.push({ file: rel, kind: "sh_skip", detail: sh.reason });
          } else {
            stats.emitted_ok++;
            if (sh.text.trimEnd() === ts.text.trimEnd()) stats.exact_text_match++;
            const sct = await runSct(sh.text, tmpSh);
            if (sct.pass) {
              stats.bendtt_sct_pass++;
            } else if (sct.timeout) {
              stats.sct_timeout_on_core++;
              coreFails.push({ file: rel, kind: "sct_timeout", detail: "bendtt-sct timeout" });
            } else {
              stats.bendtt_sct_fail++;
              coreFails.push({ file: rel, kind: "sct_fail", detail: sct.err ?? "unknown" });
            }
          }
        }
      }
    } finally {
      try { fs.unlinkSync(tmpTs); } catch {}
      try { fs.unlinkSync(tmpSh); } catch {}
    }
  }

  await Promise.all(Array.from({ length: workers }, (_, w) => worker(w)));
  const elapsed = ((performance.now() - t0) / 1000).toFixed(1);
  console.log(`Oracle finished in ${elapsed}s (workers=${workers}):`);
  console.log(JSON.stringify(stats, null, 2));

  if (coreFails.length > 0) {
    console.log(`\nCore failures (${coreFails.length}, showing first ${showFails}):`);
    for (const f of coreFails.slice(0, showFails)) {
      console.log(`  [${f.kind}] ${f.file}: ${f.detail.replace(/\n/g, " | ").slice(0, 180)}`);
    }
  }
  if (oosMismatches.length > 0) {
    console.log(`\nOOS mismatches (${oosMismatches.length}, showing first 10):`);
    for (const m of oosMismatches.slice(0, 10)) {
      console.log(`  [${m.shKind}] ${m.file}: ts=${m.tsReason.slice(0, 80)}`);
    }
  }
}

await main();
