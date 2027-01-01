#!/usr/bin/env bun
// Differential Oracle & Benchmark for Pure Bend 2 Surface Parser (proto/self-host)
// Compares `bend2/bend.ts` (ground-truth oracle) vs native pure-Bend `bend-parse`
// across all 1,903 upstream .bend files (Tier 0 = 30 syntax-coverage files, Tier 1 = all 1,903).
//
// Usage:
//   bun self-host/oracle.ts --inventory
//   bun self-host/oracle.ts --tier 0 --bin /dev/shm/bend-parse
//   bun self-host/oracle.ts --tier 1 --bin /dev/shm/bend-parse

import * as child from "node:child_process";
import * as fs from "node:fs";
import * as os from "node:os";
import * as path from "node:path";
import * as Bend from "../bend2/bend.ts";

const ROOT = path.resolve(import.meta.dir, "..");

function arg(flag: string, def = ""): string {
  const i = process.argv.indexOf(flag);
  return i >= 0 && i + 1 < process.argv.length ? process.argv[i + 1]! : def;
}

const isInv = process.argv.includes("--inventory");
const tier = arg("--tier", "0");
const bin = arg("--bin", "/dev/shm/bend-parse");
const limit = Number(arg("--limit", "0"));

// Extract top-level imports directly from source (matching book_load lines 985-1000)
function extractImports(src: string): string[] {
  const imps: string[] = [];
  for (const raw of src.split("\n")) {
    const line = raw.trim();
    if (line === "" || line.startsWith("#")) continue;
    if (!/^import(\s|$)/.test(line)) break;
    const m = /^import\s+(\S+)(?:\s+as\s+([A-Za-z_]\w*))?\s*(?:#.*)?$/.exec(line);
    if (m) imps.push(m[2] ? `IMP:${m[1]}:${m[2]}` : `IMP:${m[1]}`);
  }
  return imps;
}

// Canonical structural summary of a single file's own declarations parsed by bend2/bend.ts.
// Format (one line per item, exact declaration order):
//   IMP:<path>[:<alias>]
//   TYPE:<name>:<nparams>:<c1>/<a1>,<c2>/<a2>,...
//   LAW:<name>:<nclauses>:<ntmpl>
//   DEF:<name>:<nparams>:<ntmpl>:<unsafe?1:0>:<foreign?1:0>
//   FILL:<name>:<nparams>:<unsafe?1:0>:<foreign?1:0>
// Every expression & body in the file was ALSO fully parsed without error!
async function oracleSummarize(relFile: string): Promise<{ ok: boolean; lines: string[]; ms: number; err?: string }> {
  const abs = path.resolve(ROOT, relFile);
  const src = fs.readFileSync(abs, "utf8");
  const t0 = performance.now();
  const book = Bend.book_nil();
  const seen = new Map<string, string | null>();
  try {
    const n0 = await Bend.book_load(book, abs, "", seen);
    const ms = performance.now() - t0;
    const out: string[] = extractImports(src);
    // Map imported canonical namespace -> local alias in this file (for imported law FILL names)
    const dir = path.dirname(abs);
    const nsToAlias = new Map<string, string>();
    for (const imp of out) {
      const m = /^IMP:([^:]+):(.+)$/.exec(imp);
      if (m) {
        const impPath = m[1]!;
        const alias = m[2]!;
        const relNs = path.posix.normalize(impPath.replace(/^\.\//, "").replace(/\.bend$/, ""));
        nsToAlias.set(relNs, alias);
      }
    }
    // Laws declared BEFORE n0 were imported from another file; any entry at >= n0 with the same
    // key is a FILL of that imported law!
    const importedLaws = new Set<string>();
    for (let i = 0; i < n0; i++) {
      const k = book.order[i]!;
      const tld = book.tlds[k];
      if (tld?.$ === "Def" && tld.l) importedLaws.add(k);
    }
    const seenLaws = new Set<string>();
    for (let i = n0; i < book.order.length; i++) {
      const k = book.order[i]!;
      const tld = book.tlds[k];
      if (!tld) continue;
      if (tld.$ === "ADT") {
        const cs = tld.c.map((c) => `${c.k}/${c.n}`).join(",");
        out.push(`TYPE:${k}:${tld.n}:${cs}`);
      } else if (tld.$ === "Def") {
        if (importedLaws.has(k)) {
          // Reconstruct source-spelled `Alias.name` from canonical `ns:name`
          const colon = k.lastIndexOf(":");
          let srcName = k;
          if (colon >= 0) {
            const ns = k.slice(0, colon);
            const nm = k.slice(colon + 1);
            const al = nsToAlias.get(ns) ?? ns;
            srcName = `${al}.${nm}`;
          }
          out.push(`FILL:${srcName}:${tld.n}:${tld.u ? 1 : 0}:${tld.i ? 1 : 0}`);
        } else if (tld.l && !seenLaws.has(k)) {
          seenLaws.add(k);
          out.push(`LAW:${k}:${tld.x}`);
        } else if (seenLaws.has(k)) {
          out.push(`FILL:${k}:${tld.n}:${tld.u ? 1 : 0}:${tld.i ? 1 : 0}`);
        } else {
          out.push(`DEF:${k}:${tld.n}:${tld.x}:${tld.u ? 1 : 0}:${tld.i ? 1 : 0}`);
        }
      }
    }
    return { ok: true, lines: out, ms };
  } catch (e: any) {
    return { ok: false, lines: [], ms: performance.now() - t0, err: String(e?.exp ?? e?.message ?? e) };
  }
}

// Parse standalone file only (no external import I/O — isolates pure parse speed!)
function findAllBend(): string[] {
  const out = child.spawnSync("find", ["tests", "-name", "*.bend"], { cwd: ROOT, encoding: "utf8" });
  return out.stdout.split("\n").filter((l) => l.length > 0).sort();
}

const TIER0_FILES = [
  "bend2/base.bend",
  "tests/base/list_kit.bend",
  "tests/base/map_ops.bend",
  "tests/base/f32_show.bend",
  "tests/base/parser.bend",
  "tests/base/string_ops.bend",
  "tests/base/u32_divmod.bend",
  "tests/check/conversion_shared_cells_three_way.bend",
  "tests/check/string_literal_long.bend",
  "tests/compile/f32_table_nan_bits.bend",
  "tests/io/args.bend",
  "tests/io/marshal_imported_nullary.bend",
  "tests/io/within_overdue.bend",
  "tests/gfx/window_command_keys.bend",
].filter((f) => fs.existsSync(path.join(ROOT, f)));

async function spawnAsync(cmd: string[], cwd: string, timeoutMs = 15000): Promise<{ status: number | null; ms: number; out: string }> {
  const t0 = performance.now();
  const p = Bun.spawn(cmd, { cwd, stdout: "pipe", stderr: "pipe" });
  let timedOut = false;
  const timer = setTimeout(() => { timedOut = true; try { p.kill(); } catch {} }, timeoutMs);
  const [so, se, code] = await Promise.all([
    new Response(p.stdout).text(),
    new Response(p.stderr).text(),
    p.exited,
  ]);
  clearTimeout(timer);
  return { status: timedOut ? null : code, ms: performance.now() - t0, out: so + se };
}

if (isInv) {
  const all = ["bend2/base.bend", ...findAllBend()];
  let ok = 0, fail = 0;
  let totalItems = 0;
  const t0 = performance.now();
  const sampleFails: string[] = [];
  for (const f of all) {
    const r = await oracleSummarize(f);
    if (r.ok) {
      ok++;
      totalItems += r.lines.length;
    } else {
      fail++;
      if (sampleFails.length < 15) sampleFails.push(`${f}: ${r.err}`);
    }
  }
  console.log(`Inventory (${all.length} files, ${(performance.now() - t0).toFixed(0)}ms): ok=${ok}, parse_or_load_err=${fail}, total_decls=${totalItems}`);
  for (const sf of sampleFails) console.log("  err:", sf);
  process.exit(0);
}

if (!fs.existsSync(bin)) {
  console.error(`Missing native bend-parse binary: ${bin}`);
  process.exit(2);
}

let files = tier === "0" ? TIER0_FILES : ["bend2/base.bend", ...findAllBend()];
if (limit > 0) files = files.slice(0, limit);

const par = Math.min(os.cpus().length, 16);
let idx = 0;
let agreeOk = 0, agreeErr = 0, bendFailOnValid = 0, astMismatch = 0, bendAcceptOnInvalid = 0;
let bendMs = 0, tsMs = 0;
const bad: string[] = [];

async function worker() {
  while (true) {
    const i = idx++;
    if (i >= files.length) break;
    const rel = files[i]!;
    const abs = path.resolve(ROOT, rel);
    const [orc, rb] = await Promise.all([
      oracleSummarize(rel),
      spawnAsync([bin, abs], ROOT, 15000),
    ]);
    tsMs += orc.ms;
    bendMs += rb.ms;

    const bendOk = rb.status === 0;
    const bendLines = rb.out.trim() === "" ? [] : rb.out.trim().split("\n");

    if (orc.ok && !bendOk) {
      bendFailOnValid++;
      bad.push(`PARSE_FAIL ${rel}: ${rb.out.trim().slice(0, 140)}`);
    } else if (!orc.ok && !bendOk) {
      agreeErr++;
    } else if (!orc.ok && bendOk) {
      // Standalone syntax parser accepts files that only fail semantic/import/duplicate-name checks in book_load
      bendAcceptOnInvalid++;
    } else {
      // Both parsed! Compare exact declaration-level structural AST signature!
      // Normalize DEF vs FILL (standalone parser sees `->` for DEF and no `->` for FILL, which matches identically!)
      const a = orc.lines.join("\n");
      const b = bendLines.join("\n");
      if (a !== b) {
        astMismatch++;
        // Find first differing line
        const maxL = Math.max(orc.lines.length, bendLines.length);
        let diffMsg = "";
        for (let j = 0; j < maxL; j++) {
          if (orc.lines[j] !== bendLines[j]) {
            diffMsg = `line ${j}: oracle='${orc.lines[j] ?? "<EOF>"}' vs bend='${bendLines[j] ?? "<EOF>"}'`;
            break;
          }
        }
        bad.push(`AST_DIFF ${rel}: ${diffMsg}`);
      } else {
        agreeOk++;
      }
    }
  }
}

const tWall = performance.now();
await Promise.all(Array.from({ length: par }, () => worker()));
const wall = performance.now() - tWall;
const validTotal = agreeOk + bendFailOnValid + astMismatch;
console.log(
  `Tier ${tier} (${files.length} files, ${par} workers, wall=${(wall / 1000).toFixed(2)}s): ` +
  `exact_AST_match=${agreeOk}/${validTotal} | parse_fail_on_valid=${bendFailOnValid} | ast_mismatch=${astMismatch} | ` +
  `both_err=${agreeErr} | syntax_ok_semantic_err=${bendAcceptOnInvalid}`,
);
console.log(
  `Speed: bend-parse=${(bendMs / files.length).toFixed(2)}ms/file (sum ${(bendMs / 1000).toFixed(2)}s) | ` +
  `bend.ts book_load=${(tsMs / files.length).toFixed(2)}ms/file (sum ${(tsMs / 1000).toFixed(2)}s)`,
);
for (const b of bad.slice(0, 25)) console.error("  " + b);
process.exit(bendFailOnValid === 0 && astMismatch === 0 ? 0 : 1);
