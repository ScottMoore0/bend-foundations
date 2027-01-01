#!/usr/bin/env bun
// Differential Oracle & Benchmark for Pure Bend 2 Surface Parser + Core Flattener (proto/self-host)
// Modes:
//   --mode ast      : Pass 1 surface AST declaration parity (bend-parse <file>)
//   --mode flatten  : Pass 1.5 + Pass 2 full import + alpha-normalized core LTerm expression-tree parity
//                     (bend-parse --flatten --base <base.bend> <file>)
//
// Usage:
//   bun self-host/oracle.ts --inventory
//   bun self-host/oracle.ts --mode ast --tier 1 --bin /dev/shm/bend-parse
//   bun self-host/oracle.ts --mode flatten --tier 0 --bin /dev/shm/bend-parse
//   bun self-host/oracle.ts --mode flatten --tier 1 --bin /dev/shm/bend-parse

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
const mode = arg("--mode", "ast");
const tier = arg("--tier", "0");
const bin = arg("--bin", "/dev/shm/bend-parse");
const limit = Number(arg("--limit", "0"));

// ---- Pass 1: Surface AST Summary ----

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

async function oracleAst(relFile: string): Promise<{ ok: boolean; lines: string[]; trees: number; ms: number; err?: string }> {
  const abs = path.resolve(ROOT, relFile);
  const src = fs.readFileSync(abs, "utf8");
  const t0 = performance.now();
  const book = Bend.book_nil();
  const seen = new Map<string, string | null>();
  try {
    const n0 = await Bend.book_load(book, abs, "", seen);
    const ms = performance.now() - t0;
    const out: string[] = extractImports(src);
    const nsToAlias = new Map<string, string>();
    for (const imp of out) {
      const m = /^IMP:([^:]+):(.+)$/.exec(imp);
      if (m) {
        const relNs = path.posix.normalize(m[1]!.replace(/^\.\//, "").replace(/\.bend$/, ""));
        nsToAlias.set(relNs, m[2]!);
      }
    }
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
    return { ok: true, lines: out, trees: out.length, ms };
  } catch (e: any) {
    return { ok: false, lines: [], trees: 0, ms: performance.now() - t0, err: String(e?.exp ?? e?.message ?? e) };
  }
}

// ---- Pass 2: Full Alpha-Normalized Core LTerm S-Expr Serializer (exact 1-to-1 match with Core.bend) ----

function qStr(q?: Bend.Quant): string {
  if (!q || q.$ === "Lone") return "1";
  return q.$ === "None" ? "-" : "+";
}

function emitPatt(p: Bend.Patt, out: string[]): void {
  if (p.$ === "PVar") {
    out.push(`(PV ${qStr(p.q)} ${p.i})`);
  } else {
    out.push(`(PC ${p.k} [`);
    for (let i = 0; i < p.x.length; i++) {
      if (i > 0) out.push(" ");
      emitPatt(p.x[i]!, out);
    }
    out.push("])");
  }
}

// Iterative explicit-stack S-expr emitter matching Core.bend emit_term_chunks
function emitLTerm(root: Bend.LTerm): string {
  const out: string[] = [];
  const stk: Array<string | { tm: Bend.LTerm } | { pt: Bend.Patt }> = [{ tm: root }];
  while (stk.length > 0) {
    const it = stk.pop()!;
    if (typeof it === "string") {
      out.push(it);
      continue;
    }
    if ("pt" in it) {
      emitPatt(it.pt, out);
      continue;
    }
    const t = it.tm;
    switch (t.$) {
      case "Var":
        out.push(t.i < 0 ? "(V-1)" : `(V ${t.i})`);
        break;
      case "Ref":
        out.push(t.b ? `(R! ${t.k})` : `(R ${t.k})`);
        break;
      case "Sub":
        out.push(`(Sub ${t.i} `);
        stk.push(")", { tm: t.f }, " ", { pt: t.v });
        break;
      case "Let": {
        const binds = t.i.map((id, j) => `${qStr(t.q[j])}:${id}`).join(" ");
        out.push(`(Let [${binds}] [`);
        stk.push(")", { tm: t.f }, "] ");
        for (let j = t.v.length - 1; j >= 0; j--) {
          stk.push({ tm: t.v[j]! });
          if (j > 0) stk.push(" ");
        }
        break;
      }
      case "Typ":
        out.push("(Typ ");
        stk.push(")", { tm: t.g });
        break;
      case "Qnt":
        out.push("(Qnt)");
        break;
      case "Qua":
        out.push(`(Qua ${qStr(t.q)})`);
        break;
      case "Min":
        out.push("(Min ");
        stk.push(")", { tm: t.b }, " ", { tm: t.a });
        break;
      case "All":
        out.push(`(All ${qStr(t.q)} ${t.i} `);
        stk.push(")", { tm: t.B }, " ", { tm: t.A });
        break;
      case "Lam":
        out.push(`(Lam ${qStr(t.q)} ${t.i} `);
        stk.push(")", { tm: t.f });
        break;
      case "App":
        out.push("(App ");
        stk.push(")", { tm: t.x }, " ", { tm: t.f });
        break;
      case "ADT":
        out.push(`(ADT ${t.k} [`);
        stk.push(`] [${t.r.join(" ")}])`);
        for (let j = t.x.length - 1; j >= 0; j--) {
          stk.push({ tm: t.x[j]! });
          if (j > 0) stk.push(" ");
        }
        break;
      case "Ctr":
        out.push(`(Ctr ${t.k} [`);
        stk.push("])");
        for (let j = t.x.length - 1; j >= 0; j--) {
          stk.push({ tm: t.x[j]! });
          if (j > 0) stk.push(" ");
        }
        break;
      case "Lit":
        if (t.k === "Nat") out.push(`(Nat ${t.v})`);
        else if (t.k === "U32") out.push(`(U32 ${t.v})`);
        else if (t.k === "F32") out.push(`(F32 ${t.v})`);
        else {
          const cps: number[] = [];
          for (const ch of t.v) cps.push(ch.codePointAt(0)!);
          out.push(`(Str ${cps.join(",")})`);
        }
        break;
      case "Mat":
        out.push(`(Mat ${t.k} `);
        stk.push(")", { tm: t.m }, " ", { tm: t.h });
        break;
      case "Efq":
        out.push("(Efq)");
        break;
      case "Eql":
        out.push("(Eql ");
        stk.push(")", { tm: t.T }, " ", { tm: t.b }, " ", { tm: t.a });
        break;
      case "Rfl":
        out.push("(Rfl)");
        break;
      case "Rwt":
        out.push("(Rwt ");
        stk.push(")", { tm: t.f }, " ", { tm: t.p }, " ", { tm: t.e });
        break;
      case "Hol":
        out.push(`(Hol ${t.k})`);
        break;
      case "Ann":
        out.push("(Ann ");
        stk.push(")", { tm: t.T }, " ", { tm: t.x });
        break;
    }
  }
  return out.join("");
}

async function oracleFlatten(relFile: string): Promise<{ ok: boolean; lines: string[]; trees: number; ms: number; err?: string }> {
  const abs = path.resolve(ROOT, relFile);
  const t0 = performance.now();
  const book = Bend.book_nil();
  const seen = new Map<string, string | null>();
  try {
    const n0 = await Bend.book_load(book, abs, "", seen);
    const ms = performance.now() - t0;
    const out: string[] = [];
    let trees = 0;
    for (let i = n0; i < book.order.length; i++) {
      const k = book.order[i]!;
      const tld = book.tlds[k];
      if (!tld) continue;
      if (tld.$ === "ADT") {
        const tyStr = emitLTerm(Bend.term_lower(tld.T, 0));
        trees += 1;
        const ctrs = tld.c.map((c) => {
          trees += 1;
          return `${c.k}/${c.n} ${emitLTerm(Bend.term_lower(c.T, 0))}`;
        }).join(", ");
        out.push(`ADT ${k} ${tld.n} ${tld.g} ${tyStr} [${ctrs}]`);
      } else if (tld.$ === "Def") {
        const fStr = tld.i ? `[${tld.i.join(" ")}]` : "0";
        const tyStr = emitLTerm(Bend.term_lower(tld.T, 0));
        trees += 1;
        let valStr = "NONE";
        if (tld.v !== null) {
          valStr = emitLTerm(Bend.term_lower(tld.v, 0));
          trees += 1;
        }
        out.push(`DEF ${k} ${tld.n} ${tld.x} ${tld.u ? 1 : 0} ${tld.l ? 1 : 0} ${fStr} ${tyStr} ${valStr}`);
      }
    }
    return { ok: true, lines: out, trees, ms };
  } catch (e: any) {
    return { ok: false, lines: [], trees: 0, ms: performance.now() - t0, err: String(e?.exp ?? e?.message ?? e) };
  }
}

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

async function spawnAsync(cmd: string[], cwd: string, timeoutMs = 30000): Promise<{ status: number | null; ms: number; out: string }> {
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
  let ok = 0, fail = 0, totalItems = 0, totalTrees = 0;
  const t0 = performance.now();
  for (const f of all) {
    const r = await oracleFlatten(f);
    if (r.ok) {
      ok++;
      totalItems += r.lines.length;
      totalTrees += r.trees;
    } else {
      fail++;
    }
  }
  console.log(`Inventory (${all.length} files, ${(performance.now() - t0).toFixed(0)}ms): ok=${ok}, parse_or_load_err=${fail}, total_decls=${totalItems}, total_expr_trees=${totalTrees}`);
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
let matchedDecls = 0, matchedTrees = 0;
let bendMs = 0, tsMs = 0;
const bad: string[] = [];
const acceptInvalid: string[] = [];

function firstDiffPos(a: string, b: string): string {
  const n = Math.min(a.length, b.length);
  for (let i = 0; i < n; i++) {
    if (a[i] !== b[i]) {
      const s = Math.max(0, i - 25);
      return `col ${i}: oracle='...${a.slice(s, i + 45)}...' vs bend='...${b.slice(s, i + 45)}...'`;
    }
  }
  return `len ${a.length} vs ${b.length}: oracle='${a.slice(Math.max(0, n - 20), n + 40)}' vs bend='${b.slice(Math.max(0, n - 20), n + 40)}'`;
}

async function worker() {
  while (true) {
    const i = idx++;
    if (i >= files.length) break;
    const rel = files[i]!;
    const abs = path.resolve(ROOT, rel);
    const cmd = mode === "flatten"
      ? [bin, "--flatten", "--base", Bend.BASE_BEND, abs]
      : [bin, abs];
    const [orc, rb] = await Promise.all([
      mode === "flatten" ? oracleFlatten(rel) : oracleAst(rel),
      spawnAsync(cmd, ROOT, 30000),
    ]);
    tsMs += orc.ms;
    bendMs += rb.ms;

    const bendOk = rb.status === 0;
    const bendLines = rb.out.trim() === "" ? [] : rb.out.trim().split("\n");

    if (orc.ok && !bendOk) {
      bendFailOnValid++;
      bad.push(`FAIL_ON_VALID ${rel} (exit=${rb.status}): ${rb.out.trim().slice(0, 180)}`);
    } else if (!orc.ok && !bendOk) {
      agreeErr++;
    } else if (!orc.ok && bendOk) {
      bendAcceptOnInvalid++;
      acceptInvalid.push(`ACCEPT_ON_INVALID ${rel}: oracle_err=${(orc.err ?? "").slice(0, 120)}`);
    } else {
      const a = orc.lines.join("\n");
      const b = bendLines.join("\n");
      if (a !== b) {
        astMismatch++;
        const maxL = Math.max(orc.lines.length, bendLines.length);
        let diffMsg = "";
        for (let j = 0; j < maxL; j++) {
          if (orc.lines[j] !== bendLines[j]) {
            const ol = orc.lines[j] ?? "<EOF>";
            const bl = bendLines[j] ?? "<EOF>";
            diffMsg = `line ${j} (${ol.split(" ").slice(0, 2).join(" ")}): ${firstDiffPos(ol, bl)}`;
            break;
          }
        }
        bad.push(`TREE_DIFF ${rel}: ${diffMsg}`);
      } else {
        agreeOk++;
        matchedDecls += orc.lines.length;
        matchedTrees += orc.trees;
      }
    }
  }
}

const tWall = performance.now();
await Promise.all(Array.from({ length: par }, () => worker()));
const wall = performance.now() - tWall;
const validTotal = agreeOk + bendFailOnValid + astMismatch;
console.log(
  `Mode=${mode} Tier=${tier} (${files.length} files, ${par} workers, wall=${(wall / 1000).toFixed(2)}s): ` +
  `exact_match=${agreeOk}/${validTotal} (decls=${matchedDecls}, expr_trees=${matchedTrees}) | ` +
  `fail_on_valid=${bendFailOnValid} | tree_mismatch=${astMismatch} | ` +
  `both_err=${agreeErr} | accept_on_invalid=${bendAcceptOnInvalid}`,
);
console.log(
  `Speed: bend-parse=${(bendMs / files.length).toFixed(2)}ms/file (sum ${(bendMs / 1000).toFixed(2)}s) | ` +
  `bend.ts book_load=${(tsMs / files.length).toFixed(2)}ms/file (sum ${(tsMs / 1000).toFixed(2)}s)`,
);
for (const b of bad.slice(0, 30)) console.error("  " + b);
if (mode === "flatten" && acceptInvalid.length > 0) {
  console.error(`--- Sample accept_on_invalid (${acceptInvalid.length}) ---`);
  for (const x of acceptInvalid.slice(0, 20)) console.error("  " + x);
}
process.exit(bendFailOnValid === 0 && astMismatch === 0 ? 0 : 1);
