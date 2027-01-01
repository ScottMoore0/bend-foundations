#!/usr/bin/env bun
// Compact .bendtt -> .bendttb binary wire encoder (Phase B IR seam).
// Exact 1-to-1 parser matching BendCore/Parser.lean, interning all names/labels
// into U32 IDs (0="Q0", 1="Q1", 2="Q2", 3="()") and encoding the 19-constructor
// Term ADT with 1-byte tags + LEB128 varints for sub-millisecond native Bend decoding.

import * as fs from "node:fs";

export type Q = 0 | 1 | 2;
export type Term =
  | { $: 0; i: number }                                // Var
  | { $: 1; k: number }                                // Ref
  | { $: 2; x: Term; T: Term }                         // Ann
  | { $: 3; q: Q; v: Term; f: Term }                   // Let
  | { $: 4; q: Term }                                  // Typ
  | { $: 5; a: Term; b: Term }                         // Min
  | { $: 6; q: Q; A: Term; B: Term }                   // All
  | { $: 7; q: Q; f: Term }                            // Lam
  | { $: 8; q: Q; f: Term; x: Term }                   // App
  | { $: 9; q: Q; A: Term; B: Term }                   // Sig
  | { $: 10; q: Q; a: Term; b: Term }                  // Tup
  | { $: 11; h: Term }                                 // Prj
  | { $: 12; ks: number[] }                            // Enu
  | { $: 13; k: number }                               // Lab
  | { $: 14; k: number; h: Term; m: Term }             // Mat
  | { $: 15 }                                          // Efq
  | { $: 16; a: Term; b: Term; T: Term }               // Eql
  | { $: 17 }                                          // Rfl
  | { $: 18; e: Term; P: Term; f: Term };              // Rwt

export type Def = { id: number; name: string; T: Term; v: Term; o: boolean };

class Interner {
  map = new Map<string, number>([["Q0", 0], ["Q1", 1], ["Q2", 2], ["()", 3]]);
  names = ["Q0", "Q1", "Q2", "()"];
  id(s: string): number {
    let v = this.map.get(s);
    if (v === undefined) {
      v = this.names.length;
      this.map.set(s, v);
      this.names.push(s);
    }
    return v;
  }
}

const T1: Term = { $: 4, q: { $: 13, k: 1 } };
const T2: Term = { $: 4, q: { $: 13, k: 2 } };

class Parser {
  b: Uint8Array;
  i = 0;
  intern = new Interner();
  dec = new TextDecoder();
  enc = new TextEncoder();

  constructor(src: string) {
    this.b = this.enc.encode(src);
  }

  skip() {
    while (this.i < this.b.length) {
      const c = this.b[this.i]!;
      if (c === 35) { // '#'
        while (this.i < this.b.length && this.b[this.i] !== 10) this.i++;
      } else if (c === 32 || c === 9 || c === 10 || c === 13) {
        this.i++;
      } else break;
    }
  }

  peek(): number {
    this.skip();
    return this.i < this.b.length ? this.b[this.i]! : 32;
  }

  sees(w: string): boolean {
    this.skip();
    const wb = this.enc.encode(w);
    if (this.i + wb.length > this.b.length) return false;
    for (let j = 0; j < wb.length; j++) {
      if (this.b[this.i + j] !== wb[j]) return false;
    }
    return true;
  }

  take(w: string): boolean {
    if (!this.sees(w)) return false;
    this.i += this.enc.encode(w).length;
    return true;
  }

  eat(w: string) {
    if (!this.take(w)) {
      const near = this.dec.decode(this.b.subarray(this.i, this.i + 30));
      throw new Error(`parse error: expected '${w}' at '${near}'`);
    }
  }

  name(): string {
    this.skip();
    const start = this.i;
    while (this.i < this.b.length) {
      const c = this.b[this.i]!;
      const ok = (c >= 48 && c <= 57) || (c >= 65 && c <= 90)
        || (c >= 97 && c <= 122) || c === 95 || c === 46;
      if (!ok) break;
      this.i++;
    }
    if (this.i === start) {
      const near = this.dec.decode(this.b.subarray(this.i, this.i + 30));
      throw new Error(`parse error: expected name at '${near}'`);
    }
    return this.dec.decode(this.b.subarray(start, this.i));
  }

  label(key: boolean): number {
    if (this.take("()")) return 3;
    if (key) this.eat(".");
    return this.intern.id(this.name());
  }

  quan(): Q {
    if (this.take("-")) return 0;
    if (this.take("+")) return 2;
    return 1;
  }

  term(vs: string[]): Term {
    const c = this.peek();
    if (c >= 128) {
      if (this.sees("∀")) return this.bind(vs, "∀");
      if (this.sees("Σ")) return this.bind(vs, "Σ");
      if (this.sees("λ")) return this.lam(vs);
    }
    if (c === 123) return this.brace(vs); // '{'
    if (c === 42) return this.typ(vs);    // '*'
    if (c === 33) return this.let_(vs);   // '!'
    if (c === 40) return this.paren(vs);  // '('
    if (c === 60) { this.eat("<"); return this.enu(); } // '<'
    if (c === 46) return { $: 13, k: this.label(true) }; // '.'
    if (c === 37) return this.rwt(vs);    // '%'
    const k = this.name();
    const idx = vs.indexOf(k);
    return idx >= 0 ? { $: 0, i: idx } : { $: 1, k: this.intern.id(k) };
  }

  brace(vs: string[]): Term {
    this.eat("{");
    if (this.take("==")) { this.eat("}"); return { $: 17 }; }
    const a = this.term(vs);
    if (this.take("==")) {
      const b = this.term(vs);
      this.eat(":");
      const T = this.term(vs);
      this.eat("}");
      return { $: 16, a, b, T };
    }
    this.eat(":");
    const T = this.term(vs);
    this.eat("}");
    return { $: 2, x: a, T };
  }

  typ(vs: string[]): Term {
    this.eat("*");
    if (this.take("(")) {
      const q = this.term(vs);
      this.eat(")");
      return { $: 4, q };
    }
    if (this.take("2")) return T2;
    this.eat("1");
    return T1;
  }

  let_(vs: string[]): Term {
    this.eat("!");
    const q = this.quan();
    const k = this.name();
    this.eat("=");
    const v = this.term(vs);
    this.eat(";");
    const f = this.term([k, ...vs]);
    return { $: 3, q, v, f };
  }

  bind(vs: string[], ch: "∀" | "Σ"): Term {
    this.eat(ch);
    const q = this.quan();
    const k = this.name();
    this.eat(":");
    const A = this.term(vs);
    this.eat("->");
    const B = this.term([k, ...vs]);
    return ch === "∀" ? { $: 6, q, A, B } : { $: 9, q, A, B };
  }

  lam(vs: string[]): Term {
    this.eat("λ");
    if (this.take("{")) {
      if (this.take("}")) return { $: 15 };
      if (this.take("(,)")) {
        this.eat(":");
        const h = this.term(vs);
        this.eat("}");
        return { $: 11, h };
      }
      const k = this.label(true);
      this.eat(":");
      const h = this.term(vs);
      this.eat(";");
      const m = this.term(vs);
      this.eat("}");
      return { $: 14, k, h, m };
    }
    const q = this.quan();
    const k = this.name();
    this.eat("=>");
    const f = this.term([k, ...vs]);
    return { $: 7, q, f };
  }

  // Iterative paren/tuple parser: handles arbitrarily deep right-nested tuples (e.g., long strings)
  // without exhausting the JS call stack.
  paren(vs: string[]): Term {
    type Frame = { items: Array<{ q: Q; a: Term }> };
    const stack: Frame[] = [];
    let result: Term | null = null;
    while (true) {
      if (result === null) {
        this.eat("(");
        if (this.take(")")) {
          result = { $: 13, k: 3 };
        } else {
          const q0 = this.quan();
          const a0 = this.term(vs);
          if (this.take(",")) {
            const items: Array<{ q: Q; a: Term }> = [{ q: q0, a: a0 }];
            while (true) {
              const qi = this.quan();
              if (qi === 1 && this.peek() === 40) { // '(' -> descend iteratively
                stack.push({ items });
                break;
              }
              const ai = this.term(vs);
              if (this.take(",")) {
                items.push({ q: qi, a: ai });
              } else {
                if (qi !== 1) throw new Error("parse error: expected a pair after quantity mark");
                this.eat(")");
                let acc: Term = ai;
                for (let j = items.length - 1; j >= 0; j--) {
                  acc = { $: 10, q: items[j]!.q, a: items[j]!.a, b: acc };
                }
                result = acc;
                break;
              }
            }
          } else {
            if (q0 !== 1) throw new Error("parse error: expected a pair after quantity mark");
            if (this.take("<&>")) {
              const b = this.term(vs);
              this.eat(")");
              result = { $: 5, a: a0, b };
            } else {
              let f = a0;
              while (!this.take(")")) {
                const aq = this.quan();
                const x = this.term(vs);
                f = { $: 8, q: aq, f, x };
              }
              result = f;
            }
          }
        }
      } else {
        if (stack.length === 0) return result;
        const fr = stack.pop()!;
        const ai = result;
        result = null;
        if (this.take(",")) {
          fr.items.push({ q: 1, a: ai });
          while (true) {
            const qi = this.quan();
            if (qi === 1 && this.peek() === 40) {
              stack.push(fr);
              break;
            }
            const next = this.term(vs);
            if (this.take(",")) {
              fr.items.push({ q: qi, a: next });
            } else {
              if (qi !== 1) throw new Error("parse error: expected a pair after quantity mark");
              this.eat(")");
              let acc: Term = next;
              for (let j = fr.items.length - 1; j >= 0; j--) {
                acc = { $: 10, q: fr.items[j]!.q, a: fr.items[j]!.a, b: acc };
              }
              result = acc;
              break;
            }
          }
        } else {
          this.eat(")");
          let acc: Term = ai;
          for (let j = fr.items.length - 1; j >= 0; j--) {
            acc = { $: 10, q: fr.items[j]!.q, a: fr.items[j]!.a, b: acc };
          }
          result = acc;
        }
      }
    }
  }

  enu(): Term {
    const ks: number[] = [];
    while (!this.take(">")) {
      const k = this.label(false);
      if (ks.includes(k)) throw new Error("parse error: duplicate enum label");
      ks.push(k);
      this.take(",");
    }
    return { $: 12, ks };
  }

  rwt(vs: string[]): Term {
    this.eat("%");
    const e = this.term(vs);
    this.eat(":");
    const x = this.name();
    this.eat(",");
    const h = this.name();
    this.eat("=>");
    const P = this.term([h, x, ...vs]);
    this.eat(";");
    const f = this.term(vs);
    return { $: 18, e, P, f };
  }

  book(): Def[] {
    const defs: Def[] = [];
    while (true) {
      this.skip();
      if (this.i >= this.b.length) break;
      let k = this.name();
      const o = k === "opaque" && this.peek() !== 58; // ':'
      if (o) k = this.name();
      this.eat(":");
      const T = this.term([]);
      this.eat("=");
      const v = this.term([]);
      defs.push({ id: this.intern.id(k), name: k, T, v, o });
    }
    return defs;
  }
}

export function encodeBendTT(src: string): Uint8Array {
  const p = new Parser(src);
  const defs = p.book();
  const out: number[] = [0x42, 0x54, 0x54, 0x42, 2]; // "BTTB" v2 (4-byte LE u32 + RPN)
  const putU32 = (n: number) => {
    const v = n >>> 0;
    out.push(v & 0xff, (v >>> 8) & 0xff, (v >>> 16) & 0xff, (v >>> 24) & 0xff);
  };
  // Emit post-order RPN bytecode terminated by 255 for single-pass O(N) non-mutual stack decoding.
  // Tag 12 pushes TEnu{Nil{}}, and tag 19 <u32> prepends a label onto top TEnu (emitted in reverse).
  // Iterative post-order RPN emission (handles arbitrarily deep terms/long strings without JS stack overflow)
  type EmitOp = { kind: 0; t: Term } | { kind: 1; tag: number; extra?: number; isU32?: boolean };
  const putTerm = (root: Term) => {
    const stk: EmitOp[] = [{ kind: 0, t: root }];
    while (stk.length > 0) {
      const op = stk.pop()!;
      if (op.kind === 1) {
        out.push(op.tag);
        if (op.extra !== undefined) {
          if (op.isU32) putU32(op.extra);
          else out.push(op.extra);
        }
        continue;
      }
      const t = op.t;
      switch (t.$) {
        case 0: out.push(0); putU32(t.i); break;
        case 1: out.push(1); putU32(t.k); break;
        case 2: stk.push({ kind: 1, tag: 2 }, { kind: 0, t: t.T }, { kind: 0, t: t.x }); break;
        case 3: stk.push({ kind: 1, tag: 3, extra: t.q }, { kind: 0, t: t.f }, { kind: 0, t: t.v }); break;
        case 4: stk.push({ kind: 1, tag: 4 }, { kind: 0, t: t.q }); break;
        case 5: stk.push({ kind: 1, tag: 5 }, { kind: 0, t: t.b }, { kind: 0, t: t.a }); break;
        case 6: stk.push({ kind: 1, tag: 6, extra: t.q }, { kind: 0, t: t.B }, { kind: 0, t: t.A }); break;
        case 7: stk.push({ kind: 1, tag: 7, extra: t.q }, { kind: 0, t: t.f }); break;
        case 8: stk.push({ kind: 1, tag: 8, extra: t.q }, { kind: 0, t: t.x }, { kind: 0, t: t.f }); break;
        case 9: stk.push({ kind: 1, tag: 9, extra: t.q }, { kind: 0, t: t.B }, { kind: 0, t: t.A }); break;
        case 10: stk.push({ kind: 1, tag: 10, extra: t.q }, { kind: 0, t: t.b }, { kind: 0, t: t.a }); break;
        case 11: stk.push({ kind: 1, tag: 11 }, { kind: 0, t: t.h }); break;
        case 12:
          out.push(12);
          for (let i = t.ks.length - 1; i >= 0; i--) {
            out.push(19);
            putU32(t.ks[i]!);
          }
          break;
        case 13: out.push(13); putU32(t.k); break;
        case 14: stk.push({ kind: 1, tag: 14, extra: t.k, isU32: true }, { kind: 0, t: t.m }, { kind: 0, t: t.h }); break;
        case 15: out.push(15); break;
        case 16: stk.push({ kind: 1, tag: 16 }, { kind: 0, t: t.T }, { kind: 0, t: t.b }, { kind: 0, t: t.a }); break;
        case 17: out.push(17); break;
        case 18: stk.push({ kind: 1, tag: 18 }, { kind: 0, t: t.f }, { kind: 0, t: t.P }, { kind: 0, t: t.e }); break;
      }
    }
  };
  putU32(defs.length);
  for (const d of defs) {
    putU32(d.id);
    out.push(d.o ? 1 : 0);
    putTerm(d.T); out.push(255);
    putTerm(d.v); out.push(255);
  }
  return new Uint8Array(out);
}

if (import.meta.main) {
  const [inFile, outFile] = process.argv.slice(2);
  if (!inFile || !outFile) {
    console.error("usage: bun encode.ts <in.bendtt> <out.bendttb>");
    process.exit(2);
  }
  const src = fs.readFileSync(inFile, "utf8");
  fs.writeFileSync(outFile, encodeBendTT(src));
}
