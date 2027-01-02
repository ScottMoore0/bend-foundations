# `bendtt-laws`: Pure Bend 2 Proof of Victor Taelin's 3 Core Laws

Self-contained, pure Bend 2 formalization (`0 @unsafe`, `0 ?TODO`, `0 axioms`, **zero assumed termination**) of minimal BendTT core (`Empty`, `Unit`, `Bit`/`If`, `Pair`/`LetPair`, affine `Lam`/`Apply`, `Eq`/`Rfl`/`Rwt`) and the BendRT flat stackless worklist/continuation machine (`Code`, `compile`, `Frame`, `MachineState`, `mstep`, `mrun`).

## The 3 Laws ([LAWS.bend](./LAWS.bend))

`LAWS.bend` declares **only** these 3 top-level laws (`bend2 --check-only` reports `Error: 3 TODOs found.`):

```bend
# Law 1 (Termination): every closed live well-typed term genuinely halts
# with a concrete value and finite small-step derivation.
law law_1_termination:
  for +t: Core.Term
  for +ty: Core.Ty
  for +ht: Core.HasType(Nil{}, t, ty)
  for +lv: {Core.live(t) == True{} : Bool}
  Core.Halts<t>

# Law 2 (Consistency): no closed live well-typed term has type Empty.
law law_2_consistency:
  for +t: Core.Term
  for +ht: Core.HasType(Nil{}, t, Core.TEmpty{})
  for +lv: {Core.live(t) == True{} : Bool}
  Empty

# Law 3 (Correctness): compiled flat stackless machine agrees with core interpreter.
law law_3_compiler_agrees:
  for +t: Core.Term
  for +ty: Core.Ty
  for +ht: Core.HasType(Nil{}, t, ty)
  for +lv: {Core.live(t) == True{} : Bool}
  {Core.mrun(Core.compile(t)) == Core.eval(t) : Maybe<&2, Core.Term>}
```

## Proof Architecture ([Core.bend](./Core.bend), [PROOF.bend](./PROOF.bend))

1. **Law 1 — Genuine Termination (Zero Assumed Termination):**
   - `uses(t, k)` tracks free occurrences with branch-sharing `Nat.max` on `If` (matching Bend's affine linearity); `live(t)` enforces `uses <= 1` at every `Lam` and `LetPair` binder.
   - `uses_subst` proves the exact closed-value substitution law `uses(subst(t, k, v), j) == uses(t, bump(k, j))`, yielding `live_subst` and `weight_subst_affine`: affine substitution never duplicates a redex (`weight(subst(t, k, v)) <= weight(t) + weight(v)`).
   - `step_inv` proves simultaneously for every small step `step(t) == Some{u}`: **Preservation** (`HasType`), **Liveness Preservation** (`live(u) == True{}`), and **Strict Measure Decrease** (`weight(u) < weight(t)`).
   - `term_wf` performs explicit well-founded `Nat` induction on `k >= weight(t)` combining `progress` + `step_inv` to construct `Halts<t>` exhibiting the concrete normal-form value `val`, exact step count `n`, and finite derivation `Steps<t, val, n>`.
2. **Law 2 — Consistency (Directly from Law 1):**
   - Invokes `Laws.law_1_termination(t, TEmpty{}, ht, lv)` -> transports `HasType(Nil{}, t, TEmpty{})` along `Steps<t, v, n>` via `preservation_steps` -> derives `Empty` via `canonical_empty`.
3. **Law 3 — BendRT Flat Stackless Compiler Correctness:**
   - `compile : Term -> Code` translates every core construct into flat stackless `Code`; `mstep` executes O(1) `Cut`/`Tail`/`Return` transitions over an explicit `List<&2, Frame>` continuation worklist (`FIf`, `FPairL`, `FPairR`, `FLetPair`, `FAppL`, `FAppR`, `FRwt`).
   - `focus_step` (Lemma A) proves by structural induction on `focus_cost(st)` that administrative steps preserve `plug_state(st)` while strictly decreasing `focus_cost` (`<= 3 * weight(plug_state(st))`), and computation steps match `Core.step(plug_state(st))` via `plug_step` + `decompile_csubst`.
   - `machine_follows_steps` (Lemma B) simulates the exact `Steps<t, val, n>` witness from Law 1, proving `mrun(compile(t)) == Some{val} == eval(t)`.
4. **Non-Vacuity Witness:**
   - `PROOF.bend` includes `witness_prog = ((λx: Bit. if x then () else ()) B1)` with concrete `HasType`, `live == True{}`, `Halts`, `eval == Some{MkUnit{}}`, and `mrun(compile) == Some{MkUnit{}}` proofs.

## File Sizes & Triple Mechanical Verification

| File | Lines |
|---|---:|
| `bendtt-laws/Core.bend` | 420 |
| `bendtt-laws/LAWS.bend` | 26 |
| `bendtt-laws/PROOF.bend` | 2792 |

| Check | Command | Result | Wall Time |
|---|---|---|---:|
| Law completeness | `bun bend2/main.ts bendtt-laws/LAWS.bend --check-only` | `Error: 3 TODOs found.` | — |
| Bend 2 checker | `bun bend2/main.ts bendtt-laws/PROOF.bend --check-only` | `ALL PROOFS CHECK` | `0.30s` |
| Pure-Bend `bendtt-bend` | `BENDTT=/dev/shm/bendtt-bend bun bend2/main.ts bendtt-laws/PROOF.bend --verdict` | `ALL PROOFS CHECK` | `0.60s` |
| Lean 4 `bendtt-sct` | `BENDTT=./foundations/.lake/build/bin/bendtt-sct bun bend2/main.ts bendtt-laws/PROOF.bend --verdict` | `ALL PROOFS CHECK` | `21.40s` |
