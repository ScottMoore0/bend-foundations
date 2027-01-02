# `supgen-lab` — EAL-Guarded Superposition $\lambda$-Term Learner & Anti-Cheat Benchmark Suite

A self-contained, zero-dependency native C11 (`clang-19`) implementation of a **genuine, non-cheating symbolic $\lambda$-term learner** (`SupGen`) benchmarked head-to-head against a **real trained Tiny Neural GPT** across 18 progressive algorithmic, automaton, grammar, arithmetic, and structured/stochastic next-token tasks.

> **Why this exists:** Naive "$\lambda$-term learners" often cheat by Church-encoding floating-point weight arrays or lookup tables. `supgen-lab` enforces anti-cheat **by construction**: every hypothesis is a strictly bounded, human-inspectable, EAL-total $\lambda$-term (`ast_size <= 24`, **0 float weights**, **0 lookup tables**).

## Architecture

- **`engine/supgen.c`** — Native C11 EAL + Superposition + ObsPrune + Wake–Sleep $\lambda$-learner:
  1. **Strict Anti-Cheat EAL Hypothesis Language:** Typed total $\lambda$/combinator AST with `ast_size <= 24`, constants `{0, 1, []}`, variables `{x, y, a, b, p}`, total ops `{add, sub, mul, mod2, xor, and, not, eq, lt, if, cons, head, tail, len, rev, λ-let}`, EAL-guarded structural combinators `{map, filter, foldl, foldr, scanl, zipWith, iterate}`, and learned Wake–Sleep libraries `{L0, L1, ...}`. Zero float weights, zero lookup tables, guaranteed termination.
  2. **Type-Directed EAL Enumeration:** Bottom-up stratified synthesis across `Fn1 (Int->Int)`, `Fn2 ((Int,Int)->Int)`, `ListExpr`, and `IntExpr` with iterative deepening (`12 -> 16 -> 24`).
  3. **Observational-Equivalence Pruning (`ObsPrune`):** 64-bit FNV-1a hashing + exact vector verification retains only the minimum-MDL-cost representative per equivalence class (~87%–98% pruning).
  4. **Superposition Batch Evaluation (`Superposition`):** Evaluates superposed batches of up to 32 candidate terms sharing common inputs/traversals in a single cache-friendly pass, with runtime bit-exact verification against independent single-term AST evaluation (`0` mismatches).
  5. **Wake–Sleep Library Learning (`DreamCoder` / `Stitch`):** Extracts recurring sub-$\lambda$-abstractions (`L0`, `L1`, `L2`, ...) strictly when total corpus MDL (including library definition bits and `log2(|DSL|)` symbol overhead) decreases.
- **`bench/tasks.h`** — Shared deterministic 18-task benchmark generator across 3 tiers (Tier 1: bit/sequence laws; Tier 2: arithmetic, 3-state mod-3 DFA, Dyck-1 balanced parens, adjacent pairs; Tier 3: compositional list transforms + deterministic and stochastic next-token prediction), each with short training sequences and held-out **in-distribution (ID)** + **2x–10x OOD length-extrapolation** test splits.
- **`bench/tiny_gpt.c`** — Real native C11 causal decoder-only Transformer (`L=2, H=2, d=16, ff=32`, LayerNorm, SiLU MLP, sinusoidal positional encodings, AdamW) with analytical backpropagation verified via finite-difference gradient check (`max_abs < 1e-10`, `max_rel < 1e-7`), trained and evaluated on the **exact same** splits as `SupGen`.
- **`bench/run_bench.py`** — Reproducible build, ASan/UBSan check, grad-check, full head-to-head benchmark runner, and `RESULTS.md` generator.

## Quick Start

```bash
python3 supgen-lab/bench/run_bench.py
```

Or compile and run manually (using `/dev/shm` to keep the source tree binary-free):

```bash
clang-19 -O3 -std=c11 -Wall -Wextra -Werror supgen-lab/engine/supgen.c -lm -o /dev/shm/supgen
clang-19 -O3 -std=c11 -Wall -Wextra -Werror supgen-lab/bench/tiny_gpt.c -lm -o /dev/shm/tiny_gpt
/dev/shm/supgen
/dev/shm/tiny_gpt --grad-check
```

## Empirical Summary

See **[RESULTS.md](RESULTS.md)** for all 18 learned $\lambda$-terms, Wake–Sleep library compression tables, ASan/UBSan verification, and full head-to-head SupGen vs. Tiny GPT numbers (including an honest breakdown of where pure discrete $\lambda$-induction crushes Tiny GPT on deterministic OOD generalization and where Tiny GPT beats pure discrete $\lambda$-terms in predictive cross-entropy on stochastic Markov transitions).
