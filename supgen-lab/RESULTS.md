# SupGen vs. Tiny Neural GPT — Empirical Benchmark Results

All numbers below are produced directly by native `clang-19 -O3` binaries (`supgen.c` and `tiny_gpt.c`) evaluated on identical train, held-out in-distribution (ID), and held-out **2x–10x OOD length-extrapolation** splits (`tasks.h`).

## 1. Verification & Engine Telemetry

| Check / Metric | Result |
|---|---|
| **Compiler** | `clang-19 -O3 -std=c11 -Wall -Wextra -Werror` (0 warnings) |
| **ASan + UBSan (`supgen.c`)** | **PASS (0 memory / UB errors)** |
| **ASan + UBSan (`tiny_gpt.c`)** | **PASS (0 memory / UB errors)** |
| **TinyGPT Backprop Grad-Check** | `TinyGPT finite-difference grad check (48 random params): max_abs=2.929e-11 max_rel=9.864e-08 [PASS]` |
| **Anti-Cheat Audit** | **PASS** (`ast_size <= 24`, `0` float weights, `0` lookup tables, EAL total termination) |
| **Total SupGen Runtime (all 18 tasks + Wake–Sleep)** | **7497.2 ms** (single-threaded) |
| **Tasks Solved** | **18/18** (Wake 1 `[<=12]`: 15, Wake 2 `[<=24+Libs]`: +3 new, 1 stochastic MDL-upgraded) |
| **ObsPrune Reduction** | `2,512,355` candidates -> `2,186,736` pruned (**87.04%** reduction) |
| **Superposition Batch Eval** | `62,892` batches, `1,815,558` superposed terms; **`656` verified vs. single-term eval, `0` mismatches** |

## 2. Wake–Sleep Library Learning (`DreamCoder` / `Stitch` Compression)

- **Sleep Pass 1 (after Wake Round 1, `ast_size <= 12`):** extracted **2** libraries, reducing solved-corpus MDL from **568.8 bits** to **561.5 bits** (`-7.2` bits net after paying full library definition cost and increased `log2(|DSL|)` symbol entropy).
- **Wake Round 2 (`ast_size <= 24` + learned libraries):** solved the remaining 3 deep automaton/grammar/compositional tasks (`fsm_mod3_bin`, `dyck1_balanced`, `max_prefix_sum`) and upgraded `next_tok_noisy_markov` from a suboptimal 11-node approximation (`CE=1.830`) to the exact Bayes-optimal 14-node MAP predictor (`CE=1.668`).
- **Sleep Pass 2 (post-round compression across all 18 tasks):** extracted **+1** library (`L2`), reducing total 18-task corpus MDL from **792.3 bits** to **790.0 bits** (`-2.3` bits net).

| Library | Learned Definition | AST Size | Corpus Uses | Net MDL Saved |
|---|---|---:|---:|---:|
| `L0` | `λp. (foldl (λa b. (and a b)) 1 p)` | 6 | 2 | **-3.2 bits** |
| `L1` | `λp. (foldl (λa b. (add a b)) 0 p)` | 6 | 2 | **-4.0 bits** |
| `L2` | `λp. (scanl (λa b. (add a b)) 0 p)` | 6 | 2 | **-2.3 bits** |

## 3. All 18 Learned Human-Inspectable $\lambda$-Terms

| # | Tier | Task | Round | AST | Prog Bits | Solve (ms) | Learned $\lambda$-Term (0 weights, EAL-total) |
|---:|:---:|---|:---:|---:|---:|---:|---|
| 1 | T1 | `parity` | Wake 1 | 6 | 29.1 | 68.0 | `λx. (foldl (λa b. (xor a b)) 0 x)` |
| 2 | T1 | `bit_invert` | Wake 1 | 4 | 19.4 | 5.2 | `λx. (map (λa. (not a)) x)` |
| 3 | T1 | `prefix_xor` | Wake 1 | 6 | 29.1 | 5.2 | `λx. (scanl (λa b. (xor a b)) 0 x)` |
| 4 | T1 | `count_ones` | Wake 1 | 5 | 24.3 | 68.7 | `λx. (len (filter (λa. (mod2 a)) x))` |
| 5 | T1 | `alternating_bits` | Wake 1 | 8 | 38.9 | 66.0 | `λx. (L0 (zipWith (λa b. (sub a b)) x (tail x)))` |
| 6 | T1 | `is_palindrome` | Wake 1 | 8 | 38.9 | 91.5 | `λx. (L0 (zipWith (λa b. (eq a b)) x (rev x)))` |
| 7 | T2 | `running_sum` | Wake 1 | 2 | 9.7 | 6.5 | `λx. (L2 x)` |
| 8 | T2 | `poly_2x_plus_1` | Wake 1 | 7 | 34.0 | 6.9 | `λx. (map (λa. (add 1 (add a a))) x)` |
| 9 | T2 | `dot_product` | Wake 1 | 7 | 34.0 | 173.6 | `λx y. (L1 (zipWith (λa b. (mul a b)) x y))` |
| 10 | T2 | `fsm_mod3_bin` | Wake 2B | 16 | 77.7 | 295.9 | `λx. (foldl (λa b. ((λv. (if (eq v (mod2 v)) (add v v) 1)) (sub a b))) 0 x)` |
| 11 | T2 | `dyck1_balanced` | Wake 2B | 15 | 72.9 | 388.5 | `λx. (eq (foldl (λa b. (if (and a b) (add 1 a) (sub a 1))) 1 x) 1)` |
| 12 | T2 | `adj_equal_count` | Wake 1 | 8 | 38.9 | 96.6 | `λx. (L1 (zipWith (λa b. (eq a b)) x (tail x)))` |
| 13 | T3 | `sum_of_squares` | Wake 1 | 8 | 38.9 | 88.3 | `λx. (foldl (λa b. (add a (mul b b))) 0 x)` |
| 14 | T3 | `count_evens` | Wake 1 | 6 | 29.1 | 103.3 | `λx. (len (filter (λa. (not (mod2 a))) x))` |
| 15 | T3 | `double_then_reverse` | Wake 1 | 6 | 29.1 | 6.5 | `λx. (map (λa. (add a a)) (rev x))` |
| 16 | T3 | `max_prefix_sum` | Wake 2B | 10 | 48.6 | 497.4 | `λx. (foldl (λa b. (if (lt a b) b a)) 0 (L2 x))` |
| 17 | T3 | `next_tok_mod2_sum` | Wake 1 | 9 | 43.7 | 65.7 | `λx. (foldl (λa b. (not b)) 0 (zipWith (λa b. a) x (tail x)))` |
| 18 | T3 | `next_tok_noisy_markov` | Wake 2B | 14 | 68.0 | 3786.4 | `λx. ((λv. (if (lt 1 (sub v 1)) 0 (add 1 v))) (head (rev x)))` |

## 4. Head-to-Head: SupGen (0 weights) vs. Tiny Neural GPT (Trained Weights)

Tiny GPT architecture: `L=2,H=2,d=16,ff=32` (causal decoder-only Transformer, SiLU MLP, LayerNorm, sinusoidal positional encodings, AdamW; parameter MDL credited at generous **INT8 = 8 bits/param**; FP32 is 4x higher).

| # | Task | SupGen ID | GPT ID | **SupGen OOD (2x–10x)** | **GPT OOD (2x–10x)** | SupGen CE (bpt) | GPT CE (bpt) | SupGen MDL (bits) | GPT MDL INT8 (bits) |
|---:|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | `parity` | 100.0% | 50.0% | **100.0%** | 47.9% | 0.000 | 2.986 | **29.1** | 36767 |
| 2 | `bit_invert` | 100.0% | 62.5% | **100.0%** | 0.0% | 0.000 | 3.782 | **19.4** | 40278 |
| 3 | `prefix_xor` | 100.0% | 46.9% | **100.0%** | 0.0% | 0.000 | 5.392 | **29.1** | 41962 |
| 4 | `count_ones` | 100.0% | 100.0% | **100.0%** | 0.0% | 0.000 | 17.698 | **24.3** | 54105 |
| 5 | `alternating_bits` | 100.0% | 71.9% | **100.0%** | 52.1% | 0.000 | 2.179 | **38.9** | 36729 |
| 6 | `is_palindrome` | 100.0% | 75.0% | **100.0%** | 50.0% | 0.000 | 5.669 | **38.9** | 37160 |
| 7 | `running_sum` | 100.0% | 37.5% | **100.0%** | 0.0% | 0.000 | 13.716 | **9.7** | 67456 |
| 8 | `poly_2x_plus_1` | 100.0% | 31.2% | **100.0%** | 0.0% | 0.000 | 6.687 | **34.0** | 44293 |
| 9 | `dot_product` | 100.0% | 21.9% | **100.0%** | 2.1% | 0.000 | 15.757 | **34.0** | 65892 |
| 10 | `fsm_mod3_bin` | 100.0% | 28.1% | **100.0%** | 47.9% | 0.000 | 5.656 | **77.7** | 37159 |
| 11 | `dyck1_balanced` | 100.0% | 84.4% | **100.0%** | 62.5% | 0.000 | 4.407 | **72.9** | 36836 |
| 12 | `adj_equal_count` | 100.0% | 31.2% | **100.0%** | 2.1% | 0.000 | 18.465 | **38.9** | 54142 |
| 13 | `sum_of_squares` | 100.0% | 34.4% | **100.0%** | 0.0% | 0.000 | 21.533 | **38.9** | 97850 |
| 14 | `count_evens` | 100.0% | 43.8% | **100.0%** | 0.0% | 0.000 | 19.569 | **29.1** | 54195 |
| 15 | `double_then_reverse` | 100.0% | 34.4% | **100.0%** | 0.0% | 0.000 | 6.711 | **29.1** | 44778 |
| 16 | `max_prefix_sum` | 100.0% | 31.2% | **100.0%** | 22.9% | 0.000 | 11.798 | **48.6** | 68342 |
| 17 | `next_tok_mod2_sum` | 100.0% | 100.0% | **100.0%** | 47.9% | 0.000 | 6.937 | **43.7** | 36957 |
| 18 | `next_tok_noisy_markov` | 50.8% | 49.2% | **57.1%** | 57.5% | 1.668 | 1.589 | **543.1** | 37597 |

## 5. Aggregate Summary & Honest Analysis (Wins AND Limits)

### Where SupGen Crushes Tiny GPT — Deterministic Algorithmic & Structured Laws (Tasks 1–17)
- **In-Distribution Accuracy (17 deterministic tasks):** SupGen **100.0%** vs. Tiny GPT **52.0%**.
- **2x–10x OOD Length Generalization (17 deterministic tasks):** SupGen **100.0%** (exact 100.0% on all 17 tasks!) vs. Tiny GPT **19.7%** (collapses to 0.0% on 7/17 tasks and near-chance on parity, mod-3 DFA, palindrome, Dyck-1, and periodic recurrence).
- **Total OOD MDL across Tasks 1–17:** SupGen **636.4 bits** vs. Tiny GPT **854,902 bits** (**1343x** compression advantage at INT8; **5373x** at FP32).
- **Notable emergent symbolic discoveries:**
  - On `fsm_mod3_bin`, SupGen discovered the 16-node algebraic reduction using $2 \equiv -1 \pmod 3$: `λx. (foldl (λa b. ((λv. (if (eq v (mod2 v)) (add v v) 1)) (sub a b))) 0 x)` — 7 nodes shorter than the textbook `(2s+b) mod 3` transition.
  - On `dyck1_balanced`, SupGen discovered a 15-node self-trapping sink invariant (`{a <= 0}` is absorbing under `if (and a b) (add 1 a) (sub a 1)`) achieving 100.0% exact generalization to arbitrary nesting depth and 10x length.
  - On `next_tok_mod2_sum`, SupGen discovered the equivalent period-4 lag-2 recurrence `not(x[n-2])` with 100.0% OOD accuracy, whereas Tiny GPT scored 100.0% ID but collapsed to 47.9% OOD.

### Where Tiny GPT Beats Pure Discrete SupGen — Stochastic Sequence Modeling (Task 18: `next_tok_noisy_markov`)
- Ground-truth generator: 4-state Markov chain with transition probabilities `(0.55: +1, 0.30: +2, 0.10: +0, 0.05: +3) mod 4`, true Shannon entropy rate **1.489 bits/token**.
- **Predictive Cross-Entropy (OOD):** **Tiny GPT `1.589 bits/token`** vs. **SupGen `1.668 bits/token`** (**Tiny GPT wins by `0.080 bits/token`** and also edges out top-1 OOD accuracy `57.5%` vs. `57.1%`).
- **Why:** A pure discrete $\lambda$-term can only output a single hard MAP prediction `(last + 1) mod 4` plus a uniform residual over the remaining 3 symbols (`floor ≈ 1.66–1.71 bits/token`), whereas Tiny GPT's continuous softmax logits faithfully model the entire graded 4-way conditional distribution `(0.55, 0.30, 0.10, 0.05)`.
- **Finite-Sample vs. Asymptotic MDL Crossover:** At $N = 280$ test tokens, SupGen still wins total MDL (`543.1` bits vs. `37597` bits) because Tiny GPT pays `37152` bits for its `4644` weights. However, for stream lengths above **$N^* \approx 466,054$ tokens** (INT8), Tiny GPT's `0.080 bpt` entropy advantage amortizes its parameter cost and beats pure discrete $\lambda$-induction in total MDL too.
- **Combinatorial Limit of Pure Enumeration:** Without ObsPrune (which eliminated **87.04%** of search states), Superposition batching, and Wake–Sleep library compression, exhaustive search over `ast_size <= 24` explodes exponentially beyond ~12–15 nodes. Scaling beyond `ast_size <= 24` or modeling stochastic language distributions motivates **neuro-symbolic hybrids** (exact $\lambda$-programs for algorithmic structure + lightweight probabilistic/neural residual heads for stochastic uncertainty).
