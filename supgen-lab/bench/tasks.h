#ifndef SUPGEN_TASKS_H
#define SUPGEN_TASKS_H

#include <stdint.h>
#include <stddef.h>
#include <string.h>

#define MAX_LIST_LEN 64
#define MAX_EXAMPLES 288
#define NUM_TASKS 18

typedef struct {
    int len;
    int64_t data[MAX_LIST_LEN];
} ListVal;

typedef enum { TY_INT = 0, TY_LIST = 1 } ValType;

typedef struct {
    ValType type;
    int64_t i;
    ListVal l;
} Val;

typedef struct {
    ListVal x;
    ListVal y;
    Val out;
} Example;

typedef struct {
    int id;
    int tier;
    const char *name;
    const char *desc;
    int arity;          /* 1: (x), 2: (x, y) */
    ValType out_type;
    int is_stochastic;  /* 1 for noisy Markov task */
    int val_offset;     /* added to ints for non-negative GPT token IDs */
    int vocab_size;     /* compact token vocab (excluding SEP/SEP2) */
    int n_train;
    int n_test_id;
    int n_test_ood;
    Example train[MAX_EXAMPLES];
    Example test_id[MAX_EXAMPLES];
    Example test_ood[MAX_EXAMPLES];
} Task;

static inline uint64_t rng_next(uint64_t *s) {
    uint64_t x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    return x;
}

static inline int rng_int(uint64_t *s, int lo, int hi) {
    return lo + (int)(rng_next(s) % (uint64_t)(hi - lo + 1));
}

static inline Val make_int(int64_t v) {
    Val r;
    memset(&r, 0, sizeof(r));
    r.type = TY_INT;
    r.i = v;
    return r;
}

static inline Val make_list(const ListVal *lv) {
    Val r;
    memset(&r, 0, sizeof(r));
    r.type = TY_LIST;
    r.l = *lv;
    return r;
}

static inline int val_equal(const Val *a, const Val *b) {
    if (a->type != b->type) return 0;
    if (a->type == TY_INT) return a->i == b->i;
    if (a->l.len != b->l.len) return 0;
    for (int i = 0; i < a->l.len; i++) {
        if (a->l.data[i] != b->l.data[i]) return 0;
    }
    return 1;
}

static void gen_rand_bits(uint64_t *rng, ListVal *lv, int len) {
    lv->len = len;
    for (int i = 0; i < len; i++) lv->data[i] = (int64_t)(rng_next(rng) & 1ULL);
}

static void gen_rand_ints(uint64_t *rng, ListVal *lv, int len, int lo, int hi) {
    lv->len = len;
    for (int i = 0; i < len; i++) lv->data[i] = (int64_t)rng_int(rng, lo, hi);
}

/* Balanced generator for alternating bitstrings */
static void gen_alternating(uint64_t *rng, ListVal *lv, int len, int positive) {
    lv->len = len;
    int start = (int)(rng_next(rng) & 1ULL);
    for (int i = 0; i < len; i++) lv->data[i] = (i + start) & 1;
    if (!positive && len >= 2) {
        int pos = rng_int(rng, 0, len - 2);
        lv->data[pos + 1] = lv->data[pos];
        if ((rng_next(rng) & 1ULL) && len >= 4) {
            int pos2 = rng_int(rng, 0, len - 1);
            lv->data[pos2] ^= 1;
        }
    }
}

/* Balanced generator for palindromes over {0,1,2} */
static void gen_palindrome(uint64_t *rng, ListVal *lv, int len, int positive) {
    lv->len = len;
    for (int i = 0; i < (len + 1) / 2; i++) {
        int64_t v = rng_int(rng, 0, 2);
        lv->data[i] = v;
        lv->data[len - 1 - i] = v;
    }
    if (!positive && len >= 2) {
        int pos = rng_int(rng, 0, len / 2 - 1);
        lv->data[pos] = (lv->data[pos] + 1 + (int64_t)(rng_next(rng) & 1ULL)) % 3;
    }
}

/* Balanced generator for Dyck-1 over {1='(', 0=')'} */
static void gen_dyck1(uint64_t *rng, ListVal *lv, int len, int positive) {
    if (positive) {
        if (len & 1) len--;
        if (len < 2) len = 2;
        lv->len = len;
        int open_rem = len / 2, close_rem = len / 2, depth = 0;
        for (int i = 0; i < len; i++) {
            int pick_open;
            if (open_rem == 0) pick_open = 0;
            else if (depth == 0) pick_open = 1;
            else {
                /* Catalan-ish ballot sampling */
                uint64_t r = rng_next(rng) % (uint64_t)(open_rem + close_rem);
                pick_open = (r < (uint64_t)open_rem);
            }
            if (pick_open) { lv->data[i] = 1; open_rem--; depth++; }
            else { lv->data[i] = 0; close_rem--; depth--; }
        }
    } else {
        int mode = (int)(rng_next(rng) % 4ULL);
        if (mode == 0 && len >= 4) {
            /* Starts with '(' and ends with ')' but dips negative in the middle: () ) ( () */
            if (len & 1) len--;
            lv->len = len;
            lv->data[0] = 1;
            lv->data[1] = 0;
            lv->data[2] = 0;
            lv->data[3] = 1;
            for (int i = 4; i < len; i += 2) {
                lv->data[i] = 1;
                lv->data[i + 1] = 0;
            }
            /* Randomize suffix valid pairs while preserving negative dip */
            if (len >= 6 && (rng_next(rng) & 1ULL)) {
                lv->data[len - 2] = 1;
                lv->data[len - 1] = 0;
            }
        } else if (mode == 1 && len >= 3) {
            /* Starts with '(' and ends with ')' but mismatched count: (() or (())( -> (()( ) */
            gen_dyck1(rng, lv, len, 1);
            if (lv->len >= 4) {
                int p = rng_int(rng, 1, lv->len - 2);
                lv->data[p] ^= 1;
            } else {
                lv->len = 3;
                lv->data[0] = 1; lv->data[1] = 1; lv->data[2] = 0;
            }
        } else if (mode == 2 && len >= 2) {
            /* Equal counts of '(' and ')' but goes negative immediately: )...( */
            if (len & 1) len--;
            if (len < 2) len = 2;
            gen_dyck1(rng, lv, len, 1);
            lv->data[0] = 0;
            lv->data[len - 1] = 1;
        } else {
            gen_rand_bits(rng, lv, len);
            int d = 0, ok = 1;
            for (int i = 0; i < len; i++) {
                d += (lv->data[i] == 1) ? 1 : -1;
                if (d < 0) ok = 0;
            }
            if (ok && d == 0) lv->data[0] ^= 1;
        }
    }
}

/* Ground-truth reference evaluators (ONLY for generating benchmark labels, NEVER given to learner!) */
static Val eval_ground_truth(int task_id, const ListVal *x, const ListVal *y, uint64_t *rng) {
    ListVal out;
    memset(&out, 0, sizeof(out));
    switch (task_id) {
        case 0: { /* parity */
            int64_t acc = 0;
            for (int i = 0; i < x->len; i++) acc ^= (x->data[i] != 0);
            return make_int(acc);
        }
        case 1: { /* bit_invert */
            out.len = x->len;
            for (int i = 0; i < x->len; i++) out.data[i] = (x->data[i] == 0) ? 1 : 0;
            return make_list(&out);
        }
        case 2: { /* prefix_xor */
            out.len = x->len;
            int64_t acc = 0;
            for (int i = 0; i < x->len; i++) { acc ^= (x->data[i] != 0); out.data[i] = acc; }
            return make_list(&out);
        }
        case 3: { /* count_ones */
            int64_t acc = 0;
            for (int i = 0; i < x->len; i++) acc += x->data[i];
            return make_int(acc);
        }
        case 4: { /* alternating_bits */
            int64_t ok = 1;
            for (int i = 0; i + 1 < x->len; i++) {
                if ((x->data[i] != 0) == (x->data[i + 1] != 0)) { ok = 0; break; }
            }
            return make_int(ok);
        }
        case 5: { /* is_palindrome */
            int64_t ok = 1;
            for (int i = 0; i < x->len; i++) {
                if (x->data[i] != x->data[x->len - 1 - i]) { ok = 0; break; }
            }
            return make_int(ok);
        }
        case 6: { /* running_sum */
            out.len = x->len;
            int64_t acc = 0;
            for (int i = 0; i < x->len; i++) { acc += x->data[i]; out.data[i] = acc; }
            return make_list(&out);
        }
        case 7: { /* poly_2x_plus_1 */
            out.len = x->len;
            for (int i = 0; i < x->len; i++) out.data[i] = 2 * x->data[i] + 1;
            return make_list(&out);
        }
        case 8: { /* dot_product */
            int64_t acc = 0;
            int n = x->len < y->len ? x->len : y->len;
            for (int i = 0; i < n; i++) acc += x->data[i] * y->data[i];
            return make_int(acc);
        }
        case 9: { /* fsm_mod3_bin */
            int64_t s = 0;
            for (int i = 0; i < x->len; i++) s = (2 * s + x->data[i]) % 3;
            return make_int(s);
        }
        case 10: { /* dyck1_balanced */
            int64_t d = 0;
            int ok = 1;
            for (int i = 0; i < x->len; i++) {
                d += (x->data[i] == 1) ? 1 : -1;
                if (d < 0) { ok = 0; break; }
            }
            return make_int(ok && d == 0);
        }
        case 11: { /* adj_equal_count */
            int64_t acc = 0;
            for (int i = 0; i + 1 < x->len; i++) acc += (x->data[i] == x->data[i + 1]);
            return make_int(acc);
        }
        case 12: { /* sum_of_squares */
            int64_t acc = 0;
            for (int i = 0; i < x->len; i++) acc += x->data[i] * x->data[i];
            return make_int(acc);
        }
        case 13: { /* count_evens */
            int64_t acc = 0;
            for (int i = 0; i < x->len; i++) acc += ((x->data[i] & 1) == 0);
            return make_int(acc);
        }
        case 14: { /* double_then_reverse */
            out.len = x->len;
            for (int i = 0; i < x->len; i++) out.data[i] = 2 * x->data[x->len - 1 - i];
            return make_list(&out);
        }
        case 15: { /* max_prefix_sum */
            int64_t acc = 0, mx = 0;
            for (int i = 0; i < x->len; i++) {
                acc += x->data[i];
                if (acc > mx) mx = acc;
            }
            return make_int(mx);
        }
        case 16: { /* next_tok_mod2_sum: x_n = xor(last(x), len(x) mod 2) */
            int64_t last = x->len > 0 ? x->data[x->len - 1] : 0;
            return make_int((last != 0) ^ (x->len & 1));
        }
        case 17: { /* next_tok_noisy_markov: 4-state Markov (0.55:+1, 0.30:+2, 0.10:+0, 0.05:+3) */
            int64_t last = x->len > 0 ? x->data[x->len - 1] : 0;
            uint64_t r = rng_next(rng) % 100ULL;
            int delta = (r < 55) ? 1 : (r < 85) ? 2 : (r < 95) ? 0 : 3;
            return make_int((last + delta) % 4);
        }
    }
    return make_int(0);
}

static void fill_split(Task *t, Example *arr, int count, int min_len, int max_len, uint64_t *rng) {
    for (int i = 0; i < count; i++) {
        memset(&arr[i], 0, sizeof(Example));
        int len = rng_int(rng, min_len, max_len);
        switch (t->id) {
            case 0: case 1: case 2: case 3: case 9:
                gen_rand_bits(rng, &arr[i].x, len);
                break;
            case 4:
                gen_alternating(rng, &arr[i].x, len, i & 1);
                break;
            case 5:
                gen_palindrome(rng, &arr[i].x, len, i & 1);
                break;
            case 6: case 7: case 12: case 14:
                gen_rand_ints(rng, &arr[i].x, len, 0, 2);
                break;
            case 8:
                gen_rand_ints(rng, &arr[i].x, len, 0, 2);
                gen_rand_ints(rng, &arr[i].y, len, 0, 2);
                break;
            case 10:
                gen_dyck1(rng, &arr[i].x, len, i & 1);
                break;
            case 11: case 13:
                gen_rand_ints(rng, &arr[i].x, len, 0, 3);
                break;
            case 15:
                gen_rand_ints(rng, &arr[i].x, len, -2, 2);
                break;
            case 16: {
                /* Generate genuine prefix of the deterministic period-4 recurrence */
                arr[i].x.len = len;
                arr[i].x.data[0] = (int64_t)(rng_next(rng) & 1ULL);
                for (int j = 1; j < len; j++) {
                    arr[i].x.data[j] = (arr[i].x.data[j - 1] != 0) ^ (j & 1);
                }
                break;
            }
            case 17: {
                /* Generate prefix from the 4-state Markov chain */
                arr[i].x.len = len;
                arr[i].x.data[0] = rng_int(rng, 0, 3);
                for (int j = 1; j < len; j++) {
                    uint64_t r = rng_next(rng) % 100ULL;
                    int d = (r < 55) ? 1 : (r < 85) ? 2 : (r < 95) ? 0 : 3;
                    arr[i].x.data[j] = (arr[i].x.data[j - 1] + d) % 4;
                }
                break;
            }
        }
        arr[i].out = eval_ground_truth(t->id, &arr[i].x, &arr[i].y, rng);
    }
}

static void init_all_tasks(Task tasks[NUM_TASKS]) {
    static const struct {
        int tier;
        const char *name;
        const char *desc;
        int arity;
        ValType out_type;
        int is_stochastic;
        int val_offset;
        int vocab_size;
    } meta[NUM_TASKS] = {
        {1, "parity",              "XOR parity of bitstring",                 1, TY_INT,  0, 0, 2},
        {1, "bit_invert",          "Bitwise inversion map(not)",              1, TY_LIST, 0, 0, 2},
        {1, "prefix_xor",          "Running prefix XOR scanl(xor)",           1, TY_LIST, 0, 0, 2},
        {1, "count_ones",          "Sum/count of 1-bits",                     1, TY_INT,  0, 0, 65},
        {1, "alternating_bits",    "1 iff adjacent bits always differ",       1, TY_INT,  0, 0, 2},
        {1, "is_palindrome",       "1 iff sequence equals its reverse",       1, TY_INT,  0, 0, 3},
        {2, "running_sum",         "Inclusive prefix sum scanl(add)",         1, TY_LIST, 0, 0, 70},
        {2, "poly_2x_plus_1",      "Elementwise 2x + 1 over list",            1, TY_LIST, 0, 0, 8},
        {2, "dot_product",         "Inner product sum(zipWith(mul, x, y))",   2, TY_INT,  0, 0, 110},
        {2, "fsm_mod3_bin",        "3-state DFA: MSB binary value mod 3",     1, TY_INT,  0, 0, 3},
        {2, "dyck1_balanced",      "Dyck-1 balanced parens (1='(', 0=')')",   1, TY_INT,  0, 0, 2},
        {2, "adj_equal_count",     "Count adjacent equal pairs",              1, TY_INT,  0, 0, 65},
        {3, "sum_of_squares",      "Sum of squared elements",                 1, TY_INT,  0, 0, 230},
        {3, "count_evens",         "Count even elements in list",             1, TY_INT,  0, 0, 65},
        {3, "double_then_reverse", "Double each element then reverse",        1, TY_LIST, 0, 0, 8},
        {3, "max_prefix_sum",      "Max prefix sum over signed deltas",       1, TY_INT,  0, 2, 120},
        {3, "next_tok_mod2_sum",   "Deterministic period-4 next-token law",   1, TY_INT,  0, 0, 2},
        {3, "next_tok_noisy_markov","Stochastic 4-state Markov next token",   1, TY_INT,  1, 0, 4}
    };

    for (int i = 0; i < NUM_TASKS; i++) {
        memset(&tasks[i], 0, sizeof(Task));
        tasks[i].id = i;
        tasks[i].tier = meta[i].tier;
        tasks[i].name = meta[i].name;
        tasks[i].desc = meta[i].desc;
        tasks[i].arity = meta[i].arity;
        tasks[i].out_type = meta[i].out_type;
        tasks[i].is_stochastic = meta[i].is_stochastic;
        tasks[i].val_offset = meta[i].val_offset;
        tasks[i].vocab_size = meta[i].vocab_size;

        uint64_t rng = 0x9E3779B97F4A7C15ULL ^ ((uint64_t)(i + 1) * 0xBF58476D1CE4E5B9ULL);
        int is_list = (meta[i].out_type == TY_LIST);
        int is_2arg = (meta[i].arity == 2);
        /* Train: short sequences len 2..6; OOD: 2x-10x longer (up to 60 for scalar, 24-30 for list/2-arg) */
        int ood_min = 12;
        int ood_max = is_list ? 28 : (is_2arg ? 24 : 56);
        if (i == 17) {
            tasks[i].n_train = 280;
            tasks[i].n_test_id = 120;
            tasks[i].n_test_ood = 280;
            fill_split(&tasks[i], tasks[i].train, tasks[i].n_train, 2, 6, &rng);
            fill_split(&tasks[i], tasks[i].test_id, tasks[i].n_test_id, 2, 6, &rng);
            fill_split(&tasks[i], tasks[i].test_ood, tasks[i].n_test_ood, 12, 48, &rng);
        } else if (i == 10) {
            tasks[i].n_train = 36;
            tasks[i].n_test_id = 32;
            tasks[i].n_test_ood = 48;
            fill_split(&tasks[i], tasks[i].train, tasks[i].n_train, 2, 8, &rng);
            fill_split(&tasks[i], tasks[i].test_id, tasks[i].n_test_id, 2, 8, &rng);
            fill_split(&tasks[i], tasks[i].test_ood, tasks[i].n_test_ood, 16, 56, &rng);
        } else {
            tasks[i].n_train = 28;
            tasks[i].n_test_id = 32;
            tasks[i].n_test_ood = 48;
            fill_split(&tasks[i], tasks[i].train, tasks[i].n_train, 2, 6, &rng);
            fill_split(&tasks[i], tasks[i].test_id, tasks[i].n_test_id, 2, 6, &rng);
            fill_split(&tasks[i], tasks[i].test_ood, tasks[i].n_test_ood, ood_min, ood_max, &rng);
        }
    }
}

#endif
