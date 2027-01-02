#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#include "../bench/tasks.h"

#define MAX_AST_NODES 24
#define MAX_POOL_NODES 262144
#define MAX_LIBS 8
#define SUP_BATCH_SIZE 32
#define VAL_CLAMP 1000000000LL
#define BASE_DSL_SYMBOLS 26

#define PROBE1_N 16
#define PROBE2_N 20

static const int64_t PROBE1[PROBE1_N] = {
    -3, -2, -1, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 15
};
static const int64_t PROBE2_A[PROBE2_N] = {
    0, 0, 1, 1, 2, 2, 3, 3, -1, -1, 0, 1, 2, -2, 4, 5, 1, 2, 3, 0
};
static const int64_t PROBE2_B[PROBE2_N] = {
    0, 1, 0, 1, 0, 1, 0, 1,  0,  1, 2, 2, 2,  1, 1, 2, 3, 3, 2, 3
};

typedef enum {
    OP_CONST_0 = 0,
    OP_CONST_1,
    OP_CONST_NIL,
    OP_VAR_X,
    OP_VAR_Y,
    OP_VAR_A,
    OP_VAR_B,
    OP_VAR_P,
    OP_NOT,
    OP_MOD2,
    OP_ADD,
    OP_SUB,
    OP_MUL,
    OP_XOR,
    OP_AND,
    OP_EQ,
    OP_LT,
    OP_IF,
    OP_APP1,
    OP_LEN,
    OP_HEAD,
    OP_TAIL,
    OP_REV,
    OP_CONS,
    OP_MAP,
    OP_FILTER,
    OP_FOLDL,
    OP_FOLDR,
    OP_SCANL,
    OP_ZIPWITH,
    OP_ITERATE,
    OP_LIB_CALL,
    OP_KIND_COUNT
} OpKind;

typedef struct {
    OpKind op;
    int c[3];
    int lib_id;
    uint8_t size;
    uint8_t eal_depth;
} AstNode;

typedef struct {
    AstNode *nodes;
    int count;
    int cap;
} NodePool;

typedef struct {
    int id;
    char name[16];
    ValType param_type;
    ValType ret_type;
    int body_node;      /* in global lib_pool */
    int body_size;
    int uses;
    double mdl_saved;
} Library;

typedef struct {
    NodePool pool;
    Library libs[MAX_LIBS];
    int n_libs;
} LibStore;

typedef struct {
    const ListVal *x;
    const ListVal *y;
    int64_t a;
    int64_t b;
    int has_p;
    Val p;
    const LibStore *ls;
} EvalEnv;

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static inline int64_t clamp64(__int128 v) {
    if (v > VAL_CLAMP) return VAL_CLAMP;
    if (v < -VAL_CLAMP) return -VAL_CLAMP;
    return (int64_t)v;
}

static inline int64_t safe_add(int64_t a, int64_t b) { return clamp64((__int128)a + (__int128)b); }
static inline int64_t safe_sub(int64_t a, int64_t b) { return clamp64((__int128)a - (__int128)b); }
static inline int64_t safe_mul(int64_t a, int64_t b) { return clamp64((__int128)a * (__int128)b); }
static inline int64_t safe_mod2(int64_t a) { return (a & 1LL) ? 1LL : 0LL; }

static void pool_init(NodePool *p, int cap) {
    p->nodes = (AstNode *)calloc((size_t)cap, sizeof(AstNode));
    if (!p->nodes) { fprintf(stderr, "OOM\n"); exit(1); }
    p->count = 0;
    p->cap = cap;
}

static void pool_free(NodePool *p) {
    free(p->nodes);
    p->nodes = NULL;
    p->count = 0;
    p->cap = 0;
}

static int pool_add(NodePool *p, OpKind op, int c0, int c1, int c2, int lib_id, const LibStore *ls) {
    if (p->count >= p->cap) {
        int new_cap = p->cap * 2;
        AstNode *nn = (AstNode *)realloc(p->nodes, (size_t)new_cap * sizeof(AstNode));
        if (!nn) { fprintf(stderr, "OOM realloc\n"); exit(1); }
        p->nodes = nn;
        p->cap = new_cap;
    }
    int id = p->count++;
    AstNode *n = &p->nodes[id];
    n->op = op;
    n->c[0] = c0;
    n->c[1] = c1;
    n->c[2] = c2;
    n->lib_id = lib_id;

    int sz = 1;
    int dp = 0;
    int ch[3] = {c0, c1, c2};
    for (int i = 0; i < 3; i++) {
        if (ch[i] >= 0) {
            sz += p->nodes[ch[i]].size;
            if (p->nodes[ch[i]].eal_depth > dp) dp = p->nodes[ch[i]].eal_depth;
        }
    }
    if (op == OP_MAP || op == OP_FILTER || op == OP_FOLDL || op == OP_FOLDR ||
        op == OP_SCANL || op == OP_ZIPWITH || op == OP_ITERATE) {
        dp += 1;
    }
    if (op == OP_LIB_CALL && ls && lib_id >= 0 && lib_id < ls->n_libs) {
        int ld = ls->pool.nodes[ls->libs[lib_id].body_node].eal_depth;
        if (ld + (c0 >= 0 ? p->nodes[c0].eal_depth : 0) > dp) {
            dp = ld + (c0 >= 0 ? p->nodes[c0].eal_depth : 0);
        }
    }
    n->size = (uint8_t)(sz > 255 ? 255 : sz);
    n->eal_depth = (uint8_t)(dp > 255 ? 255 : dp);
    return id;
}

/* Deep copy AST from src pool to dst pool */
static int pool_copy(const NodePool *src, int id, NodePool *dst, const LibStore *ls) {
    const AstNode *n = &src->nodes[id];
    int c0 = n->c[0] >= 0 ? pool_copy(src, n->c[0], dst, ls) : -1;
    int c1 = n->c[1] >= 0 ? pool_copy(src, n->c[1], dst, ls) : -1;
    int c2 = n->c[2] >= 0 ? pool_copy(src, n->c[2], dst, ls) : -1;
    return pool_add(dst, n->op, c0, c1, c2, n->lib_id, ls);
}

static int ast_struct_eq(const NodePool *pa, int a, const NodePool *pb, int b) {
    if (a < 0 && b < 0) return 1;
    if (a < 0 || b < 0) return 0;
    const AstNode *na = &pa->nodes[a];
    const AstNode *nb = &pb->nodes[b];
    if (na->op != nb->op || na->lib_id != nb->lib_id) return 0;
    return ast_struct_eq(pa, na->c[0], pb, nb->c[0]) &&
           ast_struct_eq(pa, na->c[1], pb, nb->c[1]) &&
           ast_struct_eq(pa, na->c[2], pb, nb->c[2]);
}

/* Single-term exact AST evaluator (reference semantics, guaranteed terminating) */
static Val eval_ast(const NodePool *p, int id, const EvalEnv *env);

static int64_t eval_int(const NodePool *p, int id, const EvalEnv *env) {
    const AstNode *n = &p->nodes[id];
    switch (n->op) {
        case OP_CONST_0: return 0;
        case OP_CONST_1: return 1;
        case OP_VAR_A:   return env->a;
        case OP_VAR_B:   return env->b;
        case OP_VAR_P:   return env->p.i;
        case OP_NOT:     return eval_int(p, n->c[0], env) == 0 ? 1 : 0;
        case OP_MOD2:    return safe_mod2(eval_int(p, n->c[0], env));
        case OP_ADD:     return safe_add(eval_int(p, n->c[0], env), eval_int(p, n->c[1], env));
        case OP_SUB:     return safe_sub(eval_int(p, n->c[0], env), eval_int(p, n->c[1], env));
        case OP_MUL:     return safe_mul(eval_int(p, n->c[0], env), eval_int(p, n->c[1], env));
        case OP_XOR:     return ((eval_int(p, n->c[0], env) != 0) != (eval_int(p, n->c[1], env) != 0)) ? 1 : 0;
        case OP_AND:     return ((eval_int(p, n->c[0], env) != 0) && (eval_int(p, n->c[1], env) != 0)) ? 1 : 0;
        case OP_EQ:      return (eval_int(p, n->c[0], env) == eval_int(p, n->c[1], env)) ? 1 : 0;
        case OP_LT:      return (eval_int(p, n->c[0], env) < eval_int(p, n->c[1], env)) ? 1 : 0;
        case OP_IF:      return eval_int(p, n->c[0], env) != 0 ? eval_int(p, n->c[1], env) : eval_int(p, n->c[2], env);
        case OP_APP1: {
            int64_t v = eval_int(p, n->c[1], env);
            EvalEnv sub = *env;
            sub.a = v;
            sub.b = 0;
            return eval_int(p, n->c[0], &sub);
        }
        case OP_LEN: {
            Val lv = eval_ast(p, n->c[0], env);
            return (int64_t)lv.l.len;
        }
        case OP_HEAD: {
            Val lv = eval_ast(p, n->c[0], env);
            return lv.l.len > 0 ? lv.l.data[0] : 0;
        }
        case OP_FOLDL: {
            int64_t acc = eval_int(p, n->c[1], env);
            Val lv = eval_ast(p, n->c[2], env);
            EvalEnv sub = *env;
            for (int i = 0; i < lv.l.len; i++) {
                sub.a = acc;
                sub.b = lv.l.data[i];
                acc = eval_int(p, n->c[0], &sub);
            }
            return acc;
        }
        case OP_FOLDR: {
            int64_t acc = eval_int(p, n->c[1], env);
            Val lv = eval_ast(p, n->c[2], env);
            EvalEnv sub = *env;
            for (int i = lv.l.len - 1; i >= 0; i--) {
                sub.a = lv.l.data[i];
                sub.b = acc;
                acc = eval_int(p, n->c[0], &sub);
            }
            return acc;
        }
        case OP_LIB_CALL: {
            const Library *L = &env->ls->libs[n->lib_id];
            EvalEnv sub = *env;
            sub.has_p = 1;
            sub.p = (L->param_type == TY_INT) ? make_int(eval_int(p, n->c[0], env)) : eval_ast(p, n->c[0], env);
            return eval_int(&env->ls->pool, L->body_node, &sub);
        }
        default:
            return 0;
    }
}

static Val eval_ast(const NodePool *p, int id, const EvalEnv *env) {
    const AstNode *n = &p->nodes[id];
    ListVal out;
    memset(&out, 0, sizeof(out));
    switch (n->op) {
        case OP_CONST_NIL:
            return make_list(&out);
        case OP_VAR_X:
            return env->x ? make_list(env->x) : make_list(&out);
        case OP_VAR_Y:
            return env->y ? make_list(env->y) : make_list(&out);
        case OP_VAR_P:
            return env->p;
        case OP_TAIL: {
            Val lv = eval_ast(p, n->c[0], env);
            if (lv.l.len > 1) {
                out.len = lv.l.len - 1;
                for (int i = 1; i < lv.l.len; i++) out.data[i - 1] = lv.l.data[i];
            }
            return make_list(&out);
        }
        case OP_REV: {
            Val lv = eval_ast(p, n->c[0], env);
            out.len = lv.l.len;
            for (int i = 0; i < lv.l.len; i++) out.data[i] = lv.l.data[lv.l.len - 1 - i];
            return make_list(&out);
        }
        case OP_CONS: {
            int64_t hd = eval_int(p, n->c[0], env);
            Val lv = eval_ast(p, n->c[1], env);
            out.len = lv.l.len < MAX_LIST_LEN ? lv.l.len + 1 : MAX_LIST_LEN;
            out.data[0] = hd;
            for (int i = 1; i < out.len; i++) out.data[i] = lv.l.data[i - 1];
            return make_list(&out);
        }
        case OP_MAP: {
            Val lv = eval_ast(p, n->c[1], env);
            out.len = lv.l.len;
            EvalEnv sub = *env;
            for (int i = 0; i < lv.l.len; i++) {
                sub.a = lv.l.data[i];
                sub.b = 0;
                out.data[i] = eval_int(p, n->c[0], &sub);
            }
            return make_list(&out);
        }
        case OP_FILTER: {
            Val lv = eval_ast(p, n->c[1], env);
            EvalEnv sub = *env;
            for (int i = 0; i < lv.l.len; i++) {
                sub.a = lv.l.data[i];
                sub.b = 0;
                if (eval_int(p, n->c[0], &sub) != 0) out.data[out.len++] = lv.l.data[i];
            }
            return make_list(&out);
        }
        case OP_SCANL: {
            int64_t acc = eval_int(p, n->c[1], env);
            Val lv = eval_ast(p, n->c[2], env);
            out.len = lv.l.len;
            EvalEnv sub = *env;
            for (int i = 0; i < lv.l.len; i++) {
                sub.a = acc;
                sub.b = lv.l.data[i];
                acc = eval_int(p, n->c[0], &sub);
                out.data[i] = acc;
            }
            return make_list(&out);
        }
        case OP_ZIPWITH: {
            Val l1 = eval_ast(p, n->c[1], env);
            Val l2 = eval_ast(p, n->c[2], env);
            int m = l1.l.len < l2.l.len ? l1.l.len : l2.l.len;
            out.len = m;
            EvalEnv sub = *env;
            for (int i = 0; i < m; i++) {
                sub.a = l1.l.data[i];
                sub.b = l2.l.data[i];
                out.data[i] = eval_int(p, n->c[0], &sub);
            }
            return make_list(&out);
        }
        case OP_ITERATE: {
            int64_t cur = eval_int(p, n->c[1], env);
            int64_t cnt = eval_int(p, n->c[2], env);
            if (cnt < 0) cnt = 0;
            if (cnt > MAX_LIST_LEN) cnt = MAX_LIST_LEN;
            out.len = (int)cnt;
            EvalEnv sub = *env;
            for (int i = 0; i < out.len; i++) {
                out.data[i] = cur;
                sub.a = cur;
                sub.b = 0;
                cur = eval_int(p, n->c[0], &sub);
            }
            return make_list(&out);
        }
        case OP_LIB_CALL: {
            const Library *L = &env->ls->libs[n->lib_id];
            EvalEnv sub = *env;
            sub.has_p = 1;
            sub.p = (L->param_type == TY_INT) ? make_int(eval_int(p, n->c[0], env)) : eval_ast(p, n->c[0], env);
            if (L->ret_type == TY_INT) return make_int(eval_int(&env->ls->pool, L->body_node, &sub));
            return eval_ast(&env->ls->pool, L->body_node, &sub);
        }
        default:
            return make_int(eval_int(p, id, env));
    }
}

/* Pretty-printer producing clean, human-readable lambda terms */
typedef struct {
    char *buf;
    size_t pos;
    size_t cap;
} StrBuf;

static void sb_puts(StrBuf *sb, const char *s) {
    while (*s && sb->pos + 1 < sb->cap) sb->buf[sb->pos++] = *s++;
    sb->buf[sb->pos] = '\0';
}

static void print_ast_rec(const NodePool *p, int id, const LibStore *ls, int in_v_scope, StrBuf *sb) {
    const AstNode *n = &p->nodes[id];
    switch (n->op) {
        case OP_CONST_0: sb_puts(sb, "0"); break;
        case OP_CONST_1: sb_puts(sb, "1"); break;
        case OP_CONST_NIL: sb_puts(sb, "[]"); break;
        case OP_VAR_X: sb_puts(sb, "x"); break;
        case OP_VAR_Y: sb_puts(sb, "y"); break;
        case OP_VAR_A: sb_puts(sb, in_v_scope ? "v" : "a"); break;
        case OP_VAR_B: sb_puts(sb, "b"); break;
        case OP_VAR_P: sb_puts(sb, "p"); break;
        case OP_NOT: sb_puts(sb, "(not "); print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_MOD2: sb_puts(sb, "(mod2 "); print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_ADD: sb_puts(sb, "(add "); print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, " "); print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_SUB: sb_puts(sb, "(sub "); print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, " "); print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_MUL: sb_puts(sb, "(mul "); print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, " "); print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_XOR: sb_puts(sb, "(xor "); print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, " "); print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_AND: sb_puts(sb, "(and "); print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, " "); print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_EQ:  sb_puts(sb, "(eq ");  print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, " "); print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_LT:  sb_puts(sb, "(lt ");  print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, " "); print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_IF:
            sb_puts(sb, "(if ");
            print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, " ");
            print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, " ");
            print_ast_rec(p, n->c[2], ls, in_v_scope, sb); sb_puts(sb, ")");
            break;
        case OP_APP1:
            sb_puts(sb, "((λv. ");
            print_ast_rec(p, n->c[0], ls, 1, sb);
            sb_puts(sb, ") ");
            print_ast_rec(p, n->c[1], ls, in_v_scope, sb);
            sb_puts(sb, ")");
            break;
        case OP_LEN: sb_puts(sb, "(len "); print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_HEAD: sb_puts(sb, "(head "); print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_TAIL: sb_puts(sb, "(tail "); print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_REV: sb_puts(sb, "(rev "); print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, ")"); break;
        case OP_CONS:
            sb_puts(sb, "(cons ");
            print_ast_rec(p, n->c[0], ls, in_v_scope, sb); sb_puts(sb, " ");
            print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, ")");
            break;
        case OP_MAP:
            sb_puts(sb, "(map (λa. ");
            print_ast_rec(p, n->c[0], ls, 0, sb); sb_puts(sb, ") ");
            print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, ")");
            break;
        case OP_FILTER:
            sb_puts(sb, "(filter (λa. ");
            print_ast_rec(p, n->c[0], ls, 0, sb); sb_puts(sb, ") ");
            print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, ")");
            break;
        case OP_FOLDL:
            sb_puts(sb, "(foldl (λa b. ");
            print_ast_rec(p, n->c[0], ls, 0, sb); sb_puts(sb, ") ");
            print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, " ");
            print_ast_rec(p, n->c[2], ls, in_v_scope, sb); sb_puts(sb, ")");
            break;
        case OP_FOLDR:
            sb_puts(sb, "(foldr (λa b. ");
            print_ast_rec(p, n->c[0], ls, 0, sb); sb_puts(sb, ") ");
            print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, " ");
            print_ast_rec(p, n->c[2], ls, in_v_scope, sb); sb_puts(sb, ")");
            break;
        case OP_SCANL:
            sb_puts(sb, "(scanl (λa b. ");
            print_ast_rec(p, n->c[0], ls, 0, sb); sb_puts(sb, ") ");
            print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, " ");
            print_ast_rec(p, n->c[2], ls, in_v_scope, sb); sb_puts(sb, ")");
            break;
        case OP_ZIPWITH:
            sb_puts(sb, "(zipWith (λa b. ");
            print_ast_rec(p, n->c[0], ls, 0, sb); sb_puts(sb, ") ");
            print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, " ");
            print_ast_rec(p, n->c[2], ls, in_v_scope, sb); sb_puts(sb, ")");
            break;
        case OP_ITERATE:
            sb_puts(sb, "(iterate (λa. ");
            print_ast_rec(p, n->c[0], ls, 0, sb); sb_puts(sb, ") ");
            print_ast_rec(p, n->c[1], ls, in_v_scope, sb); sb_puts(sb, " ");
            print_ast_rec(p, n->c[2], ls, in_v_scope, sb); sb_puts(sb, ")");
            break;
        case OP_LIB_CALL:
            sb_puts(sb, "(");
            sb_puts(sb, ls->libs[n->lib_id].name);
            sb_puts(sb, " ");
            print_ast_rec(p, n->c[0], ls, in_v_scope, sb);
            sb_puts(sb, ")");
            break;
        default:
            sb_puts(sb, "?");
            break;
    }
}

static void format_program(const NodePool *p, int id, int arity, const LibStore *ls, char *out, size_t cap) {
    StrBuf sb = {out, 0, cap};
    out[0] = '\0';
    sb_puts(&sb, arity == 2 ? "λx y. " : "λx. ");
    print_ast_rec(p, id, ls, 0, &sb);
}

/* FNV-1a 64-bit hashing for ObsPrune */
static inline uint64_t fnv1a_init(void) { return 14695981039346656037ULL; }
static inline uint64_t fnv1a_u64(uint64_t h, uint64_t v) {
    for (int i = 0; i < 8; i++) {
        h ^= (v >> (i * 8)) & 0xFFULL;
        h *= 1099511628211ULL;
    }
    return h;
}

static uint64_t hash_i64_vec(const int64_t *v, int n) {
    uint64_t h = fnv1a_init();
    for (int i = 0; i < n; i++) h = fnv1a_u64(h, (uint64_t)v[i]);
    return h ? h : 1;
}

static uint64_t hash_list_vec(const ListVal *v, int n) {
    uint64_t h = fnv1a_init();
    for (int i = 0; i < n; i++) {
        h = fnv1a_u64(h, (uint64_t)v[i].len);
        for (int j = 0; j < v[i].len; j++) h = fnv1a_u64(h, (uint64_t)v[i].data[j]);
    }
    return h ? h : 1;
}

/* ObsPrune table for int vectors (Fn1, Fn2, IntExpr) */
typedef struct {
    int node_id;
    uint8_t size;
    uint8_t is_bool;
    int64_t *sig;
} IntEntry;

typedef struct {
    IntEntry *items;
    int count;
    int cap;
    int vec_len;
    int *buckets;
    int bucket_cap;
    int64_t *sig_arena;
    int sig_cap;
    uint64_t total_seen;
    uint64_t pruned;
} IntObsTable;

static void iobs_init(IntObsTable *t, int vec_len, int max_items, int bucket_pow2) {
    t->items = (IntEntry *)calloc((size_t)max_items, sizeof(IntEntry));
    t->count = 0;
    t->cap = max_items;
    t->vec_len = vec_len;
    t->bucket_cap = 1 << bucket_pow2;
    t->buckets = (int *)malloc((size_t)t->bucket_cap * sizeof(int));
    memset(t->buckets, -1, (size_t)t->bucket_cap * sizeof(int));
    t->sig_arena = (int64_t *)malloc((size_t)max_items * (size_t)vec_len * sizeof(int64_t));
    t->sig_cap = max_items;
    t->total_seen = 0;
    t->pruned = 0;
}

static void iobs_free(IntObsTable *t) {
    free(t->items);
    free(t->buckets);
    free(t->sig_arena);
}

/* Insert if semantically new, or replace if strictly smaller AST size; returns idx or -1 */
static int iobs_insert(IntObsTable *t, int node_id, uint8_t size, const int64_t *sig) {
    t->total_seen++;
    uint64_t h = hash_i64_vec(sig, t->vec_len);
    int mask = t->bucket_cap - 1;
    int slot = (int)(h & (uint64_t)mask);
    while (t->buckets[slot] >= 0) {
        int idx = t->buckets[slot];
        if (memcmp(t->items[idx].sig, sig, (size_t)t->vec_len * sizeof(int64_t)) == 0) {
            t->pruned++;
            if (size < t->items[idx].size) {
                t->items[idx].size = size;
                if (node_id >= 0) {
                    t->items[idx].node_id = node_id;
                    return -1;
                }
                return idx;
            }
            return -1;
        }
        slot = (slot + 1) & mask;
    }
    if (t->count >= t->cap || t->count * 2 >= t->bucket_cap) {
        t->pruned++;
        return -1;
    }
    int idx = t->count++;
    int64_t *dst = t->sig_arena + (size_t)idx * (size_t)t->vec_len;
    memcpy(dst, sig, (size_t)t->vec_len * sizeof(int64_t));
    uint8_t is_b = 1;
    for (int i = 0; i < t->vec_len; i++) {
        if (sig[i] != 0 && sig[i] != 1) { is_b = 0; break; }
    }
    t->items[idx].node_id = node_id;
    t->items[idx].size = size;
    t->items[idx].is_bool = is_b;
    t->items[idx].sig = dst;
    t->buckets[slot] = idx;
    return idx;
}

/* ObsPrune table for ListExpr vectors */
typedef struct {
    int node_id;
    uint8_t size;
    ListVal *sig;
} ListEntry;

typedef struct {
    ListEntry *items;
    int count;
    int cap;
    int vec_len;
    int *buckets;
    int bucket_cap;
    ListVal *sig_arena;
    uint64_t total_seen;
    uint64_t pruned;
} ListObsTable;

static void lobs_init(ListObsTable *t, int vec_len, int max_items, int bucket_pow2) {
    t->items = (ListEntry *)calloc((size_t)max_items, sizeof(ListEntry));
    t->count = 0;
    t->cap = max_items;
    t->vec_len = vec_len;
    t->bucket_cap = 1 << bucket_pow2;
    t->buckets = (int *)malloc((size_t)t->bucket_cap * sizeof(int));
    memset(t->buckets, -1, (size_t)t->bucket_cap * sizeof(int));
    t->sig_arena = (ListVal *)calloc((size_t)max_items * (size_t)vec_len, sizeof(ListVal));
    t->total_seen = 0;
    t->pruned = 0;
}

static void lobs_free(ListObsTable *t) {
    free(t->items);
    free(t->buckets);
    free(t->sig_arena);
}

static int list_vec_eq(const ListVal *a, const ListVal *b, int n) {
    for (int i = 0; i < n; i++) {
        if (a[i].len != b[i].len) return 0;
        for (int j = 0; j < a[i].len; j++) {
            if (a[i].data[j] != b[i].data[j]) return 0;
        }
    }
    return 1;
}

static int lobs_insert(ListObsTable *t, int node_id, uint8_t size, const ListVal *sig) {
    t->total_seen++;
    uint64_t h = hash_list_vec(sig, t->vec_len);
    int mask = t->bucket_cap - 1;
    int slot = (int)(h & (uint64_t)mask);
    while (t->buckets[slot] >= 0) {
        int idx = t->buckets[slot];
        if (list_vec_eq(t->items[idx].sig, sig, t->vec_len)) {
            t->pruned++;
            if (size < t->items[idx].size) {
                t->items[idx].size = size;
                if (node_id >= 0) {
                    t->items[idx].node_id = node_id;
                    return -1;
                }
                return idx;
            }
            return -1;
        }
        slot = (slot + 1) & mask;
    }
    if (t->count >= t->cap || t->count * 2 >= t->bucket_cap) {
        t->pruned++;
        return -1;
    }
    int idx = t->count++;
    ListVal *dst = t->sig_arena + (size_t)idx * (size_t)t->vec_len;
    memcpy(dst, sig, (size_t)t->vec_len * sizeof(ListVal));
    t->items[idx].node_id = node_id;
    t->items[idx].size = size;
    t->items[idx].sig = dst;
    t->buckets[slot] = idx;
    return idx;
}

/* Global telemetry for Superposition & ObsPrune */
typedef struct {
    uint64_t total_candidates;
    uint64_t total_pruned;
    uint64_t sup_batches_run;
    uint64_t sup_terms_evaluated;
    uint64_t sup_verified_terms;
    uint64_t sup_mismatches;
} Telemetry;

/* Superposition Batch Evaluation over shared input vectors (Fn1/Fn2/IntExpr binary ops) */
typedef struct {
    OpKind op;
    int left_idx;
    int right_idx;
    int node_id;
    uint8_t size;
} SupBinJob;

static void eval_sup_bin_batch(
    const IntObsTable *src,
    const SupBinJob *jobs,
    int n_jobs,
    int64_t out_mat[SUP_BATCH_SIZE][MAX_EXAMPLES],
    Telemetry *tel
) {
    int n = src->vec_len;
    tel->sup_batches_run++;
    tel->sup_terms_evaluated += (uint64_t)n_jobs;
    for (int b = 0; b < n_jobs; b++) {
        const int64_t *L = src->items[jobs[b].left_idx].sig;
        const int64_t *R = src->items[jobs[b].right_idx].sig;
        int64_t *O = out_mat[b];
        switch (jobs[b].op) {
            case OP_ADD: for (int i = 0; i < n; i++) O[i] = safe_add(L[i], R[i]); break;
            case OP_SUB: for (int i = 0; i < n; i++) O[i] = safe_sub(L[i], R[i]); break;
            case OP_MUL: for (int i = 0; i < n; i++) O[i] = safe_mul(L[i], R[i]); break;
            case OP_XOR: for (int i = 0; i < n; i++) O[i] = ((L[i] != 0) != (R[i] != 0)) ? 1 : 0; break;
            case OP_AND: for (int i = 0; i < n; i++) O[i] = ((L[i] != 0) && (R[i] != 0)) ? 1 : 0; break;
            case OP_EQ:  for (int i = 0; i < n; i++) O[i] = (L[i] == R[i]) ? 1 : 0; break;
            case OP_LT:  for (int i = 0; i < n; i++) O[i] = (L[i] < R[i]) ? 1 : 0; break;
            default:     for (int i = 0; i < n; i++) O[i] = 0; break;
        }
    }
}

/* Superposition Batch Evaluation for foldl over a shared ListVal vector with B superposed Fn2 step functions */
static void eval_sup_foldl_batch(
    const NodePool *pool,
    const LibStore *ls,
    const ListVal *xs,
    int n_ex,
    const int *fn2_nodes,
    int init_val,
    int n_batch,
    int64_t out_mat[SUP_BATCH_SIZE][MAX_EXAMPLES],
    Telemetry *tel
) {
    tel->sup_batches_run++;
    tel->sup_terms_evaluated += (uint64_t)n_batch;
    EvalEnv env;
    memset(&env, 0, sizeof(env));
    env.ls = ls;
    /* Outer loop over shared examples/elements; inner loop fans out over superposed branches */
    for (int ex = 0; ex < n_ex; ex++) {
        int64_t acc[SUP_BATCH_SIZE];
        for (int b = 0; b < n_batch; b++) acc[b] = init_val;
        const ListVal *lv = &xs[ex];
        for (int i = 0; i < lv->len; i++) {
            int64_t elem = lv->data[i];
            env.b = elem;
            for (int b = 0; b < n_batch; b++) {
                env.a = acc[b];
                acc[b] = eval_int(pool, fn2_nodes[b], &env);
            }
        }
        for (int b = 0; b < n_batch; b++) out_mat[b][ex] = acc[b];
    }
}

/* Build Fn1 (Int->Int) and Fn2 ((Int,Int)->Int) pools using Type-Directed EAL + Superposition + ObsPrune */
static void build_fn1_pool(NodePool *pool, const LibStore *ls, int max_fn1_size, IntObsTable *fn1, Telemetry *tel) {
    iobs_init(fn1, PROBE1_N, 16384, 16);
    int64_t sig[PROBE1_N];
    static int64_t sup_out[SUP_BATCH_SIZE][MAX_EXAMPLES];

    /* Size 1 atoms: 0, 1, a */
    int n0 = pool_add(pool, OP_CONST_0, -1, -1, -1, -1, ls);
    for (int i = 0; i < PROBE1_N; i++) sig[i] = 0;
    iobs_insert(fn1, n0, 1, sig);

    int n1 = pool_add(pool, OP_CONST_1, -1, -1, -1, -1, ls);
    for (int i = 0; i < PROBE1_N; i++) sig[i] = 1;
    iobs_insert(fn1, n1, 1, sig);

    int na = pool_add(pool, OP_VAR_A, -1, -1, -1, -1, ls);
    for (int i = 0; i < PROBE1_N; i++) sig[i] = PROBE1[i];
    iobs_insert(fn1, na, 1, sig);

    /* Learned Int->Int libraries (applied to size 1 atoms first) */
    for (int l = 0; l < ls->n_libs; l++) {
        if (ls->libs[l].param_type == TY_INT && ls->libs[l].ret_type == TY_INT) {
            int base_cnt = fn1->count;
            for (int i = 0; i < base_cnt; i++) {
                if (fn1->items[i].size + 1 > max_fn1_size) continue;
                int nid = pool_add(pool, OP_LIB_CALL, fn1->items[i].node_id, -1, -1, l, ls);
                EvalEnv env; memset(&env, 0, sizeof(env)); env.ls = ls;
                for (int k = 0; k < PROBE1_N; k++) { env.a = PROBE1[k]; sig[k] = eval_int(pool, nid, &env); }
                iobs_insert(fn1, nid, pool->nodes[nid].size, sig);
            }
        }
    }

    static const OpKind bin_ops[7] = {OP_ADD, OP_SUB, OP_AND, OP_XOR, OP_MUL, OP_EQ, OP_LT};
    /* Bottom-up enumeration by target AST size up to 7 */
    int arith_max = max_fn1_size < 7 ? max_fn1_size : 7;
    for (int target_sz = 2; target_sz <= arith_max; target_sz++) {
        int cur_cnt = fn1->count;
        /* Unary: not, mod2, Int->Int libs */
        for (int i = 0; i < cur_cnt; i++) {
            if (fn1->items[i].size + 1 != target_sz) continue;
            const int64_t *S = fn1->items[i].sig;
            int id_not = pool_add(pool, OP_NOT, fn1->items[i].node_id, -1, -1, -1, ls);
            for (int k = 0; k < PROBE1_N; k++) sig[k] = (S[k] == 0) ? 1 : 0;
            iobs_insert(fn1, id_not, (uint8_t)target_sz, sig);

            int id_m2 = pool_add(pool, OP_MOD2, fn1->items[i].node_id, -1, -1, -1, ls);
            for (int k = 0; k < PROBE1_N; k++) sig[k] = safe_mod2(S[k]);
            iobs_insert(fn1, id_m2, (uint8_t)target_sz, sig);
        }
        /* Binary via Superposition Batch Evaluation */
        SupBinJob jobs[SUP_BATCH_SIZE];
        int nj = 0;
        for (int opi = 0; opi < 7; opi++) {
            OpKind op = bin_ops[opi];
            int comm = (op == OP_ADD || op == OP_MUL || op == OP_XOR || op == OP_AND || op == OP_EQ);
            for (int i = 0; i < cur_cnt; i++) {
                if (fn1->items[i].size >= target_sz - 1) continue;
                /* For size 6-7, combine small atoms (size<=1) with deeper terms to prevent cap blowup */
                if (target_sz >= 6 && fn1->items[i].size > 1) continue;
                int j_start = comm ? i : 0;
                for (int j = j_start; j < cur_cnt; j++) {
                    if (fn1->items[i].size + fn1->items[j].size + 1 != target_sz) continue;
                    jobs[nj].op = op;
                    jobs[nj].left_idx = i;
                    jobs[nj].right_idx = j;
                    jobs[nj].size = (uint8_t)target_sz;
                    nj++;
                    if (nj == SUP_BATCH_SIZE) {
                        eval_sup_bin_batch(fn1, jobs, nj, sup_out, tel);
                        for (int b = 0; b < nj; b++) {
                            int nid = pool_add(pool, jobs[b].op, fn1->items[jobs[b].left_idx].node_id,
                                               fn1->items[jobs[b].right_idx].node_id, -1, -1, ls);
                            iobs_insert(fn1, nid, jobs[b].size, sup_out[b]);
                        }
                        nj = 0;
                    }
                }
            }
        }
        if (nj > 0) {
            eval_sup_bin_batch(fn1, jobs, nj, sup_out, tel);
            for (int b = 0; b < nj; b++) {
                int nid = pool_add(pool, jobs[b].op, fn1->items[jobs[b].left_idx].node_id,
                                   fn1->items[jobs[b].right_idx].node_id, -1, -1, ls);
                iobs_insert(fn1, nid, jobs[b].size, sup_out[b]);
            }
        }
    }

    /* Conditional Fn1: if c t e (covers mod-3 step, mod-4 wraparound, clamping, etc.) */
    if (max_fn1_size >= 6) {
        int base_cnt = fn1->count;
        int conds[256], n_cond = 0;
        int thens[256], n_then = 0;
        int elses[24],  n_else = 0;
        for (int i = 0; i < base_cnt; i++) {
            OpKind top = pool->nodes[fn1->items[i].node_id].op;
            if (fn1->items[i].is_bool && fn1->items[i].size <= 5 && n_cond < 256) {
                if (top == OP_LT || top == OP_EQ || fn1->items[i].size <= 2) conds[n_cond++] = i;
            }
            if (fn1->items[i].size <= 3 && n_else < 24) {
                if (fn1->items[i].size == 1 || top == OP_ADD || top == OP_SUB) elses[n_else++] = i;
            }
            if (n_then < 256) {
                if (fn1->items[i].size <= 3) {
                    thens[n_then++] = i;
                } else if (fn1->items[i].size <= 7 && (top == OP_SUB || top == OP_ADD)) {
                    int c0 = pool->nodes[fn1->items[i].node_id].c[0];
                    int c1 = pool->nodes[fn1->items[i].node_id].c[1];
                    if (pool->nodes[c0].op == OP_VAR_A || pool->nodes[c1].op == OP_VAR_A)
                        thens[n_then++] = i;
                }
            }
        }
        for (int ci = 0; ci < n_cond; ci++) {
            int c = conds[ci];
            const int64_t *C = fn1->items[c].sig;
            for (int ti = 0; ti < n_then; ti++) {
                int t = thens[ti];
                if (fn1->items[c].size + fn1->items[t].size + 2 > max_fn1_size) continue;
                const int64_t *T = fn1->items[t].sig;
                for (int ei = 0; ei < n_else; ei++) {
                    int e = elses[ei];
                    if (t == e) continue;
                    int sz = 1 + fn1->items[c].size + fn1->items[t].size + fn1->items[e].size;
                    if (sz > max_fn1_size) continue;
                    const int64_t *E = fn1->items[e].sig;
                    for (int k = 0; k < PROBE1_N; k++) sig[k] = C[k] ? T[k] : E[k];
                    int idx = iobs_insert(fn1, -1, (uint8_t)sz, sig);
                    if (idx >= 0) {
                        int nid = pool_add(pool, OP_IF, fn1->items[c].node_id, fn1->items[t].node_id, fn1->items[e].node_id, -1, ls);
                        fn1->items[idx].node_id = nid;
                    }
                }
            }
        }
    }
    tel->total_candidates += fn1->total_seen;
    tel->total_pruned += fn1->pruned;
}

static void build_fn2_pool(NodePool *pool, const LibStore *ls, const IntObsTable *fn1, int max_fn2_size, IntObsTable *fn2, Telemetry *tel) {
    iobs_init(fn2, PROBE2_N, 16384, 16);
    int64_t sig[PROBE2_N];
    static int64_t sup_out[SUP_BATCH_SIZE][MAX_EXAMPLES];

    /* Size 1 atoms: 0, 1, a, b */
    int n0 = pool_add(pool, OP_CONST_0, -1, -1, -1, -1, ls);
    for (int i = 0; i < PROBE2_N; i++) sig[i] = 0;
    iobs_insert(fn2, n0, 1, sig);

    int n1 = pool_add(pool, OP_CONST_1, -1, -1, -1, -1, ls);
    for (int i = 0; i < PROBE2_N; i++) sig[i] = 1;
    iobs_insert(fn2, n1, 1, sig);

    int na = pool_add(pool, OP_VAR_A, -1, -1, -1, -1, ls);
    for (int i = 0; i < PROBE2_N; i++) sig[i] = PROBE2_A[i];
    iobs_insert(fn2, na, 1, sig);

    int nb = pool_add(pool, OP_VAR_B, -1, -1, -1, -1, ls);
    for (int i = 0; i < PROBE2_N; i++) sig[i] = PROBE2_B[i];
    iobs_insert(fn2, nb, 1, sig);

    static const OpKind bin_ops[7] = {OP_ADD, OP_SUB, OP_AND, OP_XOR, OP_MUL, OP_EQ, OP_LT};
    int arith_max = max_fn2_size < 5 ? max_fn2_size : 5;
    for (int target_sz = 2; target_sz <= arith_max; target_sz++) {
        int cur_cnt = fn2->count;
        for (int i = 0; i < cur_cnt; i++) {
            if (fn2->items[i].size + 1 != target_sz) continue;
            const int64_t *S = fn2->items[i].sig;
            int id_not = pool_add(pool, OP_NOT, fn2->items[i].node_id, -1, -1, -1, ls);
            for (int k = 0; k < PROBE2_N; k++) sig[k] = (S[k] == 0) ? 1 : 0;
            iobs_insert(fn2, id_not, (uint8_t)target_sz, sig);

            int id_m2 = pool_add(pool, OP_MOD2, fn2->items[i].node_id, -1, -1, -1, ls);
            for (int k = 0; k < PROBE2_N; k++) sig[k] = safe_mod2(S[k]);
            iobs_insert(fn2, id_m2, (uint8_t)target_sz, sig);
        }
        SupBinJob jobs[SUP_BATCH_SIZE];
        int nj = 0;
        for (int opi = 0; opi < 7; opi++) {
            OpKind op = bin_ops[opi];
            int comm = (op == OP_ADD || op == OP_MUL || op == OP_XOR || op == OP_AND || op == OP_EQ);
            for (int i = 0; i < cur_cnt; i++) {
                if (fn2->items[i].size >= target_sz - 1) continue;
                int j_start = comm ? i : 0;
                for (int j = j_start; j < cur_cnt; j++) {
                    if (fn2->items[i].size + fn2->items[j].size + 1 != target_sz) continue;
                    jobs[nj].op = op;
                    jobs[nj].left_idx = i;
                    jobs[nj].right_idx = j;
                    jobs[nj].size = (uint8_t)target_sz;
                    nj++;
                    if (nj == SUP_BATCH_SIZE) {
                        eval_sup_bin_batch(fn2, jobs, nj, sup_out, tel);
                        for (int b = 0; b < nj; b++) {
                            int nid = pool_add(pool, jobs[b].op, fn2->items[jobs[b].left_idx].node_id,
                                               fn2->items[jobs[b].right_idx].node_id, -1, -1, ls);
                            iobs_insert(fn2, nid, jobs[b].size, sup_out[b]);
                        }
                        nj = 0;
                    }
                }
            }
        }
        if (nj > 0) {
            eval_sup_bin_batch(fn2, jobs, nj, sup_out, tel);
            for (int b = 0; b < nj; b++) {
                int nid = pool_add(pool, jobs[b].op, fn2->items[jobs[b].left_idx].node_id,
                                   fn2->items[jobs[b].right_idx].node_id, -1, -1, ls);
                iobs_insert(fn2, nid, jobs[b].size, sup_out[b]);
            }
        }
    }

    int arith_cnt = fn2->count;
    /* Lambda composition FIRST (before Level-1 if fills fn2): (λv. f1(v)) (g2(a, b)) */
    if (max_fn2_size >= 10) {
        EvalEnv env; memset(&env, 0, sizeof(env)); env.ls = ls;
        for (int fi = 0; fi < fn1->count; fi++) {
            OpKind fop = pool->nodes[fn1->items[fi].node_id].op;
            if (fop != OP_IF && fop != OP_MOD2 && fop != OP_NOT) continue;
            for (int gi = 0; gi < arith_cnt; gi++) {
                if (fn2->items[gi].size < 3 || fn2->items[gi].size > 5) continue;
                OpKind gop = pool->nodes[fn2->items[gi].node_id].op;
                if (fn2->items[gi].size == 5 && gop != OP_ADD && gop != OP_SUB) continue;
                int sz = 1 + fn1->items[fi].size + fn2->items[gi].size;
                if (sz > max_fn2_size) continue;
                const int64_t *G = fn2->items[gi].sig;
                for (int k = 0; k < PROBE2_N; k++) {
                    env.a = G[k];
                    sig[k] = eval_int(pool, fn1->items[fi].node_id, &env);
                }
                int idx = iobs_insert(fn2, -1, (uint8_t)sz, sig);
                if (idx >= 0) {
                    int nid = pool_add(pool, OP_APP1, fn1->items[fi].node_id, fn2->items[gi].node_id, -1, -1, ls);
                    fn2->items[idx].node_id = nid;
                }
            }
        }
    }

    /* Level-1 conditional Fn2: if c t e (discovers max(a,b), min(a,b), Dyck step) */
    int if1_start = fn2->count;
    if (max_fn2_size >= 6) {
        int conds[32], n_cond = 0;
        int brs[24], n_br = 0;
        for (int i = 0; i < arith_cnt; i++) {
            OpKind top = pool->nodes[fn2->items[i].node_id].op;
            if (fn2->items[i].size <= 3 && (fn2->items[i].is_bool || fn2->items[i].size == 1) && n_cond < 32)
                conds[n_cond++] = i;
            if (fn2->items[i].size <= 3 && (fn2->items[i].size == 1 || top == OP_ADD || top == OP_SUB) && n_br < 24)
                brs[n_br++] = i;
        }
        for (int ci = 0; ci < n_cond; ci++) {
            int c = conds[ci];
            const int64_t *C = fn2->items[c].sig;
            for (int ti = 0; ti < n_br; ti++) {
                int t = brs[ti];
                const int64_t *T = fn2->items[t].sig;
                for (int ei = 0; ei < n_br; ei++) {
                    int e = brs[ei];
                    if (t == e) continue;
                    int sz = 1 + fn2->items[c].size + fn2->items[t].size + fn2->items[e].size;
                    if (sz > max_fn2_size) continue;
                    const int64_t *E = fn2->items[e].sig;
                    for (int k = 0; k < PROBE2_N; k++) sig[k] = C[k] ? T[k] : E[k];
                    int idx = iobs_insert(fn2, -1, (uint8_t)sz, sig);
                    if (idx >= 0) {
                        int nid = pool_add(pool, OP_IF, fn2->items[c].node_id, fn2->items[t].node_id, fn2->items[e].node_id, -1, ls);
                        fn2->items[idx].node_id = nid;
                    }
                }
            }
        }
    }
    int if1_end = fn2->count;

    /* Level-2 guarded conditional Fn2 */
    if (max_fn2_size >= 11) {
        int guards[2] = {2, 3}; /* a, b */
        int fallbacks[4] = {0, 1, 2, 3};
        for (int gi = 0; gi < 2; gi++) {
            int c = guards[gi];
            const int64_t *C = fn2->items[c].sig;
            for (int ti = if1_start; ti < if1_end; ti++) {
                if (fn2->items[ti].size > 8) continue;
                const int64_t *T = fn2->items[ti].sig;
                for (int ei = 0; ei < 4; ei++) {
                    int e = fallbacks[ei];
                    int sz = 1 + fn2->items[c].size + fn2->items[ti].size + fn2->items[e].size;
                    if (sz > max_fn2_size) continue;
                    const int64_t *E = fn2->items[e].sig;
                    for (int k = 0; k < PROBE2_N; k++) sig[k] = C[k] ? T[k] : E[k];
                    int idx = iobs_insert(fn2, -1, (uint8_t)sz, sig);
                    if (idx >= 0) {
                        int nid = pool_add(pool, OP_IF, fn2->items[c].node_id, fn2->items[ti].node_id, fn2->items[e].node_id, -1, ls);
                        fn2->items[idx].node_id = nid;
                    }
                }
            }
        }
    }
    tel->total_candidates += fn2->total_seen;
    tel->total_pruned += fn2->pruned;
}

/* Exact MDL helper */
static double dsl_bits_per_node(int n_libs) {
    return log2((double)(BASE_DSL_SYMBOLS + n_libs));
}

static double discrete_ce_bits(int hits, int n, int vocab_size, double p_hit_train) {
    if (n <= 0) return 0.0;
    double v = (double)(vocab_size > 1 ? vocab_size : 2);
    /* Anti-cheat info bound: a hard predictor cannot beat uniform log2(V) by being anti-correlated or OOV */
    double min_p = 1.0 / v;
    if (p_hit_train < min_p) p_hit_train = min_p;
    double p_miss = (1.0 - p_hit_train) / (v - 1.0);
    if (p_hit_train > 1.0 - 1e-9) p_hit_train = 1.0 - 1e-9;
    if (p_miss < 1e-9) p_miss = 1e-9;
    double h = -((double)hits * log2(p_hit_train) + (double)(n - hits) * log2(p_miss));
    return h / (double)n;
}

typedef struct {
    int solved;
    int node_id;        /* in solution pool */
    int ast_size;
    int eal_depth;
    int wake_round;     /* 1 = Wake1, 2 = Wake2A (same budget), 3 = Wake2B (full budget) */
    double solve_ms;
    double prog_bits;
    double train_acc;
    double id_acc;
    double ood_acc;
    double id_ce_bpt;
    double ood_ce_bpt;
    double total_mdl_ood;
    double mdl_bpt_ood;
    char term_str[512];
} TaskResult;

/* Verify Superposition batch evaluation matches independent single-term eval_ast bit-for-bit */
static void verify_superposition_exact(
    const NodePool *pool,
    const LibStore *ls,
    const Task *t,
    const IntObsTable *iexpr,
    Telemetry *tel
) {
    int step = iexpr->count > 32 ? iexpr->count / 32 : 1;
    EvalEnv env; memset(&env, 0, sizeof(env)); env.ls = ls;
    for (int i = 0; i < iexpr->count && tel->sup_verified_terms < 1000; i += step) {
        int nid = iexpr->items[i].node_id;
        if (nid < 0) continue;
        tel->sup_verified_terms++;
        for (int ex = 0; ex < t->n_train; ex++) {
            env.x = &t->train[ex].x;
            env.y = &t->train[ex].y;
            int64_t ref = eval_int(pool, nid, &env);
            if (ref != iexpr->items[i].sig[ex]) tel->sup_mismatches++;
        }
    }
}

/* Synthesize best AST for task T within max_nodes using Type-Directed EAL + ObsPrune + Superposition */
static int synthesize_task(
    const Task *t,
    const LibStore *ls,
    int max_nodes,
    NodePool *sol_pool,
    TaskResult *res,
    Telemetry *tel
) {
    double t0 = now_ms();
    NodePool pool;
    pool_init(&pool, 65536);

    int max_fn1 = max_nodes >= 14 ? 14 : (max_nodes > 8 ? 8 : max_nodes);
    int max_fn2 = max_nodes >= 20 ? 20 : (max_nodes - 3 > 1 ? max_nodes - 3 : 3);
    IntObsTable fn1, fn2;
    build_fn1_pool(&pool, ls, max_fn1, &fn1, tel);
    build_fn2_pool(&pool, ls, &fn1, max_fn2, &fn2, tel);

    int n_ex = t->n_train;
    ListObsTable lexpr;
    int lcap = (n_ex > 64) ? 512 : 4096;
    int lbpow = (n_ex > 64) ? 11 : 14;
    lobs_init(&lexpr, n_ex, lcap, lbpow);

    ListVal *lsig = (ListVal *)calloc(MAX_EXAMPLES, sizeof(ListVal));
    int64_t isig[MAX_EXAMPLES];
    static int64_t sup_out[SUP_BATCH_SIZE][MAX_EXAMPLES];
    EvalEnv env; memset(&env, 0, sizeof(env)); env.ls = ls;

    /* Helper macro to evaluate a list AST on train examples */
    #define EVAL_LIST_NODE(nid_arg) do { \
        for (int _e = 0; _e < n_ex; _e++) { \
            env.x = &t->train[_e].x; env.y = &t->train[_e].y; \
            lsig[_e] = eval_ast(&pool, (nid_arg), &env).l; \
        } \
    } while (0)

    /* Round 0 ListExpr: [], x, y, tail x, rev x, tail y, rev y */
    int n_nil = pool_add(&pool, OP_CONST_NIL, -1, -1, -1, -1, ls);
    EVAL_LIST_NODE(n_nil); lobs_insert(&lexpr, n_nil, 1, lsig);

    int n_x = pool_add(&pool, OP_VAR_X, -1, -1, -1, -1, ls);
    EVAL_LIST_NODE(n_x); lobs_insert(&lexpr, n_x, 1, lsig);

    int n_y = -1;
    if (t->arity == 2) {
        n_y = pool_add(&pool, OP_VAR_Y, -1, -1, -1, -1, ls);
        EVAL_LIST_NODE(n_y); lobs_insert(&lexpr, n_y, 1, lsig);
    }

    int base_lists[4];
    int n_base_lists = 0;
    base_lists[n_base_lists++] = 1; /* x */
    if (t->arity == 2) base_lists[n_base_lists++] = 2; /* y */

    for (int bi = 0; bi < n_base_lists; bi++) {
        int lnode = lexpr.items[base_lists[bi]].node_id;
        int nt = pool_add(&pool, OP_TAIL, lnode, -1, -1, -1, ls);
        EVAL_LIST_NODE(nt); lobs_insert(&lexpr, nt, 2, lsig);
        int nr = pool_add(&pool, OP_REV, lnode, -1, -1, -1, ls);
        EVAL_LIST_NODE(nr); lobs_insert(&lexpr, nr, 2, lsig);
    }
    int r0_cnt = lexpr.count;

    int best_node = -1;
    int best_size = 999;
    double best_mdl = 1e30;
    double best_train_acc = -1.0;
    double bpn = dsl_bits_per_node(ls->n_libs);

    /* Check List target matches */
    #define CHECK_LIST_CAND(nid_c, sz_c, sig_c) do { \
        if (t->out_type == TY_LIST && (sz_c) <= max_nodes) { \
            int _hits = 0; \
            for (int _e = 0; _e < n_ex; _e++) { \
                Val _v = make_list(&(sig_c)[_e]); \
                if (val_equal(&_v, &t->train[_e].out)) _hits++; \
            } \
            if (_hits == n_ex && (sz_c) < best_size) { \
                best_size = (sz_c); best_node = (nid_c); best_train_acc = 1.0; \
                best_mdl = (double)(sz_c) * bpn; \
            } \
        } \
    } while (0)

    for (int i = 0; i < lexpr.count; i++) {
        CHECK_LIST_CAND(lexpr.items[i].node_id, lexpr.items[i].size, lexpr.items[i].sig);
    }

    int n_c0 = pool_add(&pool, OP_CONST_0, -1, -1, -1, -1, ls);
    int n_c1 = pool_add(&pool, OP_CONST_1, -1, -1, -1, -1, ls);
    int inits[2] = {n_c0, n_c1};

    /* Round 1 ListExpr: map, filter, scanl, zipWith, iterate, cons, List->List libs */
    /* 1a. Learned List->List libraries */
    for (int l = 0; l < ls->n_libs; l++) {
        if (ls->libs[l].param_type == TY_LIST && ls->libs[l].ret_type == TY_LIST) {
            for (int i = 1; i < r0_cnt; i++) {
                int sz = 1 + lexpr.items[i].size;
                if (sz > max_nodes) continue;
                int nid = pool_add(&pool, OP_LIB_CALL, lexpr.items[i].node_id, -1, -1, l, ls);
                EVAL_LIST_NODE(nid);
                lobs_insert(&lexpr, nid, (uint8_t)sz, lsig);
                CHECK_LIST_CAND(nid, sz, lsig);
            }
        }
    }

    /* 1b. scanl f init xs (before map so scanl is never starved by map!) */
    for (int xi = 1; xi < r0_cnt; xi++) {
        if (lexpr.items[xi].size > 1) continue;
        for (int ii = 0; ii < 2; ii++) {
            for (int fi = 0; fi < fn2.count; fi++) {
                if (fn2.items[fi].size > 4) continue;
                int sz = 2 + fn2.items[fi].size + lexpr.items[xi].size;
                if (sz > max_nodes) continue;
                for (int e = 0; e < n_ex; e++) {
                    const ListVal *in = &lexpr.items[xi].sig[e];
                    lsig[e].len = in->len;
                    int64_t acc = ii;
                    for (int k = 0; k < in->len; k++) {
                        env.a = acc; env.b = in->data[k];
                        acc = eval_int(&pool, fn2.items[fi].node_id, &env);
                        lsig[e].data[k] = acc;
                    }
                }
                int idx = lobs_insert(&lexpr, -1, (uint8_t)sz, lsig);
                if (idx >= 0) {
                    int nid = pool_add(&pool, OP_SCANL, fn2.items[fi].node_id, inits[ii], lexpr.items[xi].node_id, -1, ls);
                    lexpr.items[idx].node_id = nid;
                    CHECK_LIST_CAND(nid, sz, lsig);
                }
            }
        }
    }

    /* 1c. zipWith f xs ys */
    for (int xi = 1; xi < r0_cnt; xi++) {
        if (lexpr.items[xi].size > 1) continue;
        for (int yi = 1; yi < r0_cnt; yi++) {
            if (lexpr.items[yi].size > 2) continue;
            if (xi == yi && t->arity == 2) continue;
            for (int fi = 0; fi < fn2.count; fi++) {
                if (fn2.items[fi].size > 3) continue;
                int sz = 1 + fn2.items[fi].size + lexpr.items[xi].size + lexpr.items[yi].size;
                if (sz > max_nodes) continue;
                for (int e = 0; e < n_ex; e++) {
                    const ListVal *a = &lexpr.items[xi].sig[e];
                    const ListVal *b = &lexpr.items[yi].sig[e];
                    int m = a->len < b->len ? a->len : b->len;
                    lsig[e].len = m;
                    for (int k = 0; k < m; k++) {
                        env.a = a->data[k]; env.b = b->data[k];
                        lsig[e].data[k] = eval_int(&pool, fn2.items[fi].node_id, &env);
                    }
                }
                int idx = lobs_insert(&lexpr, -1, (uint8_t)sz, lsig);
                if (idx >= 0) {
                    int nid = pool_add(&pool, OP_ZIPWITH, fn2.items[fi].node_id, lexpr.items[xi].node_id, lexpr.items[yi].node_id, -1, ls);
                    lexpr.items[idx].node_id = nid;
                    CHECK_LIST_CAND(nid, sz, lsig);
                }
            }
        }
    }

    /* 1d. filter p xs */
    for (int xi = 1; xi < r0_cnt; xi++) {
        if (lexpr.items[xi].size > 1) continue;
        for (int fi = 0; fi < fn1.count; fi++) {
            if (!fn1.items[fi].is_bool || fn1.items[fi].size > 3) continue;
            int sz = 1 + fn1.items[fi].size + lexpr.items[xi].size;
            if (sz > max_nodes) continue;
            for (int e = 0; e < n_ex; e++) {
                const ListVal *in = &lexpr.items[xi].sig[e];
                lsig[e].len = 0;
                for (int k = 0; k < in->len; k++) {
                    env.a = in->data[k];
                    if (eval_int(&pool, fn1.items[fi].node_id, &env) != 0)
                        lsig[e].data[lsig[e].len++] = in->data[k];
                }
            }
            int idx = lobs_insert(&lexpr, -1, (uint8_t)sz, lsig);
            if (idx >= 0) {
                int nid = pool_add(&pool, OP_FILTER, fn1.items[fi].node_id, lexpr.items[xi].node_id, -1, -1, ls);
                lexpr.items[idx].node_id = nid;
                CHECK_LIST_CAND(nid, sz, lsig);
            }
        }
    }

    /* 1e. map f xs */
    for (int xi = 1; xi < r0_cnt; xi++) {
        if (lexpr.items[xi].size > 2) continue;
        for (int fi = 0; fi < fn1.count; fi++) {
            if (fn1.items[fi].size > 5) continue;
            int sz = 1 + fn1.items[fi].size + lexpr.items[xi].size;
            if (sz > max_nodes) continue;
            for (int e = 0; e < n_ex; e++) {
                const ListVal *in = &lexpr.items[xi].sig[e];
                lsig[e].len = in->len;
                for (int k = 0; k < in->len; k++) {
                    env.a = in->data[k];
                    lsig[e].data[k] = eval_int(&pool, fn1.items[fi].node_id, &env);
                }
            }
            int idx = lobs_insert(&lexpr, -1, (uint8_t)sz, lsig);
            if (idx >= 0) {
                int nid = pool_add(&pool, OP_MAP, fn1.items[fi].node_id, lexpr.items[xi].node_id, -1, -1, ls);
                lexpr.items[idx].node_id = nid;
                CHECK_LIST_CAND(nid, sz, lsig);
            } else if (t->out_type == TY_LIST && sz < best_size) {
                int hits = 0;
                for (int e = 0; e < n_ex; e++) {
                    Val v = make_list(&lsig[e]);
                    if (val_equal(&v, &t->train[e].out)) hits++;
                }
                if (hits == n_ex) {
                    int nid = pool_add(&pool, OP_MAP, fn1.items[fi].node_id, lexpr.items[xi].node_id, -1, -1, ls);
                    best_size = sz; best_node = nid; best_train_acc = 1.0; best_mdl = sz * bpn;
                }
            }
        }
    }

    /* 1f. iterate f init (len x) — bounded total EAL generator */
    int n_lenx = pool_add(&pool, OP_LEN, n_x, -1, -1, -1, ls);
    for (int ii = 0; ii < 2; ii++) {
        for (int fi = 0; fi < fn1.count; fi++) {
            if (fn1.items[fi].size > 3) continue;
            int sz = 1 + fn1.items[fi].size + 1 + 2;
            if (sz > max_nodes) continue;
            for (int e = 0; e < n_ex; e++) {
                int len = t->train[e].x.len;
                lsig[e].len = len;
                int64_t cur = ii;
                for (int k = 0; k < len; k++) {
                    lsig[e].data[k] = cur;
                    env.a = cur;
                    cur = eval_int(&pool, fn1.items[fi].node_id, &env);
                }
            }
            int idx = lobs_insert(&lexpr, -1, (uint8_t)sz, lsig);
            if (idx >= 0) {
                int nid = pool_add(&pool, OP_ITERATE, fn1.items[fi].node_id, inits[ii], n_lenx, -1, ls);
                lexpr.items[idx].node_id = nid;
                CHECK_LIST_CAND(nid, sz, lsig);
            }
        }
    }

    /* Round 2 ListExpr: rev / tail on Round-1 lists (for List->List tasks like double_then_reverse) */
    if (t->out_type == TY_LIST && best_node < 0) {
        int r1_cnt = lexpr.count;
        for (int i = r0_cnt; i < r1_cnt; i++) {
            int sz = 1 + lexpr.items[i].size;
            if (sz > max_nodes) continue;
            for (int e = 0; e < n_ex; e++) {
                const ListVal *in = &lexpr.items[i].sig[e];
                lsig[e].len = in->len;
                for (int k = 0; k < in->len; k++) lsig[e].data[k] = in->data[in->len - 1 - k];
            }
            int idx = lobs_insert(&lexpr, -1, (uint8_t)sz, lsig);
            if (idx >= 0) {
                int nid = pool_add(&pool, OP_REV, lexpr.items[i].node_id, -1, -1, -1, ls);
                lexpr.items[idx].node_id = nid;
                CHECK_LIST_CAND(nid, sz, lsig);
            }
        }
    }

    tel->total_candidates += lexpr.total_seen;
    tel->total_pruned += lexpr.pruned;

    /* Scalar IntExpr synthesis (for TY_INT tasks) */
    if (t->out_type == TY_INT) {
        IntObsTable iexpr;
        iobs_init(&iexpr, n_ex, 16384, 16);

        #define CHECK_INT_CAND(nid_c, sz_c, sig_c) do { \
            if ((sz_c) <= max_nodes) { \
                int _hits = 0; \
                for (int _e = 0; _e < n_ex; _e++) { \
                    if ((sig_c)[_e] == t->train[_e].out.i) _hits++; \
                } \
                if (!t->is_stochastic) { \
                    if (_hits == n_ex && (sz_c) < best_size) { \
                        best_size = (sz_c); best_node = (nid_c); best_train_acc = 1.0; \
                        best_mdl = (double)(sz_c) * bpn; \
                    } \
                } else { \
                    int _oov = 0; \
                    for (int _e = 0; _e < n_ex; _e++) { \
                        if ((sig_c)[_e] < 0 || (sig_c)[_e] >= t->vocab_size) { _oov = 1; break; } \
                    } \
                    double _ph = _oov ? (1.0 / (double)t->vocab_size) : (((double)_hits + 1.0) / ((double)n_ex + 2.0)); \
                    double _ce = _oov ? log2((double)t->vocab_size) : discrete_ce_bits(_hits, n_ex, t->vocab_size, _ph); \
                    double _mdl = (double)(sz_c) * bpn + 8.0 + (double)n_ex * _ce; \
                    if (_mdl < best_mdl - 1e-6 || (fabs(_mdl - best_mdl) <= 1e-6 && (sz_c) < best_size)) { \
                        best_mdl = _mdl; best_size = (sz_c); best_node = (nid_c); \
                        best_train_acc = (double)_hits / (double)n_ex; \
                    } \
                } \
            } \
        } while (0)

        /* Atoms: 0, 1 */
        for (int i = 0; i < n_ex; i++) isig[i] = 0;
        iobs_insert(&iexpr, n_c0, 1, isig); CHECK_INT_CAND(n_c0, 1, isig);
        for (int i = 0; i < n_ex; i++) isig[i] = 1;
        iobs_insert(&iexpr, n_c1, 1, isig); CHECK_INT_CAND(n_c1, 1, isig);

        /* len(xs), head(xs) */
        for (int xi = 1; xi < lexpr.count; xi++) {
            int sz = 1 + lexpr.items[xi].size;
            if (sz > max_nodes) continue;
            for (int e = 0; e < n_ex; e++) isig[e] = lexpr.items[xi].sig[e].len;
            int idx = iobs_insert(&iexpr, -1, (uint8_t)sz, isig);
            if (idx >= 0) {
                int nid = pool_add(&pool, OP_LEN, lexpr.items[xi].node_id, -1, -1, -1, ls);
                iexpr.items[idx].node_id = nid;
                CHECK_INT_CAND(nid, sz, isig);
            }
            for (int e = 0; e < n_ex; e++) isig[e] = lexpr.items[xi].sig[e].len > 0 ? lexpr.items[xi].sig[e].data[0] : 0;
            idx = iobs_insert(&iexpr, -1, (uint8_t)sz, isig);
            if (idx >= 0) {
                int nid = pool_add(&pool, OP_HEAD, lexpr.items[xi].node_id, -1, -1, -1, ls);
                iexpr.items[idx].node_id = nid;
                CHECK_INT_CAND(nid, sz, isig);
            }
        }

        /* Learned List->Int libraries FIRST (minimal AST size wins ObsPrune!) */
        for (int l = 0; l < ls->n_libs; l++) {
            if (ls->libs[l].param_type == TY_LIST && ls->libs[l].ret_type == TY_INT) {
                for (int xi = 1; xi < lexpr.count; xi++) {
                    int sz = 1 + lexpr.items[xi].size;
                    if (sz > max_nodes) continue;
                    for (int e = 0; e < n_ex; e++) {
                        env.has_p = 1;
                        env.p = make_list(&lexpr.items[xi].sig[e]);
                        isig[e] = eval_int(&ls->pool, ls->libs[l].body_node, &env);
                    }
                    env.has_p = 0;
                    int idx = iobs_insert(&iexpr, -1, (uint8_t)sz, isig);
                    if (idx >= 0) {
                        int nid = pool_add(&pool, OP_LIB_CALL, lexpr.items[xi].node_id, -1, -1, l, ls);
                        iexpr.items[idx].node_id = nid;
                        CHECK_INT_CAND(nid, sz, isig);
                    } else {
                        int nid = pool_add(&pool, OP_LIB_CALL, lexpr.items[xi].node_id, -1, -1, l, ls);
                        CHECK_INT_CAND(nid, sz, isig);
                    }
                }
            }
        }

        /* foldl via Superposition Batch Evaluation over Fn2 batches! */
        for (int xi = 1; xi < lexpr.count; xi++) {
            int xsz = lexpr.items[xi].size;
            /* Restrict deeper Fn2 folds to base lists so search stays ultra-fast */
            int fn2_limit = (xsz <= 1) ? max_fn2 : (xsz <= 6 ? 6 : 3);
            if (xsz + 3 > max_nodes) continue;
            for (int ii = 0; ii < 2; ii++) {
                int batch_nodes[SUP_BATCH_SIZE];
                int batch_sizes[SUP_BATCH_SIZE];
                int nb = 0;
                for (int fi = 0; fi < fn2.count; fi++) {
                    if (fn2.items[fi].size > fn2_limit) continue;
                    int sz = 2 + fn2.items[fi].size + xsz;
                    if (sz > max_nodes) continue;
                    batch_nodes[nb] = fn2.items[fi].node_id;
                    batch_sizes[nb] = sz;
                    nb++;
                    if (nb == SUP_BATCH_SIZE) {
                        eval_sup_foldl_batch(&pool, ls, lexpr.items[xi].sig, n_ex, batch_nodes, ii, nb, sup_out, tel);
                        for (int b = 0; b < nb; b++) {
                            int idx = (batch_sizes[b] <= 14) ? iobs_insert(&iexpr, -1, (uint8_t)batch_sizes[b], sup_out[b]) : -1;
                            if (idx >= 0) {
                                int nid = pool_add(&pool, OP_FOLDL, batch_nodes[b], inits[ii], lexpr.items[xi].node_id, -1, ls);
                                iexpr.items[idx].node_id = nid;
                                CHECK_INT_CAND(nid, batch_sizes[b], sup_out[b]);
                            } else {
                                int hits = 0;
                                for (int e = 0; e < n_ex; e++) if (sup_out[b][e] == t->train[e].out.i) hits++;
                                if ((!t->is_stochastic && hits == n_ex && batch_sizes[b] < best_size) || t->is_stochastic) {
                                    int nid = pool_add(&pool, OP_FOLDL, batch_nodes[b], inits[ii], lexpr.items[xi].node_id, -1, ls);
                                    CHECK_INT_CAND(nid, batch_sizes[b], sup_out[b]);
                                }
                            }
                        }
                        nb = 0;
                    }
                }
                if (nb > 0) {
                    eval_sup_foldl_batch(&pool, ls, lexpr.items[xi].sig, n_ex, batch_nodes, ii, nb, sup_out, tel);
                    for (int b = 0; b < nb; b++) {
                        int idx = (batch_sizes[b] <= 14) ? iobs_insert(&iexpr, -1, (uint8_t)batch_sizes[b], sup_out[b]) : -1;
                        if (idx >= 0) {
                            int nid = pool_add(&pool, OP_FOLDL, batch_nodes[b], inits[ii], lexpr.items[xi].node_id, -1, ls);
                            iexpr.items[idx].node_id = nid;
                            CHECK_INT_CAND(nid, batch_sizes[b], sup_out[b]);
                        } else {
                            int hits = 0;
                            for (int e = 0; e < n_ex; e++) if (sup_out[b][e] == t->train[e].out.i) hits++;
                            if ((!t->is_stochastic && hits == n_ex && batch_sizes[b] < best_size) || t->is_stochastic) {
                                int nid = pool_add(&pool, OP_FOLDL, batch_nodes[b], inits[ii], lexpr.items[xi].node_id, -1, ls);
                                CHECK_INT_CAND(nid, batch_sizes[b], sup_out[b]);
                            }
                        }
                    }
                }
            }
        }

        /* Verify Superposition exactness against independent single-term eval_int */
        verify_superposition_exact(&pool, ls, t, &iexpr, tel);

        /* Post-transforms on IntExpr: unary (not, mod2), eq(., 1), APP1(Fn1, e), and binary combinations */
        int base_icnt = iexpr.count;
        /* Unary + eq(e, 1) (needed for Dyck-1: eq (foldl dyck 1 x) 1) */
        for (int i = 0; i < base_icnt; i++) {
            int esz = iexpr.items[i].size;
            const int64_t *S = iexpr.items[i].sig;
            if (esz + 1 <= max_nodes) {
                for (int e = 0; e < n_ex; e++) isig[e] = (S[e] == 0) ? 1 : 0;
                int idx = iobs_insert(&iexpr, -1, (uint8_t)(esz + 1), isig);
                if (idx >= 0) {
                    int nid = pool_add(&pool, OP_NOT, iexpr.items[i].node_id, -1, -1, -1, ls);
                    iexpr.items[idx].node_id = nid;
                    CHECK_INT_CAND(nid, esz + 1, isig);
                }
                for (int e = 0; e < n_ex; e++) isig[e] = safe_mod2(S[e]);
                idx = iobs_insert(&iexpr, -1, (uint8_t)(esz + 1), isig);
                if (idx >= 0) {
                    int nid = pool_add(&pool, OP_MOD2, iexpr.items[i].node_id, -1, -1, -1, ls);
                    iexpr.items[idx].node_id = nid;
                    CHECK_INT_CAND(nid, esz + 1, isig);
                }
            }
            if (esz + 2 <= max_nodes) {
                for (int e = 0; e < n_ex; e++) isig[e] = (S[e] == 1) ? 1 : 0;
                int idx = iobs_insert(&iexpr, -1, (uint8_t)(esz + 2), isig);
                if (idx >= 0) {
                    int nid = pool_add(&pool, OP_EQ, iexpr.items[i].node_id, n_c1, -1, -1, ls);
                    iexpr.items[idx].node_id = nid;
                    CHECK_INT_CAND(nid, esz + 2, isig);
                }
            }
        }

        /* APP1(Fn1, e) on small IntExpr (discovers noisy Markov wraparound (a+1) mod 4, etc.) */
        if (t->is_stochastic || best_node < 0) {
            for (int i = 2; i < base_icnt; i++) {
                if (iexpr.items[i].size > 4) continue;
                const int64_t *S = iexpr.items[i].sig;
                for (int fi = 0; fi < fn1.count; fi++) {
                    int sz = 1 + fn1.items[fi].size + iexpr.items[i].size;
                    if (sz > max_nodes) continue;
                    for (int e = 0; e < n_ex; e++) {
                        env.a = S[e];
                        isig[e] = eval_int(&pool, fn1.items[fi].node_id, &env);
                    }
                    int nid = pool_add(&pool, OP_APP1, fn1.items[fi].node_id, iexpr.items[i].node_id, -1, -1, ls);
                    CHECK_INT_CAND(nid, sz, isig);
                }
            }
        }

        /* Binary combinations of small IntExpr (e.g. xor (head (rev x)) (mod2 (len x))) */
        if (best_node < 0 || t->is_stochastic) {
            int small_ids[128], n_small = 0;
            for (int i = 0; i < iexpr.count && n_small < 128; i++) {
                if (iexpr.items[i].size <= 4) small_ids[n_small++] = i;
            }
            static const OpKind comb_ops[5] = {OP_XOR, OP_ADD, OP_SUB, OP_EQ, OP_LT};
            for (int opi = 0; opi < 5; opi++) {
                OpKind op = comb_ops[opi];
                for (int a = 0; a < n_small; a++) {
                    int ia = small_ids[a];
                    for (int b = 0; b < n_small; b++) {
                        int ib = small_ids[b];
                        int sz = 1 + iexpr.items[ia].size + iexpr.items[ib].size;
                        if (sz > max_nodes || sz >= best_size) continue;
                        const int64_t *L = iexpr.items[ia].sig;
                        const int64_t *R = iexpr.items[ib].sig;
                        for (int e = 0; e < n_ex; e++) {
                            switch (op) {
                                case OP_XOR: isig[e] = ((L[e] != 0) != (R[e] != 0)) ? 1 : 0; break;
                                case OP_ADD: isig[e] = safe_add(L[e], R[e]); break;
                                case OP_SUB: isig[e] = safe_sub(L[e], R[e]); break;
                                case OP_EQ:  isig[e] = (L[e] == R[e]) ? 1 : 0; break;
                                case OP_LT:  isig[e] = (L[e] < R[e]) ? 1 : 0; break;
                                default: isig[e] = 0; break;
                            }
                        }
                        int hits = 0;
                        for (int e = 0; e < n_ex; e++) if (isig[e] == t->train[e].out.i) hits++;
                        if ((!t->is_stochastic && hits == n_ex) || t->is_stochastic) {
                            int nid = pool_add(&pool, op, iexpr.items[ia].node_id, iexpr.items[ib].node_id, -1, -1, ls);
                            CHECK_INT_CAND(nid, sz, isig);
                        }
                    }
                }
            }
        }

        tel->total_candidates += iexpr.total_seen;
        tel->total_pruned += iexpr.pruned;
        iobs_free(&iexpr);
    }

    int found = (best_node >= 0 && best_size <= max_nodes);
    if (found) {
        int copied = pool_copy(&pool, best_node, sol_pool, ls);
        res->solved = 1;
        res->node_id = copied;
        res->ast_size = sol_pool->nodes[copied].size;
        res->eal_depth = sol_pool->nodes[copied].eal_depth;
        res->solve_ms = now_ms() - t0;
        res->prog_bits = (double)res->ast_size * bpn;
        res->train_acc = best_train_acc;
        format_program(sol_pool, copied, t->arity, ls, res->term_str, sizeof(res->term_str));

        /* Evaluate held-out ID and 2x-10x OOD splits */
        int train_hits = (int)llround(best_train_acc * (double)t->n_train);
        double p_hit_tr = ((double)train_hits + 1.0) / ((double)t->n_train + 2.0);
        int id_hits = 0, ood_hits = 0;
        for (int e = 0; e < t->n_test_id; e++) {
            env.x = &t->test_id[e].x; env.y = &t->test_id[e].y;
            Val got = (t->out_type == TY_INT) ? make_int(eval_int(sol_pool, copied, &env)) : eval_ast(sol_pool, copied, &env);
            if (val_equal(&got, &t->test_id[e].out)) id_hits++;
        }
        for (int e = 0; e < t->n_test_ood; e++) {
            env.x = &t->test_ood[e].x; env.y = &t->test_ood[e].y;
            Val got = (t->out_type == TY_INT) ? make_int(eval_int(sol_pool, copied, &env)) : eval_ast(sol_pool, copied, &env);
            if (val_equal(&got, &t->test_ood[e].out)) ood_hits++;
        }
        res->id_acc = (double)id_hits / (double)t->n_test_id;
        res->ood_acc = (double)ood_hits / (double)t->n_test_ood;
        if (!t->is_stochastic && id_hits == t->n_test_id && ood_hits == t->n_test_ood) {
            res->id_ce_bpt = 0.0;
            res->ood_ce_bpt = 0.0;
            res->total_mdl_ood = res->prog_bits;
            res->mdl_bpt_ood = res->prog_bits / (double)t->n_test_ood;
        } else {
            res->id_ce_bpt = discrete_ce_bits(id_hits, t->n_test_id, t->vocab_size, p_hit_tr);
            res->ood_ce_bpt = discrete_ce_bits(ood_hits, t->n_test_ood, t->vocab_size, p_hit_tr);
            double param_overhead = t->is_stochastic ? 8.0 : 0.0;
            res->total_mdl_ood = res->prog_bits + param_overhead + (double)t->n_test_ood * res->ood_ce_bpt;
            res->mdl_bpt_ood = res->total_mdl_ood / (double)t->n_test_ood;
        }
    }

    free(lsig);
    lobs_free(&lexpr);
    iobs_free(&fn2);
    iobs_free(&fn1);
    pool_free(&pool);
    return found;
}

/* ==================== WAKE-SLEEP LIBRARY LEARNING (DreamCoder / Stitch Anti-Unification) ==================== */

typedef struct {
    int pattern_node;   /* in temp pool with OP_VAR_P as hole */
    ValType param_type;
    ValType ret_type;
    int body_size;
    int occurrences;
    double mdl_saving;
} LibCandidate;

/* Replace child `hole_child` of node `root` with OP_VAR_P */
static int clone_with_hole(const NodePool *src, int cur, int hole_slot, NodePool *dst, const LibStore *ls) {
    const AstNode *n = &src->nodes[cur];
    int c[3] = {n->c[0], n->c[1], n->c[2]};
    for (int i = 0; i < 3; i++) {
        if (i == hole_slot) c[i] = pool_add(dst, OP_VAR_P, -1, -1, -1, -1, ls);
        else if (c[i] >= 0) c[i] = pool_copy(src, c[i], dst, ls);
    }
    return pool_add(dst, n->op, c[0], c[1], c[2], n->lib_id, ls);
}

/* Match pattern (with OP_VAR_P) against ast; if match, writes matched arg node to *out_arg */
static int match_pattern(const NodePool *pat_p, int pat_id, const NodePool *ast_p, int ast_id, int *out_arg) {
    if (pat_id < 0 && ast_id < 0) return 1;
    if (pat_id < 0 || ast_id < 0) return 0;
    const AstNode *pn = &pat_p->nodes[pat_id];
    if (pn->op == OP_VAR_P) {
        if (*out_arg < 0) { *out_arg = ast_id; return 1; }
        return ast_struct_eq(ast_p, *out_arg, ast_p, ast_id);
    }
    const AstNode *an = &ast_p->nodes[ast_id];
    if (pn->op != an->op || pn->lib_id != an->lib_id) return 0;
    return match_pattern(pat_p, pn->c[0], ast_p, an->c[0], out_arg) &&
           match_pattern(pat_p, pn->c[1], ast_p, an->c[1], out_arg) &&
           match_pattern(pat_p, pn->c[2], ast_p, an->c[2], out_arg);
}

static int count_matches_in_ast(const NodePool *pat_p, int pat_id, const NodePool *ast_p, int ast_id) {
    if (ast_id < 0) return 0;
    int arg = -1;
    if (match_pattern(pat_p, pat_id, ast_p, ast_id, &arg) && arg >= 0) {
        return 1 + count_matches_in_ast(pat_p, pat_id, ast_p, arg);
    }
    const AstNode *an = &ast_p->nodes[ast_id];
    int total = 0;
    for (int i = 0; i < 3; i++) total += count_matches_in_ast(pat_p, pat_id, ast_p, an->c[i]);
    return total;
}

static int rewrite_with_lib(const NodePool *src, int ast_id, const LibStore *ls, int lib_id, NodePool *dst) {
    if (ast_id < 0) return -1;
    int arg = -1;
    if (match_pattern(&ls->pool, ls->libs[lib_id].body_node, src, ast_id, &arg) && arg >= 0) {
        int new_arg = rewrite_with_lib(src, arg, ls, lib_id, dst);
        return pool_add(dst, OP_LIB_CALL, new_arg, -1, -1, lib_id, ls);
    }
    const AstNode *n = &src->nodes[ast_id];
    int c0 = rewrite_with_lib(src, n->c[0], ls, lib_id, dst);
    int c1 = rewrite_with_lib(src, n->c[1], ls, lib_id, dst);
    int c2 = rewrite_with_lib(src, n->c[2], ls, lib_id, dst);
    return pool_add(dst, n->op, c0, c1, c2, n->lib_id, ls);
}

/* Collect candidate 1-arg abstractions from all solved ASTs (List->Int folds, List->List scans/maps, Int->Int ops) */
static void collect_candidates_rec(
    const NodePool *sol_pool, int id, const LibStore *ls,
    NodePool *cand_pool, LibCandidate *cands, int *n_cands, int max_cands
) {
    if (id < 0 || *n_cands >= max_cands) return;
    const AstNode *n = &sol_pool->nodes[id];
    int hole_slot = -1;
    ValType pt = TY_LIST, rt = TY_INT;
    if ((n->op == OP_FOLDL || n->op == OP_FOLDR) && n->size >= 4) {
        hole_slot = 2; pt = TY_LIST; rt = TY_INT;
    } else if (n->op == OP_SCANL && n->size >= 4) {
        hole_slot = 2; pt = TY_LIST; rt = TY_LIST;
    } else if ((n->op == OP_MAP || n->op == OP_FILTER) && n->size >= 4) {
        hole_slot = 1; pt = TY_LIST; rt = TY_LIST;
    }
    if (hole_slot >= 0) {
        int pnode = clone_with_hole(sol_pool, id, hole_slot, cand_pool, ls);
        int dup = 0;
        for (int i = 0; i < *n_cands; i++) {
            if (ast_struct_eq(cand_pool, cands[i].pattern_node, cand_pool, pnode)) { dup = 1; break; }
        }
        if (!dup) {
            cands[*n_cands].pattern_node = pnode;
            cands[*n_cands].param_type = pt;
            cands[*n_cands].ret_type = rt;
            cands[*n_cands].body_size = cand_pool->nodes[pnode].size;
            cands[*n_cands].occurrences = 0;
            cands[*n_cands].mdl_saving = 0.0;
            (*n_cands)++;
        }
    }
    for (int i = 0; i < 3; i++) {
        collect_candidates_rec(sol_pool, n->c[i], ls, cand_pool, cands, n_cands, max_cands);
    }
}

static int run_sleep_pass(
    const Task tasks[NUM_TASKS],
    TaskResult results[NUM_TASKS],
    NodePool *sol_pool,
    LibStore *ls,
    double *corpus_mdl_before,
    double *corpus_mdl_after
) {
    int total_nodes_before = 0;
    for (int i = 0; i < NUM_TASKS; i++) {
        if (results[i].solved) total_nodes_before += results[i].ast_size;
    }
    double bpn_before = dsl_bits_per_node(ls->n_libs);
    double lib_def_bits = 0.0;
    for (int l = 0; l < ls->n_libs; l++) {
        lib_def_bits += (double)ls->libs[l].body_size * dsl_bits_per_node(l);
    }
    *corpus_mdl_before = lib_def_bits + (double)total_nodes_before * bpn_before;

    int added = 0;
    while (ls->n_libs < MAX_LIBS) {
        NodePool cand_pool;
        pool_init(&cand_pool, 4096);
        LibCandidate cands[128];
        int n_cands = 0;
        for (int i = 0; i < NUM_TASKS; i++) {
            if (results[i].solved) {
                collect_candidates_rec(sol_pool, results[i].node_id, ls, &cand_pool, cands, &n_cands, 128);
            }
        }

        int cur_nodes = 0;
        for (int i = 0; i < NUM_TASKS; i++) if (results[i].solved) cur_nodes += results[i].ast_size;
        double cur_bpn = dsl_bits_per_node(ls->n_libs);
        double next_bpn = dsl_bits_per_node(ls->n_libs + 1);
        double cur_prog_mdl = (double)cur_nodes * cur_bpn;

        int best_ci = -1;
        double best_saving = 0.0;
        for (int ci = 0; ci < n_cands; ci++) {
            int uses = 0;
            for (int i = 0; i < NUM_TASKS; i++) {
                if (results[i].solved) {
                    uses += count_matches_in_ast(&cand_pool, cands[ci].pattern_node, sol_pool, results[i].node_id);
                }
            }
            if (uses < 2) continue;
            /* Replacing body_size (with hole=1, so body_size-1 non-hole nodes) with OP_LIB_CALL (1 node) saves (body_size - 2) nodes per use */
            int nodes_saved = uses * (cands[ci].body_size - 2);
            double def_cost = (double)cands[ci].body_size * cur_bpn;
            double new_prog_mdl = (double)(cur_nodes - nodes_saved) * next_bpn + def_cost;
            double saving = cur_prog_mdl - new_prog_mdl;
            cands[ci].occurrences = uses;
            cands[ci].mdl_saving = saving;
            if (saving > best_saving) {
                best_saving = saving;
                best_ci = ci;
            }
        }

        if (best_ci < 0 || best_saving <= 0.0) {
            pool_free(&cand_pool);
            break;
        }

        /* Accept strictly MDL-compressing abstraction */
        int lid = ls->n_libs++;
        Library *L = &ls->libs[lid];
        L->id = lid;
        snprintf(L->name, sizeof(L->name), "L%d", lid);
        L->param_type = cands[best_ci].param_type;
        L->ret_type = cands[best_ci].ret_type;
        L->body_node = pool_copy(&cand_pool, cands[best_ci].pattern_node, &ls->pool, ls);
        L->body_size = ls->pool.nodes[L->body_node].size;
        L->uses = cands[best_ci].occurrences;
        L->mdl_saved = best_saving;

        /* Rewrite all currently solved ASTs to use the new library */
        double bpn_now = dsl_bits_per_node(ls->n_libs);
        for (int i = 0; i < NUM_TASKS; i++) {
            if (results[i].solved) {
                int rewritten = rewrite_with_lib(sol_pool, results[i].node_id, ls, lid, sol_pool);
                results[i].node_id = rewritten;
                results[i].ast_size = sol_pool->nodes[rewritten].size;
                results[i].prog_bits = (double)results[i].ast_size * bpn_now;
                if (!tasks[i].is_stochastic && results[i].ood_ce_bpt == 0.0) {
                    results[i].total_mdl_ood = results[i].prog_bits;
                    results[i].mdl_bpt_ood = results[i].prog_bits / (double)tasks[i].n_test_ood;
                } else {
                    double po = tasks[i].is_stochastic ? 8.0 : 0.0;
                    results[i].total_mdl_ood = results[i].prog_bits + po + (double)tasks[i].n_test_ood * results[i].ood_ce_bpt;
                    results[i].mdl_bpt_ood = results[i].total_mdl_ood / (double)tasks[i].n_test_ood;
                }
                format_program(sol_pool, rewritten, tasks[i].arity, ls, results[i].term_str, sizeof(results[i].term_str));
            }
        }
        added++;
        pool_free(&cand_pool);
    }

    int total_nodes_after = 0;
    for (int i = 0; i < NUM_TASKS; i++) {
        if (results[i].solved) total_nodes_after += results[i].ast_size;
    }
    double lib_def_after = 0.0;
    for (int l = 0; l < ls->n_libs; l++) {
        lib_def_after += (double)ls->libs[l].body_size * dsl_bits_per_node(l);
    }
    *corpus_mdl_after = lib_def_after + (double)total_nodes_after * dsl_bits_per_node(ls->n_libs);
    return added;
}

static void json_escape(FILE *f, const char *s) {
    fputc('"', f);
    for (; *s; s++) {
        if (*s == '"' || *s == '\\') fputc('\\', f);
        fputc(*s, f);
    }
    fputc('"', f);
}

int main(int argc, char **argv) {
    const char *json_path = NULL;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) json_path = argv[++i];
    }

    Task *tasks = (Task *)calloc(NUM_TASKS, sizeof(Task));
    if (!tasks) return 1;
    init_all_tasks(tasks);

    LibStore ls;
    memset(&ls, 0, sizeof(ls));
    pool_init(&ls.pool, 4096);

    NodePool sol_pool;
    pool_init(&sol_pool, 32768);

    TaskResult results[NUM_TASKS];
    memset(results, 0, sizeof(results));
    Telemetry tel;
    memset(&tel, 0, sizeof(tel));

    double t_total_0 = now_ms();

    /* ==================== WAKE ROUND 1 (Base DSL, strict AST budget <= 12) ==================== */
    int wake1_solved = 0;
    for (int i = 0; i < NUM_TASKS; i++) {
        if (synthesize_task(&tasks[i], &ls, 12, &sol_pool, &results[i], &tel)) {
            results[i].wake_round = 1;
            wake1_solved++;
        }
    }

    /* ==================== SLEEP PASS 1 (Extract MDL-compressing libraries) ==================== */
    double s1_before = 0.0, s1_after = 0.0;
    int s1_added = run_sleep_pass(tasks, results, &sol_pool, &ls, &s1_before, &s1_after);

    /* ==================== WAKE ROUND 2A (Budget <= 12 WITH Sleep Libraries) ==================== */
    int wake2a_unlocked = 0;
    for (int i = 0; i < NUM_TASKS; i++) {
        if (!results[i].solved) {
            if (synthesize_task(&tasks[i], &ls, 12, &sol_pool, &results[i], &tel)) {
                results[i].wake_round = 2;
                wake2a_unlocked++;
            }
        }
    }

    /* ==================== WAKE ROUND 2B (Iterative Deepening 16 -> 24 WITH Sleep Libraries) ==================== */
    int wake2b_solved = 0;
    int wake2b_upgraded = 0;
    for (int i = 0; i < NUM_TASKS; i++) {
        if (!results[i].solved || tasks[i].is_stochastic) {
            TaskResult cand;
            memset(&cand, 0, sizeof(cand));
            int ok = synthesize_task(&tasks[i], &ls, 16, &sol_pool, &cand, &tel);
            if (!ok) {
                memset(&cand, 0, sizeof(cand));
                ok = synthesize_task(&tasks[i], &ls, MAX_AST_NODES, &sol_pool, &cand, &tel);
            }
            if (ok && (!results[i].solved || cand.total_mdl_ood < results[i].total_mdl_ood - 1e-6)) {
                int was_solved = results[i].solved;
                cand.wake_round = 3;
                results[i] = cand;
                if (was_solved) wake2b_upgraded++;
                else wake2b_solved++;
            }
        }
    }

    /* ==================== SLEEP PASS 2 (Post-Round Compression across all solved tasks) ==================== */
    double s2_before = 0.0, s2_after = 0.0;
    int s2_added = run_sleep_pass(tasks, results, &sol_pool, &ls, &s2_before, &s2_after);
    double total_ms = now_ms() - t_total_0;

    /* Anti-Cheat Audit */
    int audit_pass = 1;
    int total_solved = 0;
    for (int i = 0; i < NUM_TASKS; i++) {
        if (results[i].solved) {
            total_solved++;
            if (results[i].ast_size > MAX_AST_NODES || results[i].eal_depth > 4) audit_pass = 0;
        }
    }
    if (tel.sup_mismatches != 0) audit_pass = 0;

    printf("=== SupGen EAL + Superposition + ObsPrune + Wake-Sleep Engine ===\n");
    printf("Total time: %.1f ms | Solved: %d/%d (Wake1[<=12]: %d, Wake2A[<=12+Libs]: +%d, Wake2B[<=24+Libs]: +%d new, %d upgraded)\n",
           total_ms, total_solved, NUM_TASKS, wake1_solved, wake2a_unlocked, wake2b_solved, wake2b_upgraded);
    printf("ObsPrune: %llu candidates -> %llu pruned (%.2f%% reduction)\n",
           (unsigned long long)tel.total_candidates, (unsigned long long)tel.total_pruned,
           tel.total_candidates ? 100.0 * (double)tel.total_pruned / (double)tel.total_candidates : 0.0);
    printf("Superposition: %llu batches, %llu terms | Exactness check: %llu verified, %llu mismatches\n",
           (unsigned long long)tel.sup_batches_run, (unsigned long long)tel.sup_terms_evaluated,
           (unsigned long long)tel.sup_verified_terms, (unsigned long long)tel.sup_mismatches);
    printf("Sleep1: +%d libs (MDL %.1f -> %.1f bits) | Sleep2: +%d libs (MDL %.1f -> %.1f bits)\n",
           s1_added, s1_before, s1_after, s2_added, s2_before, s2_after);
    printf("Anti-Cheat Audit: %s (ast_size<=%d, 0 float weights, 0 lookup tables, EAL total)\n\n",
           audit_pass ? "PASS" : "FAIL", MAX_AST_NODES);

    for (int l = 0; l < ls.n_libs; l++) {
        char lbuf[256];
        StrBuf sb = {lbuf, 0, sizeof(lbuf)};
        lbuf[0] = '\0';
        sb_puts(&sb, "λp. ");
        print_ast_rec(&ls.pool, ls.libs[l].body_node, &ls, 0, &sb);
        printf("  Lib %s := %s  [size=%d, uses=%d, saved=%.1f bits]\n",
               ls.libs[l].name, lbuf, ls.libs[l].body_size, ls.libs[l].uses, ls.libs[l].mdl_saved);
    }
    printf("\n");

    for (int i = 0; i < NUM_TASKS; i++) {
        const char *wstr = results[i].wake_round == 1 ? "W1" : (results[i].wake_round == 2 ? "W2A" : "W2B");
        printf("T%d #%02d %-21s [%s] sz=%2d bits=%5.1f ID=%5.1f%% OOD=%5.1f%% CE=%.3f t=%5.1fms | %s\n",
               tasks[i].tier, i + 1, tasks[i].name, wstr, results[i].ast_size, results[i].prog_bits,
               100.0 * results[i].id_acc, 100.0 * results[i].ood_acc, results[i].ood_ce_bpt,
               results[i].solve_ms, results[i].term_str);
    }

    if (json_path) {
        FILE *f = fopen(json_path, "w");
        if (!f) { perror("fopen json"); return 1; }
        fprintf(f, "{\n");
        fprintf(f, "  \"total_ms\": %.3f,\n", total_ms);
        fprintf(f, "  \"wake1_solved\": %d,\n", wake1_solved);
        fprintf(f, "  \"wake2a_unlocked\": %d,\n", wake2a_unlocked);
        fprintf(f, "  \"wake2b_solved\": %d,\n", wake2b_solved);
        fprintf(f, "  \"wake2b_upgraded\": %d,\n", wake2b_upgraded);
        fprintf(f, "  \"total_solved\": %d,\n", total_solved);
        fprintf(f, "  \"audit_pass\": %s,\n", audit_pass ? "true" : "false");
        fprintf(f, "  \"obs_candidates\": %llu,\n", (unsigned long long)tel.total_candidates);
        fprintf(f, "  \"obs_pruned\": %llu,\n", (unsigned long long)tel.total_pruned);
        fprintf(f, "  \"sup_batches\": %llu,\n", (unsigned long long)tel.sup_batches_run);
        fprintf(f, "  \"sup_terms\": %llu,\n", (unsigned long long)tel.sup_terms_evaluated);
        fprintf(f, "  \"sup_verified\": %llu,\n", (unsigned long long)tel.sup_verified_terms);
        fprintf(f, "  \"sup_mismatches\": %llu,\n", (unsigned long long)tel.sup_mismatches);
        fprintf(f, "  \"sleep1\": {\"added\": %d, \"mdl_before\": %.2f, \"mdl_after\": %.2f},\n", s1_added, s1_before, s1_after);
        fprintf(f, "  \"sleep2\": {\"added\": %d, \"mdl_before\": %.2f, \"mdl_after\": %.2f},\n", s2_added, s2_before, s2_after);
        fprintf(f, "  \"libs\": [\n");
        for (int l = 0; l < ls.n_libs; l++) {
            char lbuf[256];
            StrBuf sb = {lbuf, 0, sizeof(lbuf)};
            lbuf[0] = '\0';
            sb_puts(&sb, "λp. ");
            print_ast_rec(&ls.pool, ls.libs[l].body_node, &ls, 0, &sb);
            fprintf(f, "    {\"name\": \"%s\", \"def\": ", ls.libs[l].name);
            json_escape(f, lbuf);
            fprintf(f, ", \"size\": %d, \"uses\": %d, \"mdl_saved\": %.2f}%s\n",
                    ls.libs[l].body_size, ls.libs[l].uses, ls.libs[l].mdl_saved, l + 1 < ls.n_libs ? "," : "");
        }
        fprintf(f, "  ],\n");
        fprintf(f, "  \"tasks\": [\n");
        for (int i = 0; i < NUM_TASKS; i++) {
            fprintf(f, "    {\"id\": %d, \"tier\": %d, \"name\": \"%s\", \"is_stochastic\": %d, \"n_train\": %d, \"n_test_id\": %d, \"n_test_ood\": %d, \"solved\": %d, \"wake_round\": %d, \"ast_size\": %d, \"eal_depth\": %d, \"prog_bits\": %.2f, \"solve_ms\": %.2f, \"train_acc\": %.6f, \"id_acc\": %.6f, \"ood_acc\": %.6f, \"id_ce_bpt\": %.6f, \"ood_ce_bpt\": %.6f, \"total_mdl_ood\": %.2f, \"mdl_bpt_ood\": %.6f, \"term\": ",
                    i + 1, tasks[i].tier, tasks[i].name, tasks[i].is_stochastic,
                    tasks[i].n_train, tasks[i].n_test_id, tasks[i].n_test_ood,
                    results[i].solved, results[i].wake_round, results[i].ast_size, results[i].eal_depth,
                    results[i].prog_bits, results[i].solve_ms,
                    results[i].train_acc, results[i].id_acc, results[i].ood_acc,
                    results[i].id_ce_bpt, results[i].ood_ce_bpt, results[i].total_mdl_ood, results[i].mdl_bpt_ood);
            json_escape(f, results[i].term_str);
            fprintf(f, "}%s\n", i + 1 < NUM_TASKS ? "," : "");
        }
        fprintf(f, "  ]\n}\n");
        fclose(f);
    }

    pool_free(&sol_pool);
    pool_free(&ls.pool);
    free(tasks);
    return audit_pass ? 0 : 1;
}
