#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>

#include "tasks.h"

#define D_MODEL 16
#define N_HEADS 2
#define HEAD_DIM (D_MODEL / N_HEADS)
#define N_LAYERS 2
#define D_FF 32
#define MAX_SEQ 128

static double now_ms(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec * 1000.0 + (double)ts.tv_nsec * 1e-6;
}

static inline double silu(double x) {
    double s = 1.0 / (1.0 + exp(-x));
    return x * s;
}

static inline double dsilu(double x) {
    double s = 1.0 / (1.0 + exp(-x));
    return s * (1.0 + x * (1.0 - s));
}

/* Flat-buffer Tiny Causal Transformer (GPT) with exact analytical backprop */
typedef struct {
    int v_in;
    int v_out;
    int n_params;
    double *p;      /* contiguous parameters */
    double *g;      /* contiguous gradients */
    double *m;      /* Adam 1st moment */
    double *v;      /* Adam 2nd moment */
    int step;

    /* Parameter offsets into p/g */
    int off_tok;
    int off_ln1_g[N_LAYERS], off_ln1_b[N_LAYERS];
    int off_wq[N_LAYERS], off_bq[N_LAYERS];
    int off_wk[N_LAYERS], off_bk[N_LAYERS];
    int off_wv[N_LAYERS], off_bv[N_LAYERS];
    int off_wo[N_LAYERS], off_bo[N_LAYERS];
    int off_ln2_g[N_LAYERS], off_ln2_b[N_LAYERS];
    int off_w1[N_LAYERS], off_b1[N_LAYERS];
    int off_w2[N_LAYERS], off_b2[N_LAYERS];
    int off_lnf_g, off_lnf_b;
    int off_wout, off_bout;

    /* Fixed sinusoidal positional encodings (0 learned pos params -> fair OOD!) */
    double pe[MAX_SEQ][D_MODEL];

    /* Forward activation cache */
    int seq_len;
    int tokens[MAX_SEQ];
    double x_in[N_LAYERS + 1][MAX_SEQ][D_MODEL];
    double ln1_mean[N_LAYERS][MAX_SEQ], ln1_rstd[N_LAYERS][MAX_SEQ];
    double ln1_out[N_LAYERS][MAX_SEQ][D_MODEL];
    double q[N_LAYERS][MAX_SEQ][D_MODEL];
    double k[N_LAYERS][MAX_SEQ][D_MODEL];
    double val[N_LAYERS][MAX_SEQ][D_MODEL];
    double att[N_LAYERS][N_HEADS][MAX_SEQ][MAX_SEQ];
    double ctx[N_LAYERS][MAX_SEQ][D_MODEL];
    double x_mid[N_LAYERS][MAX_SEQ][D_MODEL];
    double ln2_mean[N_LAYERS][MAX_SEQ], ln2_rstd[N_LAYERS][MAX_SEQ];
    double ln2_out[N_LAYERS][MAX_SEQ][D_MODEL];
    double ff_pre[N_LAYERS][MAX_SEQ][D_FF];
    double ff_act[N_LAYERS][MAX_SEQ][D_FF];
    double lnf_mean[MAX_SEQ], lnf_rstd[MAX_SEQ];
    double lnf_out[MAX_SEQ][D_MODEL];
    double logits[MAX_SEQ][256];
} TinyGPT;

static double rand_uniform(uint64_t *rng) {
    return (double)(rng_next(rng) >> 11) * (1.0 / 9007199254740992.0);
}

static double rand_norm(uint64_t *rng) {
    double u1 = rand_uniform(rng);
    double u2 = rand_uniform(rng);
    if (u1 < 1e-12) u1 = 1e-12;
    return sqrt(-2.0 * log(u1)) * cos(6.28318530717958647692 * u2);
}

static void gpt_init(TinyGPT *g, int v_out, uint64_t seed) {
    memset(g, 0, sizeof(TinyGPT));
    g->v_out = v_out;
    g->v_in = v_out + 2; /* + SEP, SEP2 */
    int off = 0;
    #define ALLOC_P(field, cnt) do { (field) = off; off += (cnt); } while (0)
    ALLOC_P(g->off_tok, g->v_in * D_MODEL);
    for (int l = 0; l < N_LAYERS; l++) {
        ALLOC_P(g->off_ln1_g[l], D_MODEL);
        ALLOC_P(g->off_ln1_b[l], D_MODEL);
        ALLOC_P(g->off_wq[l], D_MODEL * D_MODEL); ALLOC_P(g->off_bq[l], D_MODEL);
        ALLOC_P(g->off_wk[l], D_MODEL * D_MODEL); ALLOC_P(g->off_bk[l], D_MODEL);
        ALLOC_P(g->off_wv[l], D_MODEL * D_MODEL); ALLOC_P(g->off_bv[l], D_MODEL);
        ALLOC_P(g->off_wo[l], D_MODEL * D_MODEL); ALLOC_P(g->off_bo[l], D_MODEL);
        ALLOC_P(g->off_ln2_g[l], D_MODEL);
        ALLOC_P(g->off_ln2_b[l], D_MODEL);
        ALLOC_P(g->off_w1[l], D_MODEL * D_FF);    ALLOC_P(g->off_b1[l], D_FF);
        ALLOC_P(g->off_w2[l], D_FF * D_MODEL);    ALLOC_P(g->off_b2[l], D_MODEL);
    }
    ALLOC_P(g->off_lnf_g, D_MODEL);
    ALLOC_P(g->off_lnf_b, D_MODEL);
    ALLOC_P(g->off_wout, D_MODEL * g->v_out);
    ALLOC_P(g->off_bout, g->v_out);
    #undef ALLOC_P

    g->n_params = off;
    g->p = (double *)calloc((size_t)off, sizeof(double));
    g->g = (double *)calloc((size_t)off, sizeof(double));
    g->m = (double *)calloc((size_t)off, sizeof(double));
    g->v = (double *)calloc((size_t)off, sizeof(double));

    uint64_t rng = seed ? seed : 0x123456789ABCDEFULL;
    double s_emb = 0.25;
    for (int i = 0; i < g->v_in * D_MODEL; i++) g->p[g->off_tok + i] = rand_norm(&rng) * s_emb;
    double s_d = 1.0 / sqrt((double)D_MODEL);
    double s_ff = 1.0 / sqrt((double)D_FF);
    for (int l = 0; l < N_LAYERS; l++) {
        for (int i = 0; i < D_MODEL; i++) {
            g->p[g->off_ln1_g[l] + i] = 1.0;
            g->p[g->off_ln2_g[l] + i] = 1.0;
        }
        for (int i = 0; i < D_MODEL * D_MODEL; i++) {
            g->p[g->off_wq[l] + i] = rand_norm(&rng) * s_d;
            g->p[g->off_wk[l] + i] = rand_norm(&rng) * s_d;
            g->p[g->off_wv[l] + i] = rand_norm(&rng) * s_d;
            g->p[g->off_wo[l] + i] = rand_norm(&rng) * s_d * 0.5;
        }
        for (int i = 0; i < D_MODEL * D_FF; i++) g->p[g->off_w1[l] + i] = rand_norm(&rng) * s_d;
        for (int i = 0; i < D_FF * D_MODEL; i++) g->p[g->off_w2[l] + i] = rand_norm(&rng) * s_ff * 0.5;
    }
    for (int i = 0; i < D_MODEL; i++) g->p[g->off_lnf_g + i] = 1.0;
    for (int i = 0; i < D_MODEL * g->v_out; i++) g->p[g->off_wout + i] = rand_norm(&rng) * s_d;

    /* Sinusoidal positional encodings */
    for (int pos = 0; pos < MAX_SEQ; pos++) {
        for (int i = 0; i < D_MODEL; i += 2) {
            double ang = (double)pos / pow(1000.0, (double)i / (double)D_MODEL);
            g->pe[pos][i] = sin(ang) * 0.25;
            g->pe[pos][i + 1] = cos(ang) * 0.25;
        }
    }
}

static void gpt_free(TinyGPT *g) {
    free(g->p); free(g->g); free(g->m); free(g->v);
}

static void layernorm_fwd(const double *x, const double *gam, const double *bet,
                          double *y, double *mean_out, double *rstd_out) {
    double mu = 0.0;
    for (int i = 0; i < D_MODEL; i++) mu += x[i];
    mu /= (double)D_MODEL;
    double var = 0.0;
    for (int i = 0; i < D_MODEL; i++) { double d = x[i] - mu; var += d * d; }
    var /= (double)D_MODEL;
    double rstd = 1.0 / sqrt(var + 1e-5);
    *mean_out = mu;
    *rstd_out = rstd;
    for (int i = 0; i < D_MODEL; i++) y[i] = ((x[i] - mu) * rstd) * gam[i] + bet[i];
}

static void layernorm_bwd(const double *x, const double *gam, double mu, double rstd,
                          const double *dy, double *dx, double *dgam, double *dbet) {
    double dnorm[D_MODEL];
    double sum1 = 0.0, sum2 = 0.0;
    for (int i = 0; i < D_MODEL; i++) {
        double xhat = (x[i] - mu) * rstd;
        dgam[i] += dy[i] * xhat;
        dbet[i] += dy[i];
        dnorm[i] = dy[i] * gam[i];
        sum1 += dnorm[i];
        sum2 += dnorm[i] * xhat;
    }
    double inv_d = 1.0 / (double)D_MODEL;
    for (int i = 0; i < D_MODEL; i++) {
        double xhat = (x[i] - mu) * rstd;
        dx[i] += rstd * (dnorm[i] - inv_d * sum1 - inv_d * xhat * sum2);
    }
}

static void linear_fwd(const double *x, const double *W, const double *b, double *y, int in_d, int out_d) {
    for (int o = 0; o < out_d; o++) {
        double acc = b[o];
        const double *wrow = W + o * in_d;
        for (int i = 0; i < in_d; i++) acc += x[i] * wrow[i];
        y[o] = acc;
    }
}

static void linear_bwd(const double *x, const double *W, const double *dy,
                       double *dx, double *dW, double *db, int in_d, int out_d) {
    for (int o = 0; o < out_d; o++) {
        double dyo = dy[o];
        db[o] += dyo;
        const double *wrow = W + o * in_d;
        double *dwrow = dW + o * in_d;
        for (int i = 0; i < in_d; i++) {
            dwrow[i] += dyo * x[i];
            dx[i] += dyo * wrow[i];
        }
    }
}

static void gpt_forward(TinyGPT *g, const int *tokens, int T) {
    g->seq_len = T;
    for (int t = 0; t < T; t++) {
        g->tokens[t] = tokens[t];
        const double *emb = g->p + g->off_tok + tokens[t] * D_MODEL;
        for (int d = 0; d < D_MODEL; d++) g->x_in[0][t][d] = emb[d] + g->pe[t][d];
    }

    double inv_sqrt_hd = 1.0 / sqrt((double)HEAD_DIM);
    for (int l = 0; l < N_LAYERS; l++) {
        const double *ln1g = g->p + g->off_ln1_g[l], *ln1b = g->p + g->off_ln1_b[l];
        const double *wq = g->p + g->off_wq[l], *bq = g->p + g->off_bq[l];
        const double *wk = g->p + g->off_wk[l], *bk = g->p + g->off_bk[l];
        const double *wv = g->p + g->off_wv[l], *bv = g->p + g->off_bv[l];
        const double *wo = g->p + g->off_wo[l], *bo = g->p + g->off_bo[l];

        for (int t = 0; t < T; t++) {
            layernorm_fwd(g->x_in[l][t], ln1g, ln1b, g->ln1_out[l][t], &g->ln1_mean[l][t], &g->ln1_rstd[l][t]);
            linear_fwd(g->ln1_out[l][t], wq, bq, g->q[l][t], D_MODEL, D_MODEL);
            linear_fwd(g->ln1_out[l][t], wk, bk, g->k[l][t], D_MODEL, D_MODEL);
            linear_fwd(g->ln1_out[l][t], wv, bv, g->val[l][t], D_MODEL, D_MODEL);
        }

        for (int t = 0; t < T; t++) {
            memset(g->ctx[l][t], 0, D_MODEL * sizeof(double));
            for (int h = 0; h < N_HEADS; h++) {
                int h0 = h * HEAD_DIM;
                double scores[MAX_SEQ];
                double mx = -1e30;
                for (int j = 0; j <= t; j++) {
                    double dot = 0.0;
                    for (int d = 0; d < HEAD_DIM; d++) dot += g->q[l][t][h0 + d] * g->k[l][j][h0 + d];
                    scores[j] = dot * inv_sqrt_hd;
                    if (scores[j] > mx) mx = scores[j];
                }
                double sum = 0.0;
                for (int j = 0; j <= t; j++) { scores[j] = exp(scores[j] - mx); sum += scores[j]; }
                double inv_s = 1.0 / sum;
                for (int j = 0; j <= t; j++) {
                    double a = scores[j] * inv_s;
                    g->att[l][h][t][j] = a;
                    for (int d = 0; d < HEAD_DIM; d++) g->ctx[l][t][h0 + d] += a * g->val[l][j][h0 + d];
                }
            }
            double ao[D_MODEL];
            linear_fwd(g->ctx[l][t], wo, bo, ao, D_MODEL, D_MODEL);
            for (int d = 0; d < D_MODEL; d++) g->x_mid[l][t][d] = g->x_in[l][t][d] + ao[d];
        }

        const double *ln2g = g->p + g->off_ln2_g[l], *ln2b = g->p + g->off_ln2_b[l];
        const double *w1 = g->p + g->off_w1[l], *b1 = g->p + g->off_b1[l];
        const double *w2 = g->p + g->off_w2[l], *b2 = g->p + g->off_b2[l];
        for (int t = 0; t < T; t++) {
            layernorm_fwd(g->x_mid[l][t], ln2g, ln2b, g->ln2_out[l][t], &g->ln2_mean[l][t], &g->ln2_rstd[l][t]);
            linear_fwd(g->ln2_out[l][t], w1, b1, g->ff_pre[l][t], D_MODEL, D_FF);
            for (int f = 0; f < D_FF; f++) g->ff_act[l][t][f] = silu(g->ff_pre[l][t][f]);
            double mo[D_MODEL];
            linear_fwd(g->ff_act[l][t], w2, b2, mo, D_FF, D_MODEL);
            for (int d = 0; d < D_MODEL; d++) g->x_in[l + 1][t][d] = g->x_mid[l][t][d] + mo[d];
        }
    }

    const double *lnfg = g->p + g->off_lnf_g, *lnfb = g->p + g->off_lnf_b;
    const double *wout = g->p + g->off_wout, *bout = g->p + g->off_bout;
    for (int t = 0; t < T; t++) {
        layernorm_fwd(g->x_in[N_LAYERS][t], lnfg, lnfb, g->lnf_out[t], &g->lnf_mean[t], &g->lnf_rstd[t]);
        linear_fwd(g->lnf_out[t], wout, bout, g->logits[t], D_MODEL, g->v_out);
    }
}

/* Compute cross-entropy loss (nats) on target positions [t_start .. T-1], and backpropagate into g->g */
static double gpt_loss_and_backward(TinyGPT *g, int t_start, const int *targets, int do_backward) {
    int T = g->seq_len;
    int n_pos = T - t_start;
    if (n_pos <= 0) return 0.0;
    double scale = 1.0 / (double)n_pos;
    double loss = 0.0;

    double dx_top[MAX_SEQ][D_MODEL];
    memset(dx_top, 0, sizeof(dx_top));

    for (int t = t_start; t < T; t++) {
        int tgt = targets[t - t_start];
        double mx = -1e30;
        for (int v = 0; v < g->v_out; v++) if (g->logits[t][v] > mx) mx = g->logits[t][v];
        double sum = 0.0;
        double probs[256];
        for (int v = 0; v < g->v_out; v++) { probs[v] = exp(g->logits[t][v] - mx); sum += probs[v]; }
        for (int v = 0; v < g->v_out; v++) probs[v] /= sum;
        double p_tgt = probs[tgt] > 1e-15 ? probs[tgt] : 1e-15;
        loss += -log(p_tgt) * scale;

        if (do_backward) {
            double dlog[256];
            for (int v = 0; v < g->v_out; v++) dlog[v] = (probs[v] - (v == tgt ? 1.0 : 0.0)) * scale;
            double dlnf[D_MODEL];
            memset(dlnf, 0, sizeof(dlnf));
            linear_bwd(g->lnf_out[t], g->p + g->off_wout, dlog, dlnf,
                       g->g + g->off_wout, g->g + g->off_bout, D_MODEL, g->v_out);
            layernorm_bwd(g->x_in[N_LAYERS][t], g->p + g->off_lnf_g, g->lnf_mean[t], g->lnf_rstd[t],
                          dlnf, dx_top[t], g->g + g->off_lnf_g, g->g + g->off_lnf_b);
        }
    }

    if (!do_backward) return loss;

    double inv_sqrt_hd = 1.0 / sqrt((double)HEAD_DIM);
    for (int l = N_LAYERS - 1; l >= 0; l--) {
        double dx_mid[MAX_SEQ][D_MODEL];
        memcpy(dx_mid, dx_top, (size_t)T * sizeof(dx_top[0]));

        /* MLP backward */
        for (int t = 0; t < T; t++) {
            double dff_act[D_FF]; memset(dff_act, 0, sizeof(dff_act));
            linear_bwd(g->ff_act[l][t], g->p + g->off_w2[l], dx_top[t], dff_act,
                       g->g + g->off_w2[l], g->g + g->off_b2[l], D_FF, D_MODEL);
            double dff_pre[D_FF];
            for (int f = 0; f < D_FF; f++) dff_pre[f] = dff_act[f] * dsilu(g->ff_pre[l][t][f]);
            double dln2[D_MODEL]; memset(dln2, 0, sizeof(dln2));
            linear_bwd(g->ln2_out[l][t], g->p + g->off_w1[l], dff_pre, dln2,
                       g->g + g->off_w1[l], g->g + g->off_b1[l], D_MODEL, D_FF);
            layernorm_bwd(g->x_mid[l][t], g->p + g->off_ln2_g[l], g->ln2_mean[l][t], g->ln2_rstd[l][t],
                          dln2, dx_mid[t], g->g + g->off_ln2_g[l], g->g + g->off_ln2_b[l]);
        }

        /* Attention backward */
        double dq[MAX_SEQ][D_MODEL], dk[MAX_SEQ][D_MODEL], dv[MAX_SEQ][D_MODEL];
        memset(dq, 0, (size_t)T * sizeof(dq[0]));
        memset(dk, 0, (size_t)T * sizeof(dk[0]));
        memset(dv, 0, (size_t)T * sizeof(dv[0]));

        for (int t = 0; t < T; t++) {
            double dctx[D_MODEL]; memset(dctx, 0, sizeof(dctx));
            linear_bwd(g->ctx[l][t], g->p + g->off_wo[l], dx_mid[t], dctx,
                       g->g + g->off_wo[l], g->g + g->off_bo[l], D_MODEL, D_MODEL);
            for (int h = 0; h < N_HEADS; h++) {
                int h0 = h * HEAD_DIM;
                double datt[MAX_SEQ];
                double dot_da = 0.0;
                for (int j = 0; j <= t; j++) {
                    double da = 0.0;
                    double a = g->att[l][h][t][j];
                    for (int d = 0; d < HEAD_DIM; d++) {
                        da += dctx[h0 + d] * g->val[l][j][h0 + d];
                        dv[j][h0 + d] += a * dctx[h0 + d];
                    }
                    datt[j] = da;
                    dot_da += da * a;
                }
                for (int j = 0; j <= t; j++) {
                    double dscore = g->att[l][h][t][j] * (datt[j] - dot_da) * inv_sqrt_hd;
                    for (int d = 0; d < HEAD_DIM; d++) {
                        dq[t][h0 + d] += dscore * g->k[l][j][h0 + d];
                        dk[j][h0 + d] += dscore * g->q[l][t][h0 + d];
                    }
                }
            }
        }

        double dx_prev[MAX_SEQ][D_MODEL];
        memcpy(dx_prev, dx_mid, (size_t)T * sizeof(dx_mid[0]));
        for (int t = 0; t < T; t++) {
            double dln1[D_MODEL]; memset(dln1, 0, sizeof(dln1));
            linear_bwd(g->ln1_out[l][t], g->p + g->off_wq[l], dq[t], dln1,
                       g->g + g->off_wq[l], g->g + g->off_bq[l], D_MODEL, D_MODEL);
            linear_bwd(g->ln1_out[l][t], g->p + g->off_wk[l], dk[t], dln1,
                       g->g + g->off_wk[l], g->g + g->off_bk[l], D_MODEL, D_MODEL);
            linear_bwd(g->ln1_out[l][t], g->p + g->off_wv[l], dv[t], dln1,
                       g->g + g->off_wv[l], g->g + g->off_bv[l], D_MODEL, D_MODEL);
            layernorm_bwd(g->x_in[l][t], g->p + g->off_ln1_g[l], g->ln1_mean[l][t], g->ln1_rstd[l][t],
                          dln1, dx_prev[t], g->g + g->off_ln1_g[l], g->g + g->off_ln1_b[l]);
        }
        memcpy(dx_top, dx_prev, (size_t)T * sizeof(dx_prev[0]));
    }

    for (int t = 0; t < T; t++) {
        double *demb = g->g + g->off_tok + g->tokens[t] * D_MODEL;
        for (int d = 0; d < D_MODEL; d++) demb[d] += dx_top[t][d];
    }
    return loss;
}

static void gpt_adam_step(TinyGPT *g, double lr, double grad_scale, double wd) {
    g->step++;
    double b1 = 0.9, b2 = 0.999, eps = 1e-8;
    double bc1 = 1.0 - pow(b1, (double)g->step);
    double bc2 = 1.0 - pow(b2, (double)g->step);
    for (int i = 0; i < g->n_params; i++) {
        double gr = g->g[i] * grad_scale;
        if (gr > 5.0) gr = 5.0;
        if (gr < -5.0) gr = -5.0;
        g->m[i] = b1 * g->m[i] + (1.0 - b1) * gr;
        g->v[i] = b2 * g->v[i] + (1.0 - b2) * gr * gr;
        double mhat = g->m[i] / bc1;
        double vhat = g->v[i] / bc2;
        g->p[i] -= lr * (mhat / (sqrt(vhat) + eps) + wd * g->p[i]);
        g->g[i] = 0.0;
    }
}

/* Numerical finite-difference gradient check */
static int run_grad_check(void) {
    TinyGPT g;
    gpt_init(&g, 4, 42);
    int toks[6] = {0, 1, 2, 4, 1, 3};
    int tgts[3] = {1, 3, 2};
    memset(g.g, 0, (size_t)g.n_params * sizeof(double));
    gpt_forward(&g, toks, 6);
    gpt_loss_and_backward(&g, 3, tgts, 1);

    uint64_t rng = 99991ULL;
    double max_rel = 0.0, max_abs = 0.0;
    double eps = 1e-5;
    for (int k = 0; k < 48; k++) {
        int idx = (int)(rng_next(&rng) % (uint64_t)g.n_params);
        double orig = g.p[idx];
        double ana = g.g[idx];
        g.p[idx] = orig + eps;
        gpt_forward(&g, toks, 6);
        double lp = gpt_loss_and_backward(&g, 3, tgts, 0);
        g.p[idx] = orig - eps;
        gpt_forward(&g, toks, 6);
        double lm = gpt_loss_and_backward(&g, 3, tgts, 0);
        g.p[idx] = orig;
        double num = (lp - lm) / (2.0 * eps);
        double diff = fabs(ana - num);
        if (diff > max_abs) max_abs = diff;
        if (fabs(ana) + fabs(num) > 1e-5) {
            double rel = diff / (fabs(ana) + fabs(num));
            if (rel > max_rel) max_rel = rel;
        }
    }
    gpt_free(&g);
    int ok = (max_abs < 1e-6 && max_rel < 1e-5);
    printf("TinyGPT finite-difference grad check (48 random params): max_abs=%.3e max_rel=%.3e [%s]\n",
           max_abs, max_rel, ok ? "PASS" : "FAIL");
    return ok ? 0 : 1;
}

static int build_example_seq(const Task *t, const Example *ex, int *seq, int *tgts, int *t_start, int *n_tgt) {
    int sep = t->vocab_size;
    int sep2 = t->vocab_size + 1;
    int pos = 0;
    for (int i = 0; i < ex->x.len; i++) {
        int v = (int)(ex->x.data[i] + t->val_offset);
        if (v < 0) v = 0;
        if (v >= t->vocab_size) v = t->vocab_size - 1;
        seq[pos++] = v;
    }
    if (t->arity == 2) {
        seq[pos++] = sep2;
        for (int i = 0; i < ex->y.len; i++) {
            int v = (int)(ex->y.data[i] + t->val_offset);
            if (v < 0) v = 0;
            if (v >= t->vocab_size) v = t->vocab_size - 1;
            seq[pos++] = v;
        }
    }
    if (t->id == 16 || t->id == 17) {
        /* Pure causal next-token LM format: [x_0..x_{L-1}] -> predict next token at L-1 (no dummy SEP!) */
        *t_start = pos - 1;
        int v = (int)(ex->out.i + t->val_offset);
        if (v < 0) v = 0;
        if (v >= t->vocab_size) v = t->vocab_size - 1;
        tgts[0] = v;
        *n_tgt = 1;
        return pos;
    }
    seq[pos++] = sep;
    *t_start = pos - 1;
    if (t->out_type == TY_INT) {
        int v = (int)(ex->out.i + t->val_offset);
        if (v < 0) v = 0;
        if (v >= t->vocab_size) v = t->vocab_size - 1;
        tgts[0] = v;
        *n_tgt = 1;
        return pos;
    } else {
        int m = ex->out.l.len;
        for (int i = 0; i < m; i++) {
            int v = (int)(ex->out.l.data[i] + t->val_offset);
            if (v < 0) v = 0;
            if (v >= t->vocab_size) v = t->vocab_size - 1;
            tgts[i] = v;
            if (i + 1 < m && pos < MAX_SEQ) seq[pos++] = v;
        }
        *n_tgt = m;
        return pos;
    }
}

typedef struct {
    int n_params;
    double param_bits_int8;
    double param_bits_fp32;
    double train_ms;
    double train_acc;
    double id_acc;
    double ood_acc;
    double id_ce_bpt;
    double ood_ce_bpt;
    int ood_tokens;
    double total_mdl_ood_int8;
    double mdl_bpt_ood_int8;
} GptResult;

static void eval_split(TinyGPT *g, const Task *t, const Example *arr, int count,
                       double *acc_out, double *ce_bpt_out, int *tot_toks_out) {
    int seq[MAX_SEQ], tgts[MAX_SEQ];
    int exact = 0;
    double sum_nll_bits = 0.0;
    int tot_toks = 0;
    double inv_ln2 = 1.0 / log(2.0);

    for (int i = 0; i < count; i++) {
        int t_start = 0, n_tgt = 0;
        int T = build_example_seq(t, &arr[i], seq, tgts, &t_start, &n_tgt);
        /* Teacher-forced NLL for exact cross-entropy bits/token */
        gpt_forward(g, seq, T);
        double nll_nats = gpt_loss_and_backward(g, t_start, tgts, 0);
        sum_nll_bits += nll_nats * inv_ln2 * (double)n_tgt;
        tot_toks += n_tgt;

        /* Genuine autoregressive greedy decoding for exact-match accuracy */
        if (t->out_type == TY_INT) {
            int pred = 0;
            for (int v = 1; v < g->v_out; v++) if (g->logits[t_start][v] > g->logits[t_start][pred]) pred = v;
            if (pred == tgts[0]) exact++;
        } else {
            int gen_seq[MAX_SEQ];
            int pref_len = t_start + 1;
            memcpy(gen_seq, seq, (size_t)pref_len * sizeof(int));
            int all_ok = 1;
            for (int k = 0; k < n_tgt; k++) {
                int cur_len = pref_len + k;
                gpt_forward(g, gen_seq, cur_len);
                int pred = 0;
                for (int v = 1; v < g->v_out; v++) if (g->logits[cur_len - 1][v] > g->logits[cur_len - 1][pred]) pred = v;
                if (pred != tgts[k]) all_ok = 0;
                if (cur_len < MAX_SEQ) gen_seq[cur_len] = pred;
            }
            if (all_ok) exact++;
        }
    }
    *acc_out = (double)exact / (double)count;
    *ce_bpt_out = tot_toks > 0 ? sum_nll_bits / (double)tot_toks : 0.0;
    *tot_toks_out = tot_toks;
}

static void train_and_eval_task(const Task *t, GptResult *res) {
    double t0 = now_ms();
    TinyGPT g;
    gpt_init(&g, t->vocab_size, 0xA5A5A5A5ULL ^ (uint64_t)(t->id + 1) * 1337ULL);

    int epochs = t->is_stochastic ? 25 : 220;
    int batch_sz = t->is_stochastic ? 32 : 8;
    double wd = t->is_stochastic ? 0.06 : 1e-4;
    double lr_max = t->is_stochastic ? 0.008 : 0.012;
    int order[MAX_EXAMPLES];
    for (int i = 0; i < t->n_train; i++) order[i] = i;
    uint64_t shuf = 0x517CC1B727220A95ULL + (uint64_t)t->id;

    int seq[MAX_SEQ], tgts[MAX_SEQ];
    for (int ep = 0; ep < epochs; ep++) {
        for (int i = t->n_train - 1; i > 0; i--) {
            int j = (int)(rng_next(&shuf) % (uint64_t)(i + 1));
            int tmp = order[i]; order[i] = order[j]; order[j] = tmp;
        }
        double lr = lr_max * (0.5 * (1.0 + cos(3.14159265358979 * (double)ep / (double)epochs))) + 0.0003;
        int cur = 0;
        while (cur < t->n_train) {
            int end = cur + batch_sz;
            if (end > t->n_train) end = t->n_train;
            for (int k = cur; k < end; k++) {
                int t_start = 0, n_tgt = 0;
                const Example *ex = &t->train[order[k]];
                if (t->is_stochastic) {
                    /* Standard causal LM loss over all next-token transitions [0..L-1] -> [x_1..x_{L-1}, y] */
                    int T = build_example_seq(t, ex, seq, tgts, &t_start, &n_tgt);
                    int lm_tgts[MAX_SEQ];
                    for (int p = 0; p < T - 1; p++) lm_tgts[p] = seq[p + 1];
                    lm_tgts[T - 1] = tgts[0];
                    gpt_forward(&g, seq, T);
                    gpt_loss_and_backward(&g, 0, lm_tgts, 1);
                } else {
                    int T = build_example_seq(t, ex, seq, tgts, &t_start, &n_tgt);
                    gpt_forward(&g, seq, T);
                    gpt_loss_and_backward(&g, t_start, tgts, 1);
                }
            }
            gpt_adam_step(&g, lr, 1.0 / (double)(end - cur), wd);
            cur = end;
        }
    }

    res->n_params = g.n_params;
    res->param_bits_int8 = (double)g.n_params * 8.0;
    res->param_bits_fp32 = (double)g.n_params * 32.0;
    res->train_ms = now_ms() - t0;

    double tr_ce = 0.0; int tr_toks = 0, id_toks = 0;
    eval_split(&g, t, t->train, t->n_train, &res->train_acc, &tr_ce, &tr_toks);
    eval_split(&g, t, t->test_id, t->n_test_id, &res->id_acc, &res->id_ce_bpt, &id_toks);
    eval_split(&g, t, t->test_ood, t->n_test_ood, &res->ood_acc, &res->ood_ce_bpt, &res->ood_tokens);

    res->total_mdl_ood_int8 = res->param_bits_int8 + (double)res->ood_tokens * res->ood_ce_bpt;
    res->mdl_bpt_ood_int8 = res->total_mdl_ood_int8 / (double)res->ood_tokens;
    gpt_free(&g);
}

int main(int argc, char **argv) {
    const char *json_path = NULL;
    int do_gc = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) json_path = argv[++i];
        if (strcmp(argv[i], "--grad-check") == 0) do_gc = 1;
    }

    if (do_gc) {
        if (run_grad_check() != 0) return 1;
        if (!json_path) return 0;
    }

    Task *tasks = (Task *)calloc(NUM_TASKS, sizeof(Task));
    if (!tasks) return 1;
    init_all_tasks(tasks);

    GptResult results[NUM_TASKS];
    memset(results, 0, sizeof(results));
    double t0 = now_ms();

    printf("=== Tiny Neural GPT Baseline (L=%d, H=%d, d=%d, ff=%d, AdamW, Sinusoidal PE) ===\n",
           N_LAYERS, N_HEADS, D_MODEL, D_FF);
    for (int i = 0; i < NUM_TASKS; i++) {
        train_and_eval_task(&tasks[i], &results[i]);
        printf("T%d #%02d %-21s params=%5d Tr=%5.1f%% ID=%5.1f%% OOD=%5.1f%% CE_OOD=%.3f MDL_INT8=%7.0f t=%5.0fms\n",
               tasks[i].tier, i + 1, tasks[i].name, results[i].n_params,
               100.0 * results[i].train_acc, 100.0 * results[i].id_acc, 100.0 * results[i].ood_acc,
               results[i].ood_ce_bpt, results[i].total_mdl_ood_int8, results[i].train_ms);
        fflush(stdout);
    }
    printf("Total TinyGPT runtime: %.1f ms\n", now_ms() - t0);

    if (json_path) {
        FILE *f = fopen(json_path, "w");
        if (!f) { perror("fopen json"); return 1; }
        fprintf(f, "{\n  \"arch\": \"L=%d,H=%d,d=%d,ff=%d\",\n  \"tasks\": [\n", N_LAYERS, N_HEADS, D_MODEL, D_FF);
        for (int i = 0; i < NUM_TASKS; i++) {
            fprintf(f, "    {\"id\": %d, \"name\": \"%s\", \"n_params\": %d, \"param_bits_int8\": %.1f, \"param_bits_fp32\": %.1f, \"train_ms\": %.2f, \"train_acc\": %.6f, \"id_acc\": %.6f, \"ood_acc\": %.6f, \"id_ce_bpt\": %.6f, \"ood_ce_bpt\": %.6f, \"ood_tokens\": %d, \"total_mdl_ood_int8\": %.2f, \"mdl_bpt_ood_int8\": %.6f}%s\n",
                    i + 1, tasks[i].name, results[i].n_params, results[i].param_bits_int8, results[i].param_bits_fp32,
                    results[i].train_ms, results[i].train_acc, results[i].id_acc, results[i].ood_acc,
                    results[i].id_ce_bpt, results[i].ood_ce_bpt, results[i].ood_tokens,
                    results[i].total_mdl_ood_int8, results[i].mdl_bpt_ood_int8,
                    i + 1 < NUM_TASKS ? "," : "");
        }
        fprintf(f, "  ]\n}\n");
        fclose(f);
    }

    free(tasks);
    return 0;
}
