/* Loop-free alternates of one router, computed by two procedures, in plain C99, for timing.
 *
 *   rfc_run     RFC 5286 / 7490 / 8102 as written: one SPF per neighbour and one per PQ node
 *               (cap > 0: at most `cap` PQ nodes, the default subset rule of RFC 8102, Section 2.3.4)
 *   slack_run   the slack pipeline: one SPF, one grouped sweep, one truncated search per failure class
 *
 * This is a line-by-line port of code/lfa_reference.py (same output, same tie-breaks, same count of arc
 * scans).  code/bench_c.py compiles it, compares its output with the Python code router by router, and
 * runs the timings.  Undirected connected graphs, positive integer costs, distances below 2^30.
 *
 *   lfa_bench digest GRAPH            one line per router: digests and arc scans of the three runs
 *   lfa_bench time GRAPH STEP         time routers 0, STEP, 2*STEP, ...; one summary line
 * GRAPH: first line "n m", then m lines "u v cost".
 */
#define _POSIX_C_SOURCE 200809L
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

typedef struct { int n, m; int *off, *to, *w; } Graph;
typedef struct { long long scans; int spf, searches; } Stats;

static void *grow(void *p, size_t *cap, size_t need, size_t size) {
    if (need <= *cap) return p;
    size_t c = *cap ? *cap : 256;
    while (c < need) c *= 2;
    p = realloc(p, c * size);
    if (!p) { fprintf(stderr, "out of memory\n"); exit(2); }
    memset((char *)p + *cap * size, 0, (c - *cap) * size);      /* new memory is zero (epoch stamps rely on it) */
    *cap = c;
    return p;
}

/* ------------------------------------------------------------------ heaps */
typedef struct { int key, v; } H2;
typedef struct { H2 *a; size_t cap; int n; } Heap2;
typedef struct { int a, b, v; } H3;
typedef struct { H3 *a; size_t cap; int n; } Heap3;

static inline void h2_push(Heap2 *h, int key, int v) {
    h->a = grow(h->a, &h->cap, (size_t)h->n + 1, sizeof(H2));
    H2 *a = h->a; int i = h->n++;
    while (i > 0) { int p = (i - 1) >> 1; if (a[p].key <= key) break; a[i] = a[p]; i = p; }
    a[i].key = key; a[i].v = v;
}
static inline H2 h2_pop(Heap2 *h) {
    H2 *a = h->a; H2 top = a[0], last = a[--h->n]; int n = h->n, i = 0;
    for (;;) {
        int c = 2 * i + 1;
        if (c >= n) break;
        if (c + 1 < n && a[c + 1].key < a[c].key) c++;
        if (a[c].key >= last.key) break;
        a[i] = a[c]; i = c;
    }
    if (n) a[i] = last;
    return top;
}
static inline int h3_less(H3 x, H3 y) {
    if (x.a != y.a) return x.a < y.a;
    if (x.b != y.b) return x.b < y.b;
    return x.v < y.v;
}
static inline void h3_push(Heap3 *h, int ka, int kb, int v) {
    h->a = grow(h->a, &h->cap, (size_t)h->n + 1, sizeof(H3));
    H3 *a = h->a, x = { ka, kb, v }; int i = h->n++;
    while (i > 0) { int p = (i - 1) >> 1; if (!h3_less(x, a[p])) break; a[i] = a[p]; i = p; }
    a[i] = x;
}
static inline H3 h3_pop(Heap3 *h) {
    H3 *a = h->a; H3 top = a[0], last = a[--h->n]; int n = h->n, i = 0;
    for (;;) {
        int c = 2 * i + 1;
        if (c >= n) break;
        if (c + 1 < n && h3_less(a[c + 1], a[c])) c++;
        if (!h3_less(a[c], last)) break;
        a[i] = a[c]; i = c;
    }
    if (n) a[i] = last;
    return top;
}

/* ------------------------------------------------------------------ output of one router */
typedef struct {
    int k, nw, npairs;
    int *nbr;                      /* neighbours of S, ascending */
    int *nhoff, *nh;               /* primary next hops of D: indices into nbr, ascending */
    int *lfa_v, *lfa_w, *np_v, *np_w, *rm_v, *rm_w;     /* per pair; w = -1 none, -2 not applicable */
    uint64_t *pql, *pqn;           /* k bitsets of n bits: PQ sets for link and node protection */
    size_t c_nbr, c_nhoff, c_nh, c_pair[6], c_pql, c_pqn;
} Out;

static void out_pairs(Out *o, int npairs) {
    int **arr[6] = { &o->lfa_v, &o->lfa_w, &o->np_v, &o->np_w, &o->rm_v, &o->rm_w };
    for (int i = 0; i < 6; i++) *arr[i] = grow(*arr[i], &o->c_pair[i], (size_t)npairs + 1, sizeof(int));
    o->npairs = npairs;
}
static void out_sets(Out *o, int n) {
    o->nw = (n + 63) / 64;
    size_t need = (size_t)o->k * o->nw;
    o->pql = grow(o->pql, &o->c_pql, need + 1, sizeof(uint64_t));
    o->pqn = grow(o->pqn, &o->c_pqn, need + 1, sizeof(uint64_t));
    memset(o->pql, 0, need * sizeof(uint64_t));
    memset(o->pqn, 0, need * sizeof(uint64_t));
}
static inline void setbit(uint64_t *b, int i) { b[i >> 6] |= 1ULL << (i & 63); }
static inline int getbit(const uint64_t *b, int i) { return (int)(b[i >> 6] >> (i & 63) & 1); }

static inline uint64_t fold(uint64_t h, long long x) { return (h ^ (uint64_t)x) * 1099511628211ULL; }
static uint64_t digest(const Out *o, int n) {
    uint64_t h = 1469598103934665603ULL;
    for (int e = 0; e < o->k; e++) {
        h = fold(h, o->nbr[e]);
        for (int t = 0; t < 2; t++) {
            const uint64_t *b = (t ? o->pqn : o->pql) + (size_t)e * o->nw;
            int cnt = 0;
            for (int y = 0; y < n; y++) cnt += getbit(b, y);
            h = fold(h, cnt);
            for (int y = 0; y < n; y++) if (getbit(b, y)) h = fold(h, y);
        }
    }
    for (int d = 0; d < n; d++)
        for (int p = o->nhoff[d]; p < o->nhoff[d + 1]; p++) {
            h = fold(h, d); h = fold(h, o->nbr[o->nh[p]]);
            h = fold(h, o->lfa_w[p] < 0 ? -1 : o->lfa_v[p]); h = fold(h, o->lfa_w[p]);
            h = fold(h, o->np_w[p] < 0 ? -1 : o->np_v[p]); h = fold(h, o->np_w[p]);
            h = fold(h, o->rm_w[p] < 0 ? o->rm_w[p] : o->rm_v[p]); h = fold(h, o->rm_w[p]);
        }
    return h;
}
static int remote_found(const Out *o) {
    int c = 0;
    for (int p = 0; p < o->npairs; p++) c += o->rm_w[p] >= 0;
    return c;
}

/* ------------------------------------------------------------------ SPF */
static void spf(const Graph *g, int src, int *dist, Heap2 *hp, Stats *st) {
    const int *off = g->off, *to = g->to, *w = g->w;
    for (int i = 0; i < g->n; i++) dist[i] = INT_MAX;
    hp->n = 0; dist[src] = 0; h2_push(hp, 0, src);
    while (hp->n) {
        H2 t = h2_pop(hp);
        int v = t.v, d = t.key;
        if (d != dist[v]) continue;
        st->scans += off[v + 1] - off[v];
        for (int e = off[v]; e < off[v + 1]; e++) {
            int z = to[e], nd = d + w[e];
            if (nd < dist[z]) { dist[z] = nd; h2_push(hp, nd, z); }
        }
    }
    st->spf++;
}

static void neighbours(const Graph *g, int S, Out *o, int **wS, size_t *c_wS) {
    int k = g->off[S + 1] - g->off[S];
    o->k = k;
    o->nbr = grow(o->nbr, &o->c_nbr, (size_t)k + 1, sizeof(int));
    *wS = grow(*wS, c_wS, (size_t)k + 1, sizeof(int));
    for (int i = 0; i < k; i++) {                    /* insertion sort by id */
        int v = g->to[g->off[S] + i], c = g->w[g->off[S] + i], j = i;
        while (j > 0 && o->nbr[j - 1] > v) { o->nbr[j] = o->nbr[j - 1]; (*wS)[j] = (*wS)[j - 1]; j--; }
        o->nbr[j] = v; (*wS)[j] = c;
    }
    o->nhoff = grow(o->nhoff, &o->c_nhoff, (size_t)g->n + 2, sizeof(int));
}

/* ------------------------------------------------------------------ RFC procedure */
typedef struct {
    Heap2 hp;
    int *dS, *dN, *wS, *rows, *rowof, *needE, *needD, *needP, *cand, *candoff, *used, *cover;
    char *active;
    size_t c_dS, c_dN, c_wS, c_rows, c_rowof, c_needE, c_needD, c_needP, c_cand, c_candoff, c_used,
           c_cover, c_active;
    int pq_spf;
} RfcWork;

static const int *srt_cover, *srt_dS;
static int cmp_used(const void *x, const void *y) {
    int a = *(const int *)x, b = *(const int *)y;
    if (srt_cover[a] != srt_cover[b]) return srt_cover[a] > srt_cover[b] ? -1 : 1;
    if (srt_dS[a] != srt_dS[b]) return srt_dS[a] < srt_dS[b] ? -1 : 1;
    return a < b ? -1 : a > b;
}

static void rfc_run(const Graph *g, int S, int cap, RfcWork *wk, Out *o, Stats *st) {
    int n = g->n;
    neighbours(g, S, o, &wk->wS, &wk->c_wS);
    int k = o->k; const int *nbr = o->nbr, *wS = wk->wS;
    wk->dS = grow(wk->dS, &wk->c_dS, (size_t)n, sizeof(int));
    wk->dN = grow(wk->dN, &wk->c_dN, (size_t)n * k, sizeof(int));
    int *dS = wk->dS, *dN = wk->dN;
    spf(g, S, dS, &wk->hp, st);
    for (int i = 0; i < k; i++) spf(g, nbr[i], dN + (size_t)i * n, &wk->hp, st);     /* RFC 5286 */

    o->nh = grow(o->nh, &o->c_nh, (size_t)n * (k < 8 ? k : 8) + 8, sizeof(int));
    int np = 0;
    for (int d = 0; d < n; d++) {                                                     /* ECMP sets */
        o->nhoff[d] = np;
        if (d == S) continue;
        o->nh = grow(o->nh, &o->c_nh, (size_t)np + k + 1, sizeof(int));
        for (int e = 0; e < k; e++)
            if (wS[e] + dN[(size_t)e * n + d] == dS[d]) o->nh[np++] = e;
    }
    o->nhoff[n] = np;
    out_pairs(o, np); out_sets(o, n);

    for (int e = 0; e < k; e++) {                                                     /* RFC 7490, 8102 */
        const int *dE = dN + (size_t)e * n; int E = nbr[e], dSE = dS[E];
        uint64_t *pl = o->pql + (size_t)e * o->nw, *pn = o->pqn + (size_t)e * o->nw;
        for (int y = 0; y < n; y++) {
            if (y == S || y == E || !(dE[y] < dS[y] + dSE)) continue;                 /* Q-space */
            int link = 0, node = 0;
            for (int i = 0; i < k && !(link && node); i++) {
                if (i == e) continue;
                const int *dI = dN + (size_t)i * n;
                if (dI[y] < dS[nbr[i]] + dS[y]) link = 1;
                if (dI[y] < dI[E] + dE[y]) node = 1;
            }
            if (link) setbit(pl, y);
            if (node) setbit(pn, y);
        }
    }

    wk->active = grow(wk->active, &wk->c_active, (size_t)k + 1, 1);
    memset(wk->active, 0, (size_t)k);
    wk->needE = grow(wk->needE, &wk->c_needE, (size_t)np + 1, sizeof(int));
    wk->needD = grow(wk->needD, &wk->c_needD, (size_t)np + 1, sizeof(int));
    wk->needP = grow(wk->needP, &wk->c_needP, (size_t)np + 1, sizeof(int));
    int nneed = 0;
    for (int d = 0; d < n; d++)
        for (int p = o->nhoff[d]; p < o->nhoff[d + 1]; p++) {
            int e = o->nh[p], E = nbr[e];
            int bv = 0, bw = -1, cv = 0, cw = -1;
            const int *dE = dN + (size_t)e * n;
            for (int i = 0; i < k; i++) {
                if (i == e) continue;
                const int *dI = dN + (size_t)i * n;
                int a = dS[nbr[i]] + dS[d] - dI[d];                                   /* Inequality 1 */
                if (a > bv) { bv = a; bw = nbr[i]; }
                int b = dI[E] + dE[d] - dI[d];                                        /* Inequality 3 */
                if (b > cv) { cv = b; cw = nbr[i]; }
            }
            o->lfa_v[p] = bv; o->lfa_w[p] = bw; o->np_v[p] = cv; o->np_w[p] = cw;
            o->rm_v[p] = 0; o->rm_w[p] = -2;
            if (d != E && cw < 0) {
                o->rm_w[p] = -1;
                wk->needE[nneed] = e; wk->needD[nneed] = d; wk->needP[nneed] = p; nneed++;
                wk->active[e] = 1;
            }
        }

    /* PQ nodes to evaluate: all candidates of the next hops that need a remote alternate */
    wk->rowof = grow(wk->rowof, &wk->c_rowof, (size_t)n, sizeof(int));
    wk->cover = grow(wk->cover, &wk->c_cover, (size_t)n, sizeof(int));
    wk->used = grow(wk->used, &wk->c_used, (size_t)n, sizeof(int));
    memset(wk->cover, 0, (size_t)n * sizeof(int));
    int nused = 0;
    for (int e = 0; e < k; e++) {
        if (!wk->active[e]) continue;
        const uint64_t *pn = o->pqn + (size_t)e * o->nw;
        for (int y = 0; y < n; y++) if (getbit(pn, y) && wk->cover[y]++ == 0) wk->used[nused++] = y;
    }
    if (cap > 0 && nused > cap) {                                                     /* RFC 8102, 2.3.4 */
        srt_cover = wk->cover; srt_dS = dS;
        qsort(wk->used, (size_t)nused, sizeof(int), cmp_used);
        nused = cap;
    }
    for (int y = 0; y < n; y++) wk->rowof[y] = -1;
    wk->rows = grow(wk->rows, &wk->c_rows, (size_t)nused * n + 1, sizeof(int));
    for (int i = 0; i < nused; i++) {                                                 /* forward SPF per PQ node */
        wk->rowof[wk->used[i]] = i;
        spf(g, wk->used[i], wk->rows + (size_t)i * n, &wk->hp, st);
    }
    wk->pq_spf = nused;
    wk->candoff = grow(wk->candoff, &wk->c_candoff, (size_t)k + 2, sizeof(int));
    int nc = 0;
    for (int e = 0; e < k; e++) {
        wk->candoff[e] = nc;
        if (!wk->active[e]) continue;
        const uint64_t *pn = o->pqn + (size_t)e * o->nw;
        wk->cand = grow(wk->cand, &wk->c_cand, (size_t)nc + n + 1, sizeof(int));
        for (int y = 0; y < n; y++) if (getbit(pn, y) && wk->rowof[y] >= 0) wk->cand[nc++] = y;
    }
    wk->candoff[k] = nc;
    for (int q = 0; q < nneed; q++) {
        int e = wk->needE[q], d = wk->needD[q], p = wk->needP[q], bv = 0, bw = -1;
        for (int c = wk->candoff[e]; c < wk->candoff[e + 1]; c++) {
            int y = wk->cand[c];
            const int *dY = wk->rows + (size_t)wk->rowof[y] * n;
            int mn = INT_MAX;
            for (int j = o->nhoff[d]; j < o->nhoff[d + 1]; j++) {
                int x = o->nh[j], a = dY[nbr[x]] + dN[(size_t)x * n + d] - dY[d];
                if (a < mn) mn = a;
            }
            if (mn > bv) { bv = mn; bw = y; }
        }
        o->rm_v[p] = bv; o->rm_w[p] = bw;
    }
}

/* ------------------------------------------------------------------ slack pipeline */
typedef struct {
    Heap2 hp; Heap3 h3;
    int *h, *wS, *ord, *radius, *head, *rec_lab, *rec_next, *ent_v, *ent_i, *ent_s;
    int *row_off, *row_v, *row_s, *slk_off, *slk_i, *slk_s, *tab, *pqoff, *pqlist, *rho;
    int *nhid, *hash, *base, *cls_head, *cls_e, *cls_rep, *pnext, *pairD, *slots;
    int *stamp, *tlab, *ty, *sstamp, *tmark, *inH;
    uint64_t *settled, *rec_mask;
    size_t c_h, c_wS, c_ord, c_radius, c_head, c_rec_lab, c_rec_next, c_ent_v, c_ent_i, c_ent_s,
           c_row_off, c_row_v, c_row_s, c_slk_off, c_slk_i, c_slk_s, c_tab, c_pqoff, c_pqlist, c_rho,
           c_nhid, c_hash, c_base, c_cls_head, c_cls_e, c_cls_rep, c_pnext, c_pairD, c_slots,
           c_stamp, c_tlab, c_ty, c_sstamp, c_tmark, c_inH, c_settled, c_rec_mask;
    int epoch, nrec, nent;
    long long t_spf, t_sweep, t_arith, t_search;     /* nanoseconds, when `phases` is set */
    int phases;
} SlackWork;

static inline long long now_ns(void) {
    struct timespec t; clock_gettime(CLOCK_MONOTONIC, &t);
    return (long long)t.tv_sec * 1000000000LL + t.tv_nsec;
}

#define NEED(field, count) wk->field = grow(wk->field, &wk->c_##field, (size_t)(count) + 1, sizeof(*wk->field))

/* Algorithm 1: all slack rows in one sweep.  Fills ent_v / ent_i / ent_s (vertex, neighbour index, slack). */
static void grouped_sweep(const Graph *g, const Out *o, SlackWork *wk, Stats *st) {
    int n = g->n, k = o->k, W = (k + 63) / 64;
    const int *h = wk->h, *nbr = o->nbr;
    NEED(ord, k); NEED(radius, k); NEED(head, n); NEED(settled, (size_t)n * W);
    int *ord = wk->ord, *radius = wk->radius;
    for (int i = 0; i < k; i++) {                    /* neighbours by (2 h(N), N) */
        int j = i;
        while (j > 0 && h[nbr[ord[j - 1]]] > h[nbr[i]]) { ord[j] = ord[j - 1]; j--; }
        ord[j] = i;
    }
    for (int i = 0; i < k; i++) radius[i] = 2 * h[nbr[ord[i]]];
    memset(wk->settled, 0, (size_t)n * W * sizeof(uint64_t));
    for (int v = 0; v < n; v++) wk->head[v] = -1;
    wk->nrec = 0; wk->nent = 0; wk->h3.n = 0;
    for (int i = 0; i < k; i++) {
        int N = nbr[ord[i]], r = wk->head[N];
        if (r < 0) {
            r = wk->nrec++;
            NEED(rec_lab, wk->nrec); NEED(rec_next, wk->nrec); NEED(rec_mask, (size_t)wk->nrec * W);
            wk->rec_lab[r] = 0; wk->rec_next[r] = -1; wk->head[N] = r;
            memset(wk->rec_mask + (size_t)r * W, 0, (size_t)W * sizeof(uint64_t));
            h3_push(&wk->h3, 0, h[N], N);
        }
        wk->rec_mask[(size_t)r * W + (i >> 6)] |= 1ULL << (i & 63);
    }
    uint64_t mask[W > 0 ? W : 1], m2[W > 0 ? W : 1];
    while (wk->h3.n) {
        H3 t = h3_pop(&wk->h3);
        int lab = t.a, v = t.v, r = wk->head[v], prev = -1;
        while (r >= 0 && wk->rec_lab[r] != lab) { prev = r; r = wk->rec_next[r]; }
        if (r < 0) continue;
        if (prev < 0) wk->head[v] = wk->rec_next[r]; else wk->rec_next[prev] = wk->rec_next[r];
        uint64_t *sv = wk->settled + (size_t)v * W, any = 0;
        for (int x = 0; x < W; x++) { mask[x] = wk->rec_mask[(size_t)r * W + x] & ~sv[x]; any |= mask[x]; }
        if (!any) continue;
        for (int x = 0; x < W; x++) {                /* one group (v, lab, mask) */
            sv[x] |= mask[x];
            uint64_t b = mask[x];
            while (b) {
                int i = x * 64 + __builtin_ctzll(b); b &= b - 1;
                int e = wk->nent++;
                NEED(ent_v, wk->nent); NEED(ent_i, wk->nent); NEED(ent_s, wk->nent);
                wk->ent_v[e] = v; wk->ent_i[e] = ord[i]; wk->ent_s[e] = radius[i] - lab;
            }
        }
        st->scans += g->off[v + 1] - g->off[v];
        for (int a = g->off[v]; a < g->off[v + 1]; a++) {
            int z = g->to[a], nl = lab + g->w[a] + h[v] - h[z];     /* reduced cost of the arc is >= 0 */
            int lo = 0, hi = k;                                   /* neighbours with R > nl: bits >= lo */
            while (lo < hi) { int mid = (lo + hi) >> 1; if (radius[mid] <= nl) lo = mid + 1; else hi = mid; }
            if (lo >= k) continue;
            const uint64_t *sz = wk->settled + (size_t)z * W;
            uint64_t some = 0;
            for (int x = 0; x < W; x++) {
                uint64_t keep = x < (lo >> 6) ? 0 : x > (lo >> 6) ? ~0ULL : ~0ULL << (lo & 63);
                m2[x] = mask[x] & ~sz[x] & keep; some |= m2[x];
            }
            if (!some) continue;
            int q = wk->head[z];
            while (q >= 0 && wk->rec_lab[q] != nl) q = wk->rec_next[q];
            if (q < 0) {
                q = wk->nrec++;
                NEED(rec_lab, wk->nrec); NEED(rec_next, wk->nrec); NEED(rec_mask, (size_t)wk->nrec * W);
                wk->rec_lab[q] = nl; wk->rec_next[q] = wk->head[z]; wk->head[z] = q;
                memset(wk->rec_mask + (size_t)q * W, 0, (size_t)W * sizeof(uint64_t));
                h3_push(&wk->h3, nl, h[z], z);
            }
            for (int x = 0; x < W; x++) wk->rec_mask[(size_t)q * W + x] |= m2[x];
        }
    }
    st->searches++;
}

static void slack_run(const Graph *g, int S, SlackWork *wk, Out *o, Stats *st) {
    int n = g->n;
    long long t0 = wk->phases ? now_ns() : 0, t1;
    neighbours(g, S, o, &wk->wS, &wk->c_wS);
    int k = o->k; const int *nbr = o->nbr, *wS = wk->wS;
    NEED(h, n);
    int *h = wk->h;
    spf(g, S, h, &wk->hp, st);                                   /* the only full SPF */
    if (wk->phases) { t1 = now_ns(); wk->t_spf += t1 - t0; t0 = t1; }
    grouped_sweep(g, o, wk, st);                                 /* all neighbour rows */
    if (wk->phases) { t1 = now_ns(); wk->t_sweep += t1 - t0; t0 = t1; }

    /* rows by neighbour, then slack lists by vertex (sorted by neighbour index) */
    int ne = wk->nent;
    NEED(row_off, k + 1); NEED(row_v, ne); NEED(row_s, ne); NEED(slk_off, n + 1); NEED(slk_i, ne); NEED(slk_s, ne);
    int *row_off = wk->row_off, *slk_off = wk->slk_off;
    memset(row_off, 0, (size_t)(k + 2) * sizeof(int) > 0 ? (size_t)(k + 1) * sizeof(int) : 0);
    for (int e = 0; e < ne; e++) row_off[wk->ent_i[e] + 1]++;
    for (int i = 0; i < k; i++) row_off[i + 1] += row_off[i];
    {
        int fill[k > 0 ? k : 1];
        for (int i = 0; i < k; i++) fill[i] = row_off[i];
        for (int e = 0; e < ne; e++) {
            int q = fill[wk->ent_i[e]]++;
            wk->row_v[q] = wk->ent_v[e]; wk->row_s[q] = wk->ent_s[e];
        }
    }
    memset(slk_off, 0, (size_t)(n + 1) * sizeof(int));
    for (int e = 0; e < ne; e++) slk_off[wk->ent_v[e] + 1]++;
    for (int v = 0; v < n; v++) slk_off[v + 1] += slk_off[v];
    NEED(stamp, n);                                              /* used here as fill pointers */
    for (int v = 0; v < n; v++) wk->stamp[v] = slk_off[v];
    for (int i = 0; i < k; i++)
        for (int q = row_off[i]; q < row_off[i + 1]; q++) {
            int p = wk->stamp[wk->row_v[q]]++;
            wk->slk_i[p] = i; wk->slk_s[p] = wk->row_s[q];
        }
    const int *slk_i = wk->slk_i, *slk_s = wk->slk_s;

    NEED(tab, (size_t)k * k);                                    /* tab[N*k+E] = sigma(N, E) */
    int *tab = wk->tab;
    memset(tab, 0, (size_t)k * k * sizeof(int));
    for (int e = 0; e < k; e++)
        for (int q = slk_off[nbr[e]]; q < slk_off[nbr[e] + 1]; q++) tab[(size_t)slk_i[q] * k + e] = slk_s[q];

    o->nh = grow(o->nh, &o->c_nh, (size_t)ne + 8, sizeof(int));
    int np = 0;
    for (int d = 0; d < n; d++) {                                /* ECMP sets from the rows */
        o->nhoff[d] = np;
        if (d == S) continue;
        for (int q = slk_off[d]; q < slk_off[d + 1]; q++) {
            int e = slk_i[q], hE = h[nbr[e]];
            if (wS[e] == hE && slk_s[q] == 2 * hE) o->nh[np++] = e;
        }
    }
    o->nhoff[n] = np;
    out_pairs(o, np); out_sets(o, n);

    NEED(pqoff, k + 1); NEED(pqlist, ne);
    int npq = 0;
    for (int e = 0; e < k; e++) {                                /* Theorem 6: arithmetic on the rows */
        int E = nbr[e], hE2 = 2 * h[E];
        uint64_t *pl = o->pql + (size_t)e * o->nw, *pn = o->pqn + (size_t)e * o->nw;
        wk->pqoff[e] = npq;
        for (int q = row_off[e]; q < row_off[e + 1]; q++) {
            int y = wk->row_v[q];
            if (y == S || y == E) continue;
            if (slk_off[y + 1] - slk_off[y] >= 2) setbit(pl, y);
            int thr = wk->row_s[q] - hE2;
            for (int r = slk_off[y]; r < slk_off[y + 1]; r++) {
                int N = slk_i[r];
                if (N != e && slk_s[r] - tab[(size_t)N * k + e] > thr) { setbit(pn, y); wk->pqlist[npq++] = y; break; }
            }
        }
    }
    wk->pqoff[k] = npq;

    /* local alternates; destinations that need a remote one are grouped by (E, set of next hops) */
    NEED(nhid, n); NEED(hash, 2 * (size_t)n + 2); NEED(base, n + 1); NEED(pnext, np); NEED(pairD, np);
    NEED(cls_head, np); NEED(cls_e, np); NEED(cls_rep, np); NEED(slots, np);
    int hsize = 4; while (hsize < 2 * n) hsize *= 2;
    NEED(hash, hsize);
    for (int i = 0; i < hsize; i++) wk->hash[i] = -1;
    for (int p = 0; p < np; p++) wk->cls_head[p] = -1;
    int nslots = 0, nbase = 0;
    for (int d = 0; d < n; d++) {
        int lo = o->nhoff[d], len = o->nhoff[d + 1] - lo, id = -1;
        for (int j = 0; j < len; j++) {
            int p = lo + j, e = o->nh[p], bv = 0, bw = -1, cv = 0, cw = -1;
            for (int q = slk_off[d]; q < slk_off[d + 1]; q++) {
                int N = slk_i[q];
                if (N == e) continue;
                int s = slk_s[q], c = s - tab[(size_t)N * k + e];
                if (s > bv) { bv = s; bw = nbr[N]; }
                if (c > cv) { cv = c; cw = nbr[N]; }
            }
            o->lfa_v[p] = bv; o->lfa_w[p] = bw; o->np_v[p] = cv; o->np_w[p] = cw;
            o->rm_v[p] = 0; o->rm_w[p] = -2;
            wk->pairD[p] = d;
            if (d == nbr[e] || cw >= 0) continue;
            o->rm_w[p] = -1;
            if (id < 0) {                                        /* intern the tuple nh[d] */
                uint64_t hv = 1469598103934665603ULL;
                for (int x = 0; x < len; x++) hv = fold(hv, o->nh[lo + x]);
                int slot = (int)(hv & (uint64_t)(hsize - 1));
                for (;;) {
                    int r = wk->hash[slot];
                    if (r < 0) { wk->hash[slot] = d; wk->base[d] = nbase; nbase += len; id = d; break; }
                    int rl = o->nhoff[r], rlen = o->nhoff[r + 1] - rl;
                    if (rlen == len && !memcmp(o->nh + rl, o->nh + lo, (size_t)len * sizeof(int))) { id = r; break; }
                    slot = (slot + 1) & (hsize - 1);
                }
            }
            int c = wk->base[id] + j;                            /* class (E, nh tuple) */
            if (wk->cls_head[c] < 0) { wk->slots[nslots++] = c; wk->cls_e[c] = e; wk->cls_rep[c] = id; }
            wk->pnext[p] = wk->cls_head[c]; wk->cls_head[c] = p;
        }
    }
    if (wk->phases) { t1 = now_ns(); wk->t_arith += t1 - t0; t0 = t1; }

    /* Theorem 11: one truncated multi-source search per class */
    NEED(rho, n); NEED(tlab, n); NEED(ty, n); NEED(sstamp, n); NEED(tmark, n); NEED(inH, k);
    if (wk->epoch == 0 || wk->epoch > INT_MAX - 4 * (nslots + 2)) {
        memset(wk->stamp, 0, (size_t)n * sizeof(int)); memset(wk->sstamp, 0, (size_t)n * sizeof(int));
        memset(wk->tmark, 0, (size_t)n * sizeof(int)); memset(wk->inH, 0, (size_t)(k + 1) * sizeof(int));
        wk->epoch = 1;
    } else {
        memset(wk->stamp, 0, (size_t)n * sizeof(int));           /* was used as fill pointers above */
    }
    for (int ci = 0; ci < nslots; ci++) {
        int c = wk->slots[ci], e = wk->cls_e[c], rep = wk->cls_rep[c], ep = ++wk->epoch, K = 0;
        for (int j = o->nhoff[rep]; j < o->nhoff[rep + 1]; j++) wk->inH[o->nh[j]] = ep;
        int plo = wk->pqoff[e], phi = wk->pqoff[e + 1];
        for (int q = plo; q < phi; q++) {
            int y = wk->pqlist[q], mx = 0;
            for (int r = slk_off[y]; r < slk_off[y + 1]; r++)
                if (wk->inH[slk_i[r]] == ep && slk_s[r] > mx) mx = slk_s[r];
            int rho = 2 * h[y] - mx;
            wk->rho[q - plo] = rho;
            if (rho > K) K = rho;
        }
        int todo = 0;
        for (int p = wk->cls_head[c]; p >= 0; p = wk->pnext[p]) { wk->tmark[wk->pairD[p]] = ep; todo++; }
        wk->h3.n = 0;
        for (int q = plo; q < phi; q++) {
            int y = wk->pqlist[q], b = K - wk->rho[q - plo];
            if (b < K) { wk->stamp[y] = ep; wk->tlab[y] = b; wk->ty[y] = y; h3_push(&wk->h3, b, y, y); }
        }
        while (wk->h3.n && todo) {
            H3 t = h3_pop(&wk->h3);
            int lab = t.a, y = t.b, v = t.v;
            if (wk->sstamp[v] == ep || wk->tlab[v] != lab || wk->ty[v] != y) continue;
            wk->sstamp[v] = ep;                                  /* found[v] = (lab, y) */
            if (wk->tmark[v] == ep) todo--;
            st->scans += g->off[v + 1] - g->off[v];
            for (int a = g->off[v]; a < g->off[v + 1]; a++) {
                int z = g->to[a], nl = lab + g->w[a] + h[v] - h[z];
                if (nl >= K || wk->sstamp[z] == ep) continue;
                if (wk->stamp[z] == ep && (wk->tlab[z] < nl || (wk->tlab[z] == nl && wk->ty[z] <= y))) continue;
                wk->stamp[z] = ep; wk->tlab[z] = nl; wk->ty[z] = y;
                h3_push(&wk->h3, nl, y, z);
            }
        }
        st->searches++;
        for (int p = wk->cls_head[c]; p >= 0; p = wk->pnext[p]) {
            int d = wk->pairD[p];
            if (wk->sstamp[d] == ep) { o->rm_v[p] = K - wk->tlab[d]; o->rm_w[p] = wk->ty[d]; }
        }
    }
    if (wk->phases) { t1 = now_ns(); wk->t_search += t1 - t0; }
}

/* ------------------------------------------------------------------ driver */
static Graph read_graph(const char *path) {
    FILE *f = fopen(path, "r");
    if (!f) { perror(path); exit(2); }
    Graph g; int m;
    if (fscanf(f, "%d %d", &g.n, &m) != 2) { fprintf(stderr, "bad header\n"); exit(2); }
    int *eu = malloc((size_t)m * sizeof(int)), *ev = malloc((size_t)m * sizeof(int)), *ew = malloc((size_t)m * sizeof(int));
    g.m = m;
    g.off = calloc((size_t)g.n + 2, sizeof(int));
    for (int i = 0; i < m; i++) {
        if (fscanf(f, "%d %d %d", &eu[i], &ev[i], &ew[i]) != 3) { fprintf(stderr, "bad link\n"); exit(2); }
        g.off[eu[i] + 1]++; g.off[ev[i] + 1]++;
    }
    fclose(f);
    for (int v = 0; v < g.n; v++) g.off[v + 1] += g.off[v];
    g.to = malloc((size_t)2 * m * sizeof(int) + 8); g.w = malloc((size_t)2 * m * sizeof(int) + 8);
    int *fill = malloc((size_t)g.n * sizeof(int) + 8);
    memcpy(fill, g.off, (size_t)g.n * sizeof(int));
    for (int i = 0; i < m; i++) {
        g.to[fill[eu[i]]] = ev[i]; g.w[fill[eu[i]]++] = ew[i];
        g.to[fill[ev[i]]] = eu[i]; g.w[fill[ev[i]]++] = ew[i];
    }
    free(eu); free(ev); free(ew); free(fill);
    return g;
}

int main(int argc, char **argv) {
    if (argc < 3) { fprintf(stderr, "usage: lfa_bench digest|time GRAPH [STEP]\n"); return 2; }
    Graph g = read_graph(argv[2]);
    static RfcWork rw; static SlackWork sw; static Out a, b, c;
    if (!strcmp(argv[1], "digest")) {
        for (int S = 0; S < g.n; S++) {
            Stats s1 = { 0, 0, 0 }, s2 = { 0, 0, 0 }, s3 = { 0, 0, 0 };
            rfc_run(&g, S, 0, &rw, &a, &s1);
            rfc_run(&g, S, 16, &rw, &b, &s2);
            slack_run(&g, S, &sw, &c, &s3);
            printf("%d %016llx %lld %d %016llx %lld %d %016llx %lld %d\n", S,
                   (unsigned long long)digest(&a, g.n), s1.scans, s1.spf,
                   (unsigned long long)digest(&b, g.n), s2.scans, s2.spf,
                   (unsigned long long)digest(&c, g.n), s3.scans, s3.searches);
        }
        return 0;
    }
    int step = argc > 3 ? atoi(argv[3]) : 1, routers = 0, kmax = 0;
    long long tot[3] = { 0, 0, 0 }, worst[3] = { 0, 0, 0 }, spfs[3] = { 0, 0, 0 }, scans[3] = { 0, 0, 0 };
    long long found_full = 0, found_cap = 0, pairs = 0;
    double sum_ratio = 0, sum_ratio16 = 0;
    for (int S = 0; S < g.n; S += step) {
        long long best[3] = { LLONG_MAX, LLONG_MAX, LLONG_MAX };
        uint64_t dg[3] = { 0, 0, 0 };
        for (int which = 0; which < 3; which++) {
            long long spent = 0;
            for (int rep = 0; rep < 200 && (rep < 5 || spent < 2000000); rep++) {      /* >= 5 runs, >= 2 ms */
                Stats st = { 0, 0, 0 };
                long long t0 = now_ns();
                if (which == 0) rfc_run(&g, S, 0, &rw, &a, &st);
                else if (which == 1) rfc_run(&g, S, 16, &rw, &b, &st);
                else slack_run(&g, S, &sw, &c, &st);
                long long dt = now_ns() - t0;
                spent += dt;
                if (dt < best[which]) best[which] = dt;
                if (rep == 0) { spfs[which] += which == 2 ? 1 + st.searches : st.spf; scans[which] += st.scans; }
            }
            dg[which] = digest(which == 0 ? &a : which == 1 ? &b : &c, g.n);
            tot[which] += best[which];
            if (best[which] > worst[which]) worst[which] = best[which];
        }
        if (dg[0] != dg[2]) { fprintf(stderr, "outputs differ at router %d\n", S); return 1; }
        found_full += remote_found(&a); found_cap += remote_found(&b); pairs += a.npairs;
        sum_ratio += (double)best[0] / (double)best[2]; sum_ratio16 += (double)best[1] / (double)best[2];
        if (a.k > kmax) kmax = a.k;
        routers++;
    }
    sw.phases = 1;                                              /* one more pass for the split of our time */
    for (int S = 0; S < g.n; S += step) { Stats st = { 0, 0, 0 }; slack_run(&g, S, &sw, &c, &st); }
    long long ph = sw.t_spf + sw.t_sweep + sw.t_arith + sw.t_search;
    printf("n %d m %d routers %d kmax %d ns_rfc %lld ns_rfc16 %lld ns_ours %lld worst_rfc %lld worst_rfc16 %lld "
           "worst_ours %lld ratio_mean %.3f ratio16_mean %.3f searches_rfc %lld searches_rfc16 %lld searches_ours %lld "
           "scans_rfc %lld scans_rfc16 %lld scans_ours %lld pairs %lld remote_full %lld remote_cap16 %lld "
           "share_spf %.3f share_sweep %.3f share_arith %.3f share_search %.3f\n",
           g.n, g.m, routers, kmax, tot[0], tot[1], tot[2], worst[0], worst[1], worst[2],
           sum_ratio / routers, sum_ratio16 / routers, spfs[0], spfs[1], spfs[2], scans[0], scans[1], scans[2],
           pairs, found_full, found_cap,
           ph ? (double)sw.t_spf / ph : 0, ph ? (double)sw.t_sweep / ph : 0,
           ph ? (double)sw.t_arith / ph : 0, ph ? (double)sw.t_search / ph : 0);
    return 0;
}
