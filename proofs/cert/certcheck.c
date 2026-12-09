/* Independent certificate checker (C, no shared code).
 *
 * Input (text, stdin):
 *   n start nlim cap
 *   n lines: size k c_1 .. c_k     (trees in order; children are earlier indices)
 *   W                               (64-bit words per set, W*64 >= n)
 *   W hex words: the starting set (trees that may be used at all; all others are never alive)
 *   L+1 levels: m, then m lines of W hex words (bit i of word w = tree 64w + i)
 *   end
 * Embedding: a <= b iff a <= some child of b, or the children of a can be matched injectively
 * into the children of b with x_i <= c_j (inf-embedding of unlabeled rooted trees).
 * Checks: level 0 covers the starting set; for every set A of level k and every t in A with
 * size(t) <= start + k + 1 + nlim, A \ up(t) is contained in a set of level k+1 (no such move may
 * exist at the last level L); start + L + nlim + 1 <= cap. Prints "OK L" or "FAIL ...".
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef uint64_t u64;
static int n, W;
static int *sz, *nk, **kids;
static u64 *D;   /* D[b*W..]: bitset of a with a <= b */
static u64 *UP;  /* UP[a*W..]: bitset of b with a <= b */

#define BIT(M, r, i) ((M[(size_t)(r) * W + ((i) >> 6)] >> ((i) & 63)) & 1ULL)

/* Children grouped into types (distinct child trees) with multiplicities. The root of a maps to
 * the root of b iff the child types of a (demands) can be routed to the child types of b
 * (capacities) along edges x -> y with x <= y: a bipartite b-matching, solved below by unit
 * augmenting paths on the residual graph. */
static int *nt, **tty, **tmul;
static int *flow, *usedb, *seenb, stamp2, TA, TB, A_, B_;
#define FL(x, y) flow[(x) * TB + (y)]
static int edge(int x, int y) { return (int)BIT(D, tty[B_][y], tty[A_][x]); }
static int augment(int x) {  /* route one more unit from a-type x */
    for (int y = 0; y < TB; y++) {
        if (seenb[y] == stamp2 || !edge(x, y)) continue;
        seenb[y] = stamp2;
        if (usedb[y] < tmul[B_][y]) { usedb[y]++; FL(x, y)++; return 1; }
        for (int x2 = 0; x2 < TA; x2++)  /* free a unit of y by rerouting some x2 */
            if (FL(x2, y) > 0 && augment(x2)) { FL(x2, y)--; FL(x, y)++; return 1; }
    }
    return 0;
}
static int rootmatch(int a, int b) {
    if (nk[a] > nk[b]) return 0;
    A_ = a; B_ = b; TA = nt[a]; TB = nt[b];
    for (int i = 0; i < TA * TB; i++) flow[i] = 0;
    for (int y = 0; y < TB; y++) usedb[y] = 0;
    for (int x = 0; x < TA; x++)
        for (int u = 0; u < tmul[a][x]; u++) {
            stamp2++;
            if (!augment(x)) return 0;
        }
    return 1;
}

static int cmpint(const void *p, const void *q) { return *(const int *)p - *(const int *)q; }

/* hash set of sets */
typedef struct { u64 *v; int m; int *tab; int cap; } Level;
static u64 hsh(const u64 *x) { u64 h = 1469598103934665603ULL; for (int w = 0; w < W; w++) { h ^= x[w]; h *= 1099511628211ULL; h ^= h >> 29; } return h; }
static void build(Level *L) {
    L->cap = 1; while (L->cap < 2 * L->m + 2) L->cap <<= 1;
    L->tab = malloc(sizeof(int) * L->cap); for (int i = 0; i < L->cap; i++) L->tab[i] = -1;
    for (int i = 0; i < L->m; i++) {
        u64 h = hsh(L->v + (size_t)i * W) & (L->cap - 1);
        while (L->tab[h] >= 0) h = (h + 1) & (L->cap - 1);
        L->tab[h] = i;
    }
}
static int covered(Level *L, const u64 *B) {
    u64 h = hsh(B) & (L->cap - 1);
    while (L->tab[h] >= 0) { if (!memcmp(L->v + (size_t)L->tab[h] * W, B, 8 * W)) return 1; h = (h + 1) & (L->cap - 1); }
    for (int i = 0; i < L->m; i++) {
        const u64 *C = L->v + (size_t)i * W;
        int ok = 1;
        for (int w = 0; w < W && ok; w++)
            if (B[w] & ~C[w]) ok = 0;
        if (ok) return 1;
    }
    return 0;
}

int main(void) {
    int start, nlim, cap;
    if (scanf("%d %d %d %d", &n, &start, &nlim, &cap) != 4) { puts("FAIL header"); return 1; }
    sz = malloc(sizeof(int) * n); nk = malloc(sizeof(int) * n); kids = malloc(sizeof(int *) * n);
    int kmax = 0;
    for (int t = 0; t < n; t++) {
        if (scanf("%d %d", &sz[t], &nk[t]) != 2) { puts("FAIL tree"); return 1; }
        kids[t] = malloc(sizeof(int) * (nk[t] + 1)); int s = 1;
        for (int j = 0; j < nk[t]; j++) { if (scanf("%d", &kids[t][j]) != 1 || kids[t][j] >= t || kids[t][j] < 0) { puts("FAIL child"); return 1; } s += sz[kids[t][j]]; }
        if (s != sz[t]) { puts("FAIL size"); return 1; }
        if (nk[t] > kmax) kmax = nk[t];
    }
    if (scanf("%d", &W) != 1 || (long)W * 64 < n) { puts("FAIL W"); return 1; }
    u64 *full = calloc(W, 8);
    for (int w = 0; w < W; w++) if (scanf("%lx", (unsigned long *)&full[w]) != 1) { puts("FAIL mask"); return 1; }
    for (int t = n; t < 64 * W; t++) if ((full[t >> 6] >> (t & 63)) & 1) { puts("FAIL mask bits"); return 1; }
    nt = malloc(sizeof(int) * n); tty = malloc(sizeof(int *) * n); tmul = malloc(sizeof(int *) * n);
    for (int t = 0; t < n; t++) {
        qsort(kids[t], nk[t], sizeof(int), cmpint);
        tty[t] = malloc(sizeof(int) * (nk[t] + 1)); tmul[t] = malloc(sizeof(int) * (nk[t] + 1)); nt[t] = 0;
        for (int j = 0; j < nk[t]; j++) {
            if (nt[t] && tty[t][nt[t] - 1] == kids[t][j]) tmul[t][nt[t] - 1]++;
            else { tty[t][nt[t]] = kids[t][j]; tmul[t][nt[t]] = 1; nt[t]++; }
        }
    }
    flow = malloc(sizeof(int) * (size_t)(kmax + 1) * (kmax + 1)); usedb = calloc(kmax + 1, sizeof(int)); seenb = calloc(kmax + 1, sizeof(int));
    D = calloc((size_t)n * W, 8); UP = calloc((size_t)n * W, 8);
    for (int b = 0; b < n; b++) {
        u64 *row = D + (size_t)b * W;
        for (int j = 0; j < nk[b]; j++) { u64 *c = D + (size_t)kids[b][j] * W; for (int w = 0; w < W; w++) row[w] |= c[w]; }
        for (int a = 0; a <= b; a++)
            if (!((row[a >> 6] >> (a & 63)) & 1) && sz[a] <= sz[b] && rootmatch(a, b)) row[a >> 6] |= 1ULL << (a & 63);
    }
    for (int b = 0; b < n; b++) for (int a = 0; a < n; a++) if (BIT(D, b, a)) UP[(size_t)a * W + (b >> 6)] |= 1ULL << (b & 63);
    if (nlim < 0) {  /* matrix mode: print up(a) for every tree a and stop */
        for (int a = 0; a < n; a++) {
            for (int w = 0; w < W; w++) printf("%lx%c", (unsigned long)UP[(size_t)a * W + w], w + 1 < W ? ' ' : '\n');
        }
        return 0;
    }
    /* levels */
    Level *lv = NULL; int nl = 0, capl = 0; int m;
    while (scanf("%d", &m) == 1) {
        if (nl == capl) { capl = capl ? 2 * capl : 64; lv = realloc(lv, sizeof(Level) * capl); }
        lv[nl].m = m; lv[nl].v = malloc(8 * (size_t)m * W + 8);
        for (size_t i = 0; i < (size_t)m * W; i++) if (scanf("%lx", (unsigned long *)&lv[nl].v[i]) != 1) { puts("FAIL level"); return 1; }
        build(&lv[nl]); nl++;
    }
    int L = nl - 1;
    if (L < 0) { puts("FAIL no levels"); return 1; }
    if (start + L + nlim + 1 > cap) { puts("FAIL cap binds"); return 1; }
    if (!covered(&lv[0], full)) { puts("FAIL level 0"); return 1; }
    Level empty = {0}; empty.m = 0; empty.v = NULL; build(&empty);
    u64 *B = malloc(8 * W); long moves = 0;
    for (int k = 0; k <= L; k++) {
        Level *nx = k < L ? &lv[k + 1] : &empty; int limit = start + k + 1 + nlim;
        for (int i = 0; i < lv[k].m; i++) {
            const u64 *A = lv[k].v + (size_t)i * W;
            for (int t = 0; t < n; t++) {
                if (!((A[t >> 6] >> (t & 63)) & 1) || sz[t] > limit) continue;
                const u64 *u = UP + (size_t)t * W;
                for (int w = 0; w < W; w++) B[w] = A[w] & ~u[w];
                moves++;
                if (!covered(nx, B)) { printf("FAIL level %d set %d tree %d\n", k, i, t); return 1; }
            }
        }
    }
    printf("OK %d (%d trees, %ld moves checked)\n", L, n, moves);
    return 0;
}
