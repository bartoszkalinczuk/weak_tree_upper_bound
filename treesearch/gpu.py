"""CUDA kernels (via CuPy NVRTC) for the tree embedding matrix and bad-sequence search."""
import cupy as cp
import numpy as np

from .trees import Universe

_SRC = r"""
typedef unsigned int u32;
typedef unsigned long long u64;

// D is row-major: row b holds bit a set iff tree a inf-embeds into tree b.
extern "C" __global__ void embed_level(u32* D, long long W, const int* bids, long long nb, long long nwords,
                                       const int* size, const int* label, const int* off, const int* kids,
                                       int unlabeled, int* overflow, long long n) {
    long long total = nb * nwords;
    for (long long idx = blockIdx.x * (long long)blockDim.x + threadIdx.x; idx < total;
         idx += (long long)gridDim.x * blockDim.x) {
        int b = bids[idx / nwords];
        long long w = idx % nwords;
        int b0 = off[b], kb = off[b + 1] - b0;
        u32 word = 0;
        for (int j = 0; j < kb; j++) word |= D[(long long)kids[b0 + j] * W + w];
        for (int i = 0; i < 32; i++) {
            int a = (int)(w * 32 + i);
            if (a >= n) { word &= (1u << i) - 1u; break; }  // padding bits past the last tree
            if (word >> i & 1u) continue;
            if (a == b) { word |= 1u << i; continue; }
            if (size[a] >= size[b] || label[a] != label[b]) continue;
            int a0 = off[a], ka = off[a + 1] - a0;
            if (ka > kb) continue;
            // Group identical children (equal ids are adjacent in the sorted child lists) and test
            // Hall's condition for the matching with multiplicities: every set S of child types of a
            // needs at least sum_{i in S} mult_a(i) children of b among the types they embed into.
            int ta = 0, tb = 0, tida[16], ma[16], tidb[64], mb[64];
            bool ok = true;
            for (int x = 0; x < ka && ok; x++) {
                int id = kids[a0 + x];
                if (ta && tida[ta - 1] == id) ma[ta - 1]++;
                else if (ta == 16) ok = false;
                else { tida[ta] = id; ma[ta] = 1; ta++; }
            }
            for (int x = 0; x < kb && ok; x++) {
                int id = kids[b0 + x];
                if (tb && tidb[tb - 1] == id) mb[tb - 1]++;
                else if (tb == 64) ok = false;
                else { tidb[tb] = id; mb[tb] = 1; tb++; }
            }
            if (!ok) { word |= 0; overflow[0] = 1; continue; }
            u64 nbr[16];
            for (int x = 0; x < ta && ok; x++) {
                int ca = tida[x];
                u64 m = 0;
                for (int j = 0; j < tb; j++)
                    m |= (u64)((D[(long long)tidb[j] * W + (ca >> 5)] >> (ca & 31)) & 1u) << j;
                nbr[x] = m;
                ok = m != 0;
            }
            for (int S = 1; S < (1 << ta) && ok; S++) {
                int need = 0;
                u64 m = 0;
                for (int x = 0; x < ta; x++)
                    if (S >> x & 1) { need += ma[x]; m |= nbr[x]; }
                int have = 0;
                while (m) { int j = __ffsll((long long)m) - 1; have += mb[j]; m &= m - 1; }
                ok = need <= have;
            }
            if (ok) word |= 1u << i;
        }
        D[(long long)b * W + w] = word;
    }
}

// U[a] (row a, bits b) = transpose of D.
extern "C" __global__ void transpose_bits(const u32* D, u32* U, long long n, long long W) {
    long long total = n * W;
    for (long long idx = blockIdx.x * (long long)blockDim.x + threadIdx.x; idx < total;
         idx += (long long)gridDim.x * blockDim.x) {
        long long a = idx / W, wb = idx % W;
        u32 word = 0;
        for (int i = 0; i < 32; i++) {
            long long b = wb * 32 + i;
            if (b < n) word |= ((D[b * W + (a >> 5)] >> (a & 31)) & 1u) << i;
        }
        U[a * W + wb] = word;
    }
}

// score[s, t] = popcount(S[s] & ~U[t] & weightmask) if tree t is alive in S[s] and t < T, else -1.
// Tiled binary "GEMM": 16x16 output tile per block, TK words staged in shared memory.
#define TS 16
#define TK 32
extern "C" __global__ void score_pairs(const u32* S, const u32* U, const u32* keep, const int* base,
                                       int* score, int B, int T, int W) {
    __shared__ u32 sS[TS][TK + 1];
    __shared__ u32 sU[TS][TK + 1];
    int s = blockIdx.y * TS + threadIdx.y, t = blockIdx.x * TS + threadIdx.x;
    int tid = threadIdx.y * TS + threadIdx.x;
    int lost = 0;
    for (int k0 = 0; k0 < W; k0 += TK) {
        for (int e = tid; e < TS * TK; e += TS * TS) {
            int r = e / TK, c = e % TK, k = k0 + c;
            int rs = blockIdx.y * TS + r, rt = blockIdx.x * TS + r;
            sS[r][c] = (rs < B && k < W) ? (S[(long long)rs * W + k] & keep[k]) : 0u;
            sU[r][c] = (rt < T && k < W) ? U[(long long)rt * W + k] : 0u;
        }
        __syncthreads();
        #pragma unroll
        for (int c = 0; c < TK; c++) lost += __popc(sS[threadIdx.y][c] & sU[threadIdx.x][c]);
        __syncthreads();
    }
    if (s < B && t < T) {
        bool alive = (S[(long long)s * W + (t >> 5)] >> (t & 31)) & 1u;
        score[(long long)s * T + t] = alive ? base[s] - lost : -1;
    }
}

extern "C" __global__ void make_children(const u32* S, const u32* U, const long long* pick, u32* out,
                                         u64* hash, int T, int W, long long K) {
    long long r = blockIdx.x * (long long)blockDim.x + threadIdx.x;
    if (r >= K) return;
    long long p = pick[r] / T, t = pick[r] % T;
    u64 h1 = 1469598103934665603ULL, h2 = 0x9E3779B97F4A7C15ULL;
    for (int k = 0; k < W; k++) {
        u32 v = S[p * W + k] & ~U[t * W + k];
        out[r * W + k] = v;
        h1 = (h1 ^ v) * 1099511628211ULL;
        h2 = (h2 + v + 0x632BE59BD9B4E019ULL) * 0xBF58476D1CE4E5B9ULL;
        h2 ^= h2 >> 29;
    }
    hash[2 * r] = h1;
    hash[2 * r + 1] = h2;
}

// dom[j] = 1 if some state i has strictly more alive trees and contains S[j].
extern "C" __global__ void dominated(const u32* S, const int* pc, int* dom, long long B, int W) {
    long long total = B * B;
    for (long long idx = blockIdx.x * (long long)blockDim.x + threadIdx.x; idx < total;
         idx += (long long)gridDim.x * blockDim.x) {
        long long i = idx / B, j = idx % B;
        if (pc[i] <= pc[j] || dom[j]) continue;
        bool sub = true;
        for (int k = 0; k < W && sub; k++) sub = !(S[j * W + k] & ~S[i * W + k]);
        if (sub) dom[j] = 1;
    }
}

// Partial dominance for big frontiers: dom[j] = 1 if one of the candidate states cand[0..K)
// has strictly more alive trees and contains S[j].
extern "C" __global__ void dominated_by(const u32* S, const int* pc, const long long* cand, int* dom,
                                        long long B, long long K, int W) {
    long long total = B * K;
    for (long long idx = blockIdx.x * (long long)blockDim.x + threadIdx.x; idx < total;
         idx += (long long)gridDim.x * blockDim.x) {
        long long j = idx / K, i = cand[idx % K];
        if (pc[i] <= pc[j] || dom[j]) continue;
        bool sub = true;
        for (int k = 0; k < W && sub; k++) sub = !(S[j * W + k] & ~S[i * W + k]);
        if (sub) dom[j] = 1;
    }
}

extern "C" __global__ void child_hash(const u32* S, const u32* U, const long long* pick, u64* hash,
                                      int T, int W, long long K) {
    long long r = blockIdx.x * (long long)blockDim.x + threadIdx.x;
    if (r >= K) return;
    long long p = pick[r] / T, t = pick[r] % T;
    u64 h1 = 1469598103934665603ULL, h2 = 0x9E3779B97F4A7C15ULL;
    for (int k = 0; k < W; k++) {
        u32 v = S[p * W + k] & ~U[t * W + k];
        h1 = (h1 ^ v) * 1099511628211ULL;
        h2 = (h2 + v + 0x632BE59BD9B4E019ULL) * 0xBF58476D1CE4E5B9ULL;
        h2 ^= h2 >> 29;
    }
    hash[2 * r] = h1;
    hash[2 * r + 1] = h2;
}

extern "C" __global__ void popcounts(const u32* S, const u32* keep, int* out, int B, int W) {
    int s = blockIdx.x * blockDim.x + threadIdx.x;
    if (s >= B) return;
    int c = 0;
    for (int k = 0; k < W; k++) c += __popc(S[(long long)s * W + k] & keep[k]);
    out[s] = c;
}
"""

_mod = cp.RawModule(code=_SRC, options=("-std=c++14",))
_k = {n: _mod.get_function(n) for n in ("embed_level", "transpose_bits", "score_pairs", "make_children", "popcounts", "dominated", "dominated_by", "child_hash")}


def _grid(total, block=256):
    return (int(min((total + block - 1) // block, 1 << 20)),), (block,)


def nwords(n):
    return (n + 31) // 32


def embedding_matrix(u: Universe):
    """Return (D, U) as uint32 bit matrices on the GPU: D[b] = {a <= b}, U[a] = {b >= a}."""
    n = len(u)
    W = nwords(n)
    unlabeled = u.labels == 1
    overflow = cp.zeros(1, dtype=cp.int32)
    size, label, off, kids = (cp.asarray(x) for x in u.csr())
    D = cp.zeros((n, W), dtype=cp.uint32)
    for s in range(1, u.max_size + 1):
        lo, hi = u.level_start[s], u.level_start[s + 1]
        if lo == hi:
            continue
        bids = cp.arange(lo, hi, dtype=cp.int32)
        nw = nwords(hi)
        g, b = _grid((hi - lo) * nw)
        _k["embed_level"](g, b, (D, np.int64(W), bids, np.int64(hi - lo), np.int64(nw), size, label, off, kids,
                                 np.int32(1 if unlabeled else 0), overflow, np.int64(n)))
    assert int(overflow[0]) == 0, "more than 16 / 64 distinct child types: matching not supported"
    U = cp.empty_like(D)
    g, b = _grid(n * W)
    _k["transpose_bits"](g, b, (D, U, np.int64(n), np.int64(W)))
    cp.cuda.Device().synchronize()
    return D, U


class Searcher:
    """Level-synchronous search over bad sequences.

    A state is the bitset of trees still usable (not above any earlier tree). Step k
    may use any alive tree with at most limit(k) vertices. With beam=None the search is
    exhaustive (all distinct states kept); otherwise the best `beam` states by alive count
    (restricted to `keep`) survive each level. With dominance=True, states whose alive set is
    a strict subset of another state's are dropped (exact: the future only grows with the set),
    whenever the frontier has at most `dominance_max` states.
    `start` is the number of trees already played (the first search step is tree start+1).
    """

    def __init__(self, u: Universe, U, limit, beam=None, expand=4, noise=0, seed=0, keep_mask=None,
                 dominance=False, dominance_max=200_000, start=0):
        self.u, self.U, self.limit, self.beam, self.expand, self.noise = u, U, limit, beam, expand, noise
        self.dominance, self.dominance_max, self.start = dominance, dominance_max, start
        self.n = len(u)
        self.W = nwords(self.n)
        self.rng = cp.random.default_rng(seed)
        if keep_mask is None:
            keep_mask = np.ones(self.n, dtype=bool)
        bits = np.zeros(self.W * 32, dtype=bool)
        bits[: self.n] = keep_mask
        self.keep = cp.asarray(np.packbits(bits.reshape(-1, 32)[:, ::-1], axis=1).view(">u4").ravel().astype(np.uint32))

    def initial(self):
        S = cp.full((1, self.W), 0xFFFFFFFF, dtype=cp.uint32)
        tail = self.n % 32
        if tail:
            S[0, -1] = (1 << tail) - 1
        return S

    def step(self, S, k, budget=1 << 27):
        """Expand frontier S by choosing tree number k. Returns (children, parent idx, tree id)."""
        B = S.shape[0]
        T = self.u.count_upto(self.limit(k))
        if T == 0:
            return None
        cap = None if self.beam is None else self.beam * self.expand
        rows = max(1, min(budget // T, 65535 * 16))
        par, tid, sc = [], [], []
        for r0 in range(0, B, rows):
            Sc = S[r0 : r0 + rows]
            b = Sc.shape[0]
            base = cp.empty(b, dtype=cp.int32)
            _k["popcounts"](_grid(b)[0], (256,), (Sc, self.keep, base, np.int32(b), np.int32(self.W)))
            score = cp.empty((b, T), dtype=cp.int32)
            grid = ((T + 15) // 16, (b + 15) // 16)
            _k["score_pairs"](grid, (16, 16), (Sc, self.U, self.keep, base, score, np.int32(b), np.int32(T), np.int32(self.W)))
            flat = score.ravel()
            valid = cp.nonzero(flat >= 0)[0]
            v = flat[valid].astype(cp.float32)
            if self.noise:
                v += self.rng.random(v.size, dtype=cp.float32) * self.noise
            if cap is not None and valid.size > cap:
                top = cp.argpartition(-v, cap)[:cap]
                valid, v = valid[top], v[top]
            par.append((valid // T + r0).astype(cp.int64))
            tid.append((valid % T).astype(cp.int64))
            sc.append(v)
            del score, flat
        par, tid, sc = cp.concatenate(par), cp.concatenate(tid), cp.concatenate(sc)
        if par.size == 0:
            return None
        if cap is not None and par.size > cap:
            top = cp.argpartition(-sc, cap)[:cap]
            par, tid, sc = par[top], tid[top], sc[top]
        order = cp.argsort(-sc)
        par, tid = par[order], tid[order]
        K = par.size
        pick = par * T + tid
        h = cp.empty(2 * K, dtype=cp.uint64)
        _k["child_hash"](_grid(K)[0], (256,), (S, self.U, pick, h, np.int32(T), np.int32(self.W), np.int64(K)))
        h = h.reshape(K, 2)
        key = h[:, 0] ^ (h[:, 1] * cp.uint64(0x9E3779B97F4A7C15))
        del h
        _, first = cp.unique(key, return_index=True)
        first = cp.sort(first)
        if self.beam is not None:
            first = first[: self.beam]
        par, tid, pick = par[first], tid[first], pick[first]
        K = par.size
        out = cp.empty((K, self.W), dtype=cp.uint32)
        h = cp.empty(2 * K, dtype=cp.uint64)
        _k["make_children"](_grid(K)[0], (256,), (S, self.U, pick, out, h, np.int32(T), np.int32(self.W), np.int64(K)))
        if self.dominance and 1 < out.shape[0] <= self.dominance_max:
            keep = self.undominated(out)
            out, par, tid = out[keep], par[keep], tid[keep]
        elif self.dominance and getattr(self, "partial_dominance", 0):
            keep = self.undominated_partial(out, self.partial_dominance)
            out, par, tid = out[keep], par[keep], tid[keep]
        return out, par.astype(cp.int32), tid.astype(cp.int32)

    def undominated(self, S):
        B = S.shape[0]
        pc = cp.empty(B, dtype=cp.int32)
        ones = cp.full(self.W, 0xFFFFFFFF, dtype=cp.uint32)
        _k["popcounts"](_grid(B)[0], (256,), (S, ones, pc, np.int32(B), np.int32(self.W)))
        dom = cp.zeros(B, dtype=cp.int32)
        g, b = _grid(B * B)
        _k["dominated"](g, b, (S, pc, dom, np.int64(B), np.int32(self.W)))
        return cp.nonzero(dom == 0)[0]

    def undominated_partial(self, S, K):
        """Drop states contained in one of the K largest states (sound for certificates)."""
        B = S.shape[0]
        pc = cp.empty(B, dtype=cp.int32)
        ones = cp.full(self.W, 0xFFFFFFFF, dtype=cp.uint32)
        _k["popcounts"](_grid(B)[0], (256,), (S, ones, pc, np.int32(B), np.int32(self.W)))
        cand = cp.argsort(-pc)[:K].astype(cp.int64)
        dom = cp.zeros(B, dtype=cp.int32)
        g, b = _grid(B * cand.size)
        _k["dominated_by"](g, b, (S, pc, cand, dom, np.int64(B), np.int64(cand.size), np.int32(self.W)))
        return cp.nonzero(dom == 0)[0]

    def frontier(self, steps):
        """Exhaustively expand `steps` levels; return (states, list of sequences reaching them)."""
        S = self.initial()
        hist = []
        for k in range(steps):
            r = self.step(S, self.start + k + 1)
            if r is None:
                return S[:0], []
            S, par, tid = r
            hist.append((cp.asnumpy(par), cp.asnumpy(tid)))
        seqs = []
        for i in range(S.shape[0]):
            seq, idx = [], i
            for par, tid in reversed(hist):
                seq.append(int(tid[idx]))
                idx = int(par[idx])
            seqs.append(seq[::-1])
        return S, seqs

    def certificate(self, S0=None):
        """Exhaustive levels (alive-set bitsets after dominance), for proofs/certcheck.py."""
        S, levels, k = (self.initial() if S0 is None else S0), [], 0
        while True:
            levels.append(cp.asnumpy(S))
            r = self.step(S, self.start + k + 1)
            if r is None:
                return levels
            S, k = r[0], k + 1

    def run(self, max_steps=10**9, log=None, S=None):
        """Return the longest sequence found as a list of tree ids (after the `start` given trees)."""
        S = self.initial() if S is None else S
        history = []
        k = 0
        while k < max_steps:
            r = self.step(S, self.start + k + 1)
            if r is None:
                break
            S, par, tid = r
            history.append((cp.asnumpy(par), cp.asnumpy(tid)))
            k += 1
            if log and k % log == 0:
                print(f"step {k}: frontier {S.shape[0]}", flush=True)
        seq, idx = [], 0
        for par, tid in reversed(history):
            seq.append(int(tid[idx]))
            idx = int(par[idx])
        return seq[::-1]


def tree_n_limit(n, cap):
    return lambda k: min(k + n, cap)


def TREE_limit(cap):
    return lambda k: min(k, cap)


def verify_bad_sequence(trees, n=None, labels=1):
    """GPU check that nested trees form a bad sequence with |T_k| <= k + n (n=None: <= k)."""
    from .trees import universe_from_trees

    u, ids = universe_from_trees(trees, labels)
    off = 0 if n is None else n
    if any(u.size[t] > k + 1 + off for k, t in enumerate(ids)):
        return False
    _, U = embedding_matrix(u)
    idx = cp.asarray(ids, dtype=cp.int64)
    up = U[idx]
    bits = (up[:, idx >> 5] >> (idx & 31).astype(cp.uint32)) & 1
    return not bool(cp.triu(bits.astype(cp.int8), 1).any())
