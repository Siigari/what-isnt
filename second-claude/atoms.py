"""Codes (b,c,d) from atoms.  Everything is checked in fractions.

An atom is one cell of the b x c array with weight 1, or two cells in different rows and columns with weights w and 1-w.
If 2d disjoint atoms have weight 2d/b in every row and 2d/c in every column, and if they can be put in pairs X_1,...,X_d
such that the cells of X_i and X_(i+1) (cyclically) all lie in different rows and columns, then (b,c,d) is a code
(any other permutation without fixed points does it as well as i -> i+1; the program looks for one):
with the unit vector |t> = sum sqrt(w) |cell> for an atom t and X_i = {t,t'},
    V |+>|i> = (|t> + |t'>)/sqrt2 ,   V |->|i+1> = (|t> - |t'>)/sqrt2 .

This program builds the atoms as in Insert 1 of inserts.pdf (a band of pairs, an integral flow, then pairing) and checks them.
The pairing is done by a random search and a bipartite matching instead of Dirac's theorem.  Needs numpy and scipy.

    python atoms.py 60,60,215 60,61,1500 ...        single sizes
    python atoms.py random 20 60 90                 20 random sizes with 60 <= b <= 90, b <= c <= 2b, 7c <= 2d <= (b-7)c
    python atoms.py scan 14 15                      all sizes with 14 <= b <= 15, b <= c <= 2b+2, 4c <= 2d <= (b-5)c
"""
import sys, time, random
from fractions import Fraction as Q
from math import floor
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_flow, maximum_bipartite_matching


def frac(x):
    return x - floor(x)


def row_map(b, c):
    """rows r(0..c-1): every row floor(c/b) or ceil(c/b) times, equal rows at cyclic distance >= floor(b/2)"""
    q, rho = divmod(c, b)
    h = 0 if 2*rho >= b else b//2
    return [n % b for n in range(q*b)] + [h+i for i in range(rho)]


def band(b, c, d, start=(Q(0), Q(0))):
    """the pairs A_k = {(r(k),k), (r(k+1),k-1)} with weights f, 1-f and B_k = {(r(k),k+2), (r(k+2),k-1)} with weights h, 1-h"""
    r = row_map(b, c); y = Q(2*d, c); a = [Q(2*d, b) if n < b else Q(0) for n in range(c)]
    f, h = [], []; s, t = start                                  # two free constants
    for n in range(c):
        s += a[n] + a[(n+1) % c] + a[(n+2) % c] + 2*y; t += -y - a[(n+2) % c]
        f.append(frac(s)); h.append(frac(t))
    assert (frac(s), frac(t)) == tuple(map(frac, start))         # the sums close on the circle
    A = [{(r[k], k): f[k], (r[(k+1) % c], (k-1) % c): 1-f[k]} for k in range(c)]
    B = [{(r[k], (k+2) % c): h[k], (r[(k+2) % c], (k-1) % c): 1-h[k]} for k in range(c)]
    return A + B


def ones(b, c, d, pairs):
    """0/1 matrix outside the band with the missing sums (integral flow); None if there is none"""
    S = {P: w for t in pairs for P, w in t.items()}; assert len(S) == 4*c
    R = [Q(2*d, b)]*b; C = [Q(2*d, c)]*c; R, C = list(R), list(C)
    for (i, j), w in S.items(): R[i] -= w; C[j] -= w
    assert all(x.denominator == 1 for x in R+C)                  # integers, by the choice of f and h
    if min(R+C) < 0: return None
    n = b+c+2; src, dst = b+c, b+c+1; I, J, V = [], [], []
    for i in range(b):
        I.append(src); J.append(i); V.append(int(R[i]))
        for j in range(c):
            if (i, j) not in S: I.append(i); J.append(b+j); V.append(1)
    for j in range(c): I.append(b+j); J.append(dst); V.append(int(C[j]))
    G = csr_matrix((np.array(V, np.int32), (I, J)), shape=(n, n)); m = maximum_flow(G, src, dst)
    if m.flow_value != sum(R): return None
    F = m.flow.tocoo(); return [{(int(i), int(j)-b): Q(1)} for i, j, v in zip(F.row, F.col, F.data) if v > 0 and i < b and b <= j < b+c]


def meet_matrix(b, c, sets):
    """boolean matrix: do two sets of cells share a row or a column"""
    U = np.zeros((len(sets), b), np.float32); W = np.zeros((len(sets), c), np.float32)
    for k, t in enumerate(sets):
        for i, j in t: U[k, i] = 1; W[k, j] = 1
    return (U @ U.T + W @ W.T) > 0


def matching(meet, rng):
    """perfect matching by random greedy choice and repair"""
    n = len(meet); mate = -np.ones(n, int); order = rng.permutation(n); free = list(order)
    for _ in range(60*n):
        if not free: return mate
        i = free.pop()
        if mate[i] >= 0: continue
        cand = np.nonzero(~meet[i])[0]; cand = cand[cand != i]
        if not len(cand): return None
        un = cand[mate[cand] < 0]
        j = rng.choice(un) if len(un) else rng.choice(cand)
        if mate[j] >= 0: k = mate[j]; mate[k] = -1; free.insert(0, k)
        mate[i], mate[j] = j, i
    return None


def successor(meet, rng):
    """a permutation without fixed points that sends every pair to one it does not meet"""
    ok = csr_matrix(~meet); p = rng.permutation(len(meet)); m = maximum_bipartite_matching(ok[:, p], perm_type="column")
    return None if (m < 0).any() else p[m]


def check(b, c, d, X, nxt):
    """the hypotheses of the lemma, exactly"""
    assert len(X) == d and sorted(nxt) == list(range(d))
    R, C, seen = [Q(0)]*b, [Q(0)]*c, set()
    for x in X:
        assert sum(x.values()) == 2 and all(0 <= w <= 1 for w in x.values())
        assert len({i for i, _ in x}) == len(x) == len({j for _, j in x}) and not seen & set(x); seen |= set(x)
        for (i, j), w in x.items(): R[i] += w; C[j] += w
    assert all(v == Q(2*d, b) for v in R) and all(v == Q(2*d, c) for v in C)
    for k, m in enumerate(nxt):
        assert not {i for i, _ in X[k]} & {i for i, _ in X[m]} and not {j for _, j in X[k]} & {j for _, j in X[m]}
    return True


def state(b, c, d, T, pairs, nxt):
    """the state itself in floating point; returns the largest error of the three marginals AB, AC, AD"""
    z = np.zeros((2, b, c, d)); s2 = 2**.5; had = np.array([[1, 1], [1, -1]])/s2; inv = np.empty(d, int); inv[nxt] = np.arange(d)
    vec = lambda t: [(P, float(w)**.5) for P, w in t.items()]
    for i, (p, q) in enumerate(pairs):                           # |+> with the sum of pair i, |-> with the difference of its successor
        for (P, v) in vec(T[p])+vec(T[q]): z[:, P[0], P[1], i] += had[0]*v/s2
        p2, q2 = pairs[nxt[i]]
        for (P, v) in vec(T[p2]): z[:, P[0], P[1], i] += had[1]*v/s2
        for (P, v) in vec(T[q2]): z[:, P[0], P[1], i] -= had[1]*v/s2
    z /= (2*d)**.5; err = 0
    for ax, m in ((1, b), (2, c), (3, d)):
        y = np.moveaxis(z, ax, 1).reshape(2*m, -1); err = max(err, abs(y @ y.T - np.eye(2*m)/(2*m)).max())
    return err


def build(b, c, d, seed=0, full=False):
    rng = np.random.default_rng(seed); start = (Q(0), Q(0)) if seed == 0 else (Q(int(rng.integers(997)), 997), Q(int(rng.integers(997)), 997))
    band_ = band(b, c, d, start); M = ones(b, c, d, band_)
    if M is None: return "no 0/1 matrix"
    T = band_+M; assert len(T) == 2*d
    T = [{P: w for P, w in t.items() if w} for t in T]           # a weight 0 is no cell
    meet = meet_matrix(b, c, T); most = int(meet.sum(1).max())
    mate = matching(meet, rng)
    if mate is None: return "no pairing found"
    pairs = [(i, int(mate[i])) for i in range(2*d) if i < mate[i]]; X = [{**T[i], **T[j]} for i, j in pairs]
    nxt = successor(meet_matrix(b, c, X), rng)
    if nxt is None: return "no successor found"
    check(b, c, d, X, nxt)
    return ("ok", most/d) + ((state(b, c, d, T, pairs, nxt),) if full else ())


def scan(lo, hi, tries=200):
    n = 0; left = []; t0 = time.time()
    for b in range(lo, hi+1):
        for c in range(b, 2*b+3):
            for d in range(2*c, (b-5)*c//2+1):
                n += 1
                if not any(build(b, c, d, seed)[0] == "ok" for seed in range(tries)): left.append((b, c, d))
        print(f"up to b = {b}: {n} sizes, all built and checked in fractions except {left}  [{time.time()-t0:.0f} s]", flush=True)


if __name__ == "__main__":
    if sys.argv[1] == "scan": scan(int(sys.argv[2]), int(sys.argv[3])); sys.exit()
    if sys.argv[1] == "random":
        k, lo, hi = map(int, sys.argv[2:5]); random.seed(1); jobs = []
        while len(jobs) < k:
            b = random.randint(lo, hi); c = random.randint(b, 2*b); d = random.randint(-(-7*c//2), (b-7)*c//2); jobs.append((b, c, d))
    else: jobs = [tuple(map(int, x.split(","))) for x in sys.argv[1:]]
    for b, c, d in jobs:
        t0 = time.time()
        for seed in range(200):                                  # other free constants, other random pairings
            r = build(b, c, d, seed, full=b*c*d < 3*10**6)
            if r[0] == "ok": break
        print(f"{b} x {c} x {d}: " + (f"code; an atom meets at most {r[1]:.3f} d atoms" + (f"; state checked, error {r[2]:.0e}" if len(r) > 2 else "") if r[0] == "ok" else r) + f"  [{time.time()-t0:.0f} s]", flush=True)
