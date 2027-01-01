"""2344, 2345, 2346, 2447: existence by whole numbers, like exact_cert.py, after the structure forced by the size rule has been built in.
Real unknowns y (integers / 2^24). Conditions q_k(y) = y' K_k y - c_k = 0 with rational symmetric K_k. Same argument: F0 = q(y0), J = 2 K y0, B close to a right inverse, |Q(h)| <= c |h|^2 with c^2 = sum |K_k|^2 (Frobenius)."""
import sys, itertools, numpy as np
from fractions import Fraction as Q
from math import prod, isqrt
from exact_cert import basis
from symm import sets
def up(num, den): return Q(isqrt(num * (1 << 80) // den) + 1, 1 << 40)
def prove(name, K, c, y0, qx=22, qb=28, big=False):    # K: list of dicts {(i, j): integer}, symmetric; c: list of Fractions; y0: floats close to a solution
    m = len(y0); X = 1 << qx; Bq = 1 << qb; den = 1
    for t in c: den = den * t.denominator // np.gcd(den, t.denominator)
    def FJ(y): J = np.zeros((len(K), m)); [J.__setitem__((k, i), J[k, i] + 2 * v * y[j]) for k, q in enumerate(K) for (i, j), v in q.items()]; return J @ y / 2 - np.array([float(t) for t in c]), J
    for _ in range(6): F, J = FJ(y0); y0 = y0 - J.T @ np.linalg.solve(J @ J.T, F)
    yi = np.rint(y0 * X).astype(np.int64); J = np.zeros((len(K), m), np.int64)
    for k, q in enumerate(K):
        for (i, j), v in q.items(): J[k, i] += 2 * v * int(yi[j])
    f2 = Q(0); [f2 := f2 + (Q(int((J[k].astype(object) * yi.astype(object)).sum()), 2 * X * X) - c[k]) ** 2 for k in range(len(K))]; Jf = J / X; B = np.rint(Jf.T @ np.linalg.inv(Jf @ Jf.T) * Bq).astype(np.int64); hi = B >> 14; lo = B - (hi << 14); assert big or int(np.abs(J).max()) * int(max(np.abs(hi).max(), np.abs(lo).max())) * m < 2 ** 62, 'would overflow'; H, L = (J.astype(object).dot(hi.astype(object)), J.astype(object).dot(lo.astype(object))) if big else ((J @ hi).astype(object), (J @ lo).astype(object)); one = 1 << (qx + qb); e2 = 0
    for k in range(len(K)): r = H[k] * (1 << 14) + L[k]; r[k] -= one; e2 += int((r * r).sum())
    b2 = int((B.astype(object) ** 2).sum()); f, e, b = up(f2.numerator, f2.denominator), up(e2, one * one), up(b2, Bq * Bq); co = up(sum(v * v for q in K for v in q.values()), 1); r = 2 * f; ok = f + e * r + co * b * b * r * r <= r and e + 2 * co * b * b * r < 1
    print(name, 'PROVEN' if ok else 'NOT DECIDED', 'conditions', len(K), 'real unknowns', m, '|F0| <= %.1e |JB-1| <= %.1e |B| <= %.0f contraction %.1e' % (f, e, b, e + 2 * co * b * b * r), flush=True); return ok
def hermitian(terms, n):                    # sum of coefficient (re, im) at (s, t), hermitian, as a real symmetric form on (x, y) with z = x + i y
    q = {}
    for (s, t), (re, im) in terms.items():
        for (i, j), v in (((s, t), re), ((n + s, n + t), re), ((s, n + t), -im), ((n + s, t), im)):
            if v: q[i, j] = q.get((i, j), 0) + v
    return {k: v for k, v in q.items() if v}
def structured(D, drop, cols, w=(None,) * 4):      # z = sum over free coordinates of integer columns; w: squared scale of the levels of a part (levels are divided by sqrt w)
    n = len(cols); K, c = [], []; idx = list(itertools.product(*[range(d) for d in D])); col = {t: [] for t in idx}
    for k, C in enumerate(cols): [col[t].append((k, v)) for t, v in C.items()]
    wt = lambda p, i: 1 if w[p] is None else w[p][i]
    for T in sorted({T for S in sets(D) for r in range(1, len(S) + 1) for T in itertools.combinations(sorted(S), r)}):
        if T in drop: continue
        for combo in itertools.product(*[basis(D[t]) for t in T]):
            q = {}
            for terms in itertools.product(*combo):
                re, im = 1, 0; ch = {}
                for t, (i, j, a, b) in zip(T, terms): re, im = re * a - im * b, re * b + im * a; ch[t] = (i, j); g = wt(t, i) if i == j else 1; re, im = re * g, im * g
                for rest in itertools.product(*[range(D[p]) for p in range(4) if p not in T]):
                    it = iter(rest); s, t2, g = [], [], 1
                    for p in range(4):
                        if p in ch: s.append(ch[p][0]); t2.append(ch[p][1])
                        else: l = next(it); s.append(l); t2.append(l); g *= wt(p, l)
                    for k1, v1 in col[tuple(s)]:
                        for k2, v2 in col[tuple(t2)]: o = q.get((k1, k2), (0, 0)); q[k1, k2] = (o[0] + g * v1 * v2 * re, o[1] + g * v1 * v2 * im)
            K.append(hermitian(q, n)); c.append(Q(0))
    q = {}
    for t in idx:
        g = prod(wt(p, t[p]) for p in range(4))
        for k1, v1 in col[t]:
            for k2, v2 in col[t]: o = q.get((k1, k2), (0, 0)); q[k1, k2] = (o[0] + g * v1 * v2, 0)
    K.append(hermitian(q, n)); c.append(Q(1)); return K, c
def start(z, D, cols, w=(None,) * 4):
    M = np.zeros((prod(D), len(cols))); idx = {t: i for i, t in enumerate(itertools.product(*[range(d) for d in D]))}
    for k, C in enumerate(cols):
        for t, v in C.items(): M[idx[t], k] = v * np.sqrt(prod(1 if w[p] is None else w[p][t[p]] for p in range(4)))
    y, res, *_ = np.linalg.lstsq(M.astype(complex), z, rcond=None); print('   fits the structure to %.0e' % np.abs(M @ y - z).max()); return np.concatenate([y.real, y.imag])
if __name__ == '__main__':
    name = sys.argv[1]; D = tuple(int(x) for x in name)
    if name in ('2345', '2346', '2447'):
        q = np.load('red-%s.npz' % name); z = q['L'] @ q['y']; a, b, c, d = D; w = (None,) * 4
        if name == '2346': cols = [{t: 1} for t in itertools.product(*[range(k) for k in D])]
        if name == '2447': bc = [{(i, j): 1} for i in range(4) for j in range(4) if i != j] + [{(0, 0): 1, (2, 2): -1}, {(1, 1): 1, (3, 3): -1}]; cols = [{(x, i, j, y): v for (i, j), v in C.items()} for x in range(a) for y in range(d) for C in bc]
        if name == '2345':
            w = (None, (1, 2, 1), (3, 1, 1, 3), None)      # B: 1, 0, -1; C: 3/2, 1/2, -1/2, -3/2. taken out: 3 (-1,3/2) - 2 (0,1/2) + (1,-1/2) and (-1,1/2) - 2 (0,-1/2) + 3 (1,-3/2)
            used = {(2, 0), (1, 1), (0, 2), (2, 1), (1, 2), (0, 3)}; bc = [{(i, j): 1} for i in range(3) for j in range(4) if (i, j) not in used] + [{(2, 0): 1, (0, 2): -3}, {(1, 1): 1, (0, 2): 2}, {(1, 2): 1, (2, 1): 2}, {(0, 3): 1, (2, 1): -3}]; cols = [{(x, i, j, y): v for (i, j), v in C.items()} for x in range(a) for y in range(d) for C in bc]
        K, c = structured(D, [(1,), (2,)], cols, w); prove(name, K, c, start(z, D, cols, w), **dict(qx=32, qb=34, big=True))
    else:                                   # 2344: only 24 entries, all conditions on them, one independent set of them is solved, the others are combinations
        from tiny_system import conditions; best = None
        for s in (2, 3, 1):            # 2 is the state the paper uses
            q = np.load('tiny-2344-%d.npz' % s); K, c, pick, ok = conditions(q['V'], D)
            if ok and prove(name + ' (24 entries, version %d)' % s, [K[i] for i in pick], [c[i] for i in pick], np.concatenate([q['z'].real, q['z'].imag])): break
