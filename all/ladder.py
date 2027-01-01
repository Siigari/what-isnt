"""2 x 2 x m x (2m-1), proven to exist with integers (idea of the second Claude: states that are real in the magic basis of AB; this program and its starting points are independent of its certify.py).
Unknown: real x[mu, k, r], mu = 0..3 (magic basis), k < c, r < d. P_(mu nu) = x_mu x_nu'. Equations: P_(mu nu) symmetric for mu < nu (AC and BC even), sum P_(mu mu) = (d/c) 1, tr P_(mu nu) = (d/4) delta (AB even), sum x_mu' x_mu = 1 (D even).
Same contraction argument as exact_cert.py."""
import sys, time, numpy as np; from fractions import Fraction as Q; from math import isqrt
def up(num, den): return Q(isqrt(num * (1 << 80) // den) + 1, 1 << 40)
def forms(c, d):                                                          # rows, cols, values (integers), pointer, constants: y' K y = const, K symmetric, scaled so that all entries are integers
    ix = lambda mu, k, r: (mu * c + k) * d + r; K, C = [], []
    def add(terms, const):                                               # sum of v y_i y_j
        q = {}
        for i, j, v in terms: q[i, j] = q.get((i, j), 0) + v; q[j, i] = q.get((j, i), 0) + v
        K.append({t: v for t, v in q.items() if v}); C.append(2 * const)
    for mu in range(4):
        for nu in range(mu + 1, 4):
            for k in range(c):
                for l in range(k + 1, c): add([(ix(mu, k, r), ix(nu, l, r), 1) for r in range(d)] + [(ix(mu, l, r), ix(nu, k, r), -1) for r in range(d)], Q(0))
    for k in range(c):
        for l in range(k, c): add([(ix(mu, k, r), ix(mu, l, r), 1) for mu in range(4) for r in range(d)], Q(d, c) if k == l else Q(0))
    for mu in range(4):
        for nu in range(mu, 4):
            if mu < nu: add([(ix(mu, k, r), ix(nu, k, r), 1) for k in range(c) for r in range(d)], Q(0))
            elif mu < 3: add([(ix(mu, k, r), ix(mu, k, r), 1) for k in range(c) for r in range(d)] + [(ix(mu + 1, k, r), ix(mu + 1, k, r), -1) for k in range(c) for r in range(d)], Q(0))
    for r in range(d):
        for s in range(r, d):
            if (r, s) != (d - 1, d - 1): add([(ix(mu, k, r), ix(mu, k, s), 1) for mu in range(4) for k in range(c)], Q(int(r == s)))   # the last one follows: both sums have trace d
    return K, C
def run(m, d=None, seeds=60, qx=30, qm=30):
    t0 = time.time(); c = m; d = d or 2 * m - 1; K, C = forms(c, d); M = len(K); n = 4 * c * d; R, S, V, P = [], [], [], [0]
    for q in K:
        for (i, j), v in q.items(): R.append(i); S.append(j); V.append(v)
        P.append(len(R))
    R, S, V = np.array(R), np.array(S), np.array(V, np.int64); E = np.repeat(np.arange(M), np.diff(P)); cf = np.array([float(t) for t in C]); flat = E * n + R
    def Jac(y): return np.bincount(flat, 2. * V * y[S], M * n).reshape(M, n)
    ok = False
    for seed in range(seeds):
        y = np.random.default_rng(1000 * m + seed).normal(size=n); y *= (d / (y @ y)) ** .5; lam = 1e-1; J = Jac(y); F = J @ y / 2 - cf; f = F @ F
        for it in range(150):
            A = J @ J.T; A[np.diag_indices(M)] += lam; y2 = y - J.T @ np.linalg.solve(A, F); J2 = Jac(y2); F2 = J2 @ y2 / 2 - cf; f2 = F2 @ F2
            if f2 < f: y, J, F, f, lam = y2, J2, F2, f2, max(lam * .2, 1e-14)
            else: lam *= 6
            if f < 1e-25 or lam > 1e7: break
        if f < 1e-22: ok = True; break
    if not ok: print(m, d, 'no start worked, %d tried, %.0f s' % (seeds, time.time() - t0), flush=True); return False
    low = max(np.linalg.eigvalsh(J @ J.T)[0], 0) ** .5; X = 1 << qx; yi = np.rint(y * X).astype(np.int64); Ji = np.zeros((M, n), np.int64); np.add.at(Ji, (E, R), 2 * V * yi[S]); Jf = Ji / X
    Mi = np.rint(Jf.T @ np.linalg.solve(Jf @ Jf.T, np.eye(M)) * (1 << qm)).astype(np.int64); hi = Mi >> 15; lo = Mi - (hi << 15); assert int(np.abs(Ji).max()) * int(max(np.abs(hi).max(), np.abs(lo).max())) * n < 2 ** 62
    blocks = np.array_split(np.arange(M), max(1, M // 400)); e2 = 0; one = 1 << (qx + qm)
    for a in blocks:                                                      # J M - 1, exactly, in blocks of rows
        H, L = Ji[a] @ hi, Ji[a] @ lo; H[np.arange(len(a)), a] -= one >> 15       # one is a multiple of 2^15
        h2 = L >> 15; L -= h2 << 15; H += h2                              # value = H 2^15 + L, 0 <= L < 2^15
        big = np.abs(H).max(); assert big < 2 ** 31; e2 += (int((H * H).sum(1).astype(object).sum()) << 30) + (int((H * L).sum(1).astype(object).sum()) << 16) + int((L * L).sum(1).astype(object).sum())
    f2 = Q(0); yo = yi.astype(object)
    for k in range(M): nz = np.nonzero(Ji[k])[0]; f2 += (Q(int((Ji[k][nz].astype(object) * yo[nz]).sum()), 2 * X * X) - C[k]) ** 2
    b2 = int((np.abs(Mi).astype(object) ** 2).sum(1).sum()); f, e, b = up(f2.numerator, f2.denominator), up(e2, one * one), up(b2, 1 << (2 * qm)); co = up(int((V * V).sum()), 1); r = 2 * f; ct = e + 2 * co * b * b * r; good = f + e * r + co * b * b * r * r <= r and ct < 1
    print('2 x 2 x %d x %d' % (c, d), 'PROVEN' if good else 'not decided', 'conditions', M, 'unknowns', n, 'start', seed, 'smallest singular value %.1e' % low, '|F0| %.1e |JM-1| %.1e |M| %.0f contraction %.1e' % (f, e, b, ct), '%.0f s' % (time.time() - t0), flush=True); np.save('seeds/ladder-%d-%d.npy' % (c, d), y); return good
if __name__ == '__main__': [run(*[int(v) for v in a.split(',')]) for a in sys.argv[1:]]
