"""THREE ROWS, the starting pieces.  Even splittings of C^3 x C^c with one more property, so that a block of three_block.py can be added again and again:
kind 1: one spin with N = 3c levels, |j> and |-j> have no component in row 0.     kind 3: three spins with N = c levels, |j>, |-j> of spin u have no component in row u.
Unknown: the unitary V: (spin j) x C^k -> C^3 x C^c with those entries set to 0. Equations: V V+ = 1 and both partial traces of V J_i V+ equal to 0, i = x, y, z.
Contraction argument as in exact_cert.py. Here everything is computed in double precision and every rounding error is bounded beforehand (|fl(sum of n products) - sum| <= n u/(1 - n u) sum of |products|, u = 2^-53);
the bounds below are generous. Norms get the factor 1 + 1e-7, enough for sums of 4e7 squares. The term 40 u |J| uses that every spin matrix has at most two entries in a column. The square roots in J_x, J_y are rounded too; a relative error of 2u in them is part of the constants 8(n+20) and 40.   python three_base.py 1,c   or   3,N"""
import sys, time, numpy as np; u_ = 2. ** -53
def spin(N, k):
    j = (N - 1) / 2; m = j - np.arange(N); up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1) / j; I = np.eye(k); return [np.kron(a, I) for a in ((up + up.T) / 2, (up - up.T) / 2j, np.diag(m / j))]      # level i, copy u -> i k + u; divided by j
def tl(n):                                                                # traceless hermitian matrices: (row, col, value) lists
    B = []
    for i in range(n):
        for l in range(i + 1, n): B.append([(i, l, 1), (l, i, 1)]); B.append([(i, l, -1j), (l, i, 1j)])
    return B + [[(i, i, 1), (i + 1, i + 1, -1)] for i in range(n - 1)]
class Sys:
    def __init__(s, kind, c):
        s.kind, s.c = kind, c; s.k = 1 if kind == 1 else 3; s.N = 3 * c // s.k; n = s.n = 3 * c; s.G = [np.eye(n)] + spin(s.N, s.k); s.ops = []
        for t in tl(n): s.ops.append((0, t, 0.))
        s.ops.append((0, [(i, i, 1) for i in range(n)], float(n)))
        for g in (1, 2, 3):
            for t in tl(3): s.ops.append((g, [(a * c + x, b * c + x, v) for a, b, v in t for x in range(c)], 0.))
            for t in tl(c): s.ops.append((g, [(x * c + a, x * c + b, v) for a, b, v in t for x in range(3)], 0.))
        s.M = len(s.ops); s.cst = np.array([o[2] for o in s.ops]); s.g = np.array([o[0] for o in s.ops]); s.E = np.concatenate([[e] * len(o[1]) for e, o in enumerate(s.ops)]); s.A = np.array([t[0] for o in s.ops for t in o[1]]); s.B = np.array([t[1] for o in s.ops for t in o[1]]); s.v = np.array([t[2] for o in s.ops for t in o[1]], complex)
        free = np.ones((n, n), bool)
        for u in range(s.k):
            for lev in (0, s.N - 1): free[(0 if kind == 1 else u) * c:(1 if kind == 1 else u + 1) * c, lev * s.k + u] = False
        s.free = free.ravel(); s.idx = np.nonzero(s.free)[0]; s.m = 2 * len(s.idx); s.co = np.sqrt(2 * sum(len(o[1]) * np.linalg.norm(s.G[o[0]]) ** 2 for o in s.ops)) * (1 + 1e-7)
    def V(s, y): h = s.m // 2; V = np.zeros(s.n * s.n, complex); V[s.idx] = y[:h] + 1j * y[h:]; return V.reshape(s.n, s.n)
    def F(s, y):
        V = s.V(y); X = [V @ G for G in s.G]; Q = np.array([x @ V.conj().T for x in X]); f = np.zeros(s.M); np.add.at(f, s.E, (s.v * Q[s.g[s.E], s.B, s.A]).real); return f - s.cst, X          # Tr(O V G V+) = sum O[a, b] (V G V+)[b, a]
    def J(s, X):
        n = s.n; out = np.zeros((s.M, n * n), complex); rows = s.E * n + s.A                                                       # row e: 2 (O V G)[a, :] = 2 sum O[a, b] X[b, :]
        tmp = out.reshape(s.M * n, n); X = np.array(X); np.add.at(tmp, rows, 2 * s.v[:, None] * X[s.g[s.E], s.B]); out = out[:, s.idx]; return np.concatenate([out.real, out.imag], 1)
def run(kind, c, seeds=12):
    t0 = time.time(); S = Sys(kind, c); n = S.n; ok = False
    for seed in range(seeds):
        rng = np.random.default_rng(seed); U = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0].ravel()[S.idx]; y = np.concatenate([U.real, U.imag]); lam = 1e-1; f, X = S.F(y); q = f @ f; J = S.J(X)
        for _ in range(120):
            A = J @ J.T; A[np.diag_indices(S.M)] += lam; y2 = y - J.T @ np.linalg.solve(A, f); f2, X2 = S.F(y2); q2 = f2 @ f2
            if q2 < q: y, f, q, lam = y2, f2, q2, max(lam * .15, 1e-14); J = S.J(X2)
            else: lam *= 6
            if q < 1e-25 or lam > 1e6: break
        if q < 1e-20: ok = True; break
    name = ('3 x %d, one spin with %d levels' if kind == 1 else '3 x %d, three spins with %d levels') % (c, S.N)
    if not ok: print(name, 'no start worked, best %.0e, %.0f s' % (q, time.time() - t0), flush=True); return False
    f, X = S.F(y); J = S.J(X); W = np.linalg.solve(J @ J.T, J).T; T = J @ W; T[np.diag_indices(S.M)] -= 1; V = S.V(y); aV = abs(V); Q = np.array([aV @ abs(G) @ aV.T for G in S.G]); Sk = np.zeros(S.M); np.add.at(Sk, S.E, 2 * abs(Q[S.g[S.E], S.B, S.A])); aX = np.array([aV @ abs(G) for G in S.G])
    Jabs = 2 * np.sqrt(sum(len(o[1]) * 0 for o in S.ops) + (aX[S.g[S.E], S.B] ** 2).sum()) * 2                                                                                      # >= Frobenius norm of the sums of absolute values
    fb = np.linalg.norm(f) + 8 * (n + 20) * u_ * np.linalg.norm(Sk) + 1e-15; w = np.linalg.norm(W) * (1 + 1e-7); nJ = np.linalg.norm(J) * (1 + 1e-7); e = np.linalg.norm(T) * (1 + 1e-7) + 4 * (S.m + 20) * u_ * nJ * w + 40 * u_ * Jabs * w; r = 2 * fb; ct = e + 2 * S.co * w * w * r; good = fb + e * r + S.co * w * w * r * r <= r and ct < 1
    Z = (V @ np.kron(np.diag((S.N - 1) / 2 - np.arange(S.N)), np.eye(S.k)) @ V.conj().T).reshape(3, c, 3, c); low = 1 / np.linalg.norm(W, 2)
    print(name, 'PROVEN' if good else 'not decided', 'equations', S.M, 'unknowns', S.m, 'start', seed, 'smallest singular value %.1e' % low, '|F| <= %.0e |JM-1| <= %.0e contraction %.0e' % (fb, e, ct), '| J_z marginals %.0e' % max(abs(np.einsum('acbc->ab', Z)).max(), abs(np.einsum('cacb->ab', Z)).max()), '%.0f s' % (time.time() - t0), flush=True); np.save('seeds/three-%d-%d.npy' % (kind, c), y); return good
if __name__ == '__main__': [run(*[int(v) for v in a.split(',')]) for a in sys.argv[1:]]
