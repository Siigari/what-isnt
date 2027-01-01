"""2 x 2 x m x (2m - 1): one spin with 2m levels on C^2 x C^m, all partial traces of J_x, J_y, J_z equal to 0. The splitting V commutes with time reversal (see sp_cert.py), so it is given by the images w of |j>, ..., |1/2>: 4 m^2 real unknowns.
Equations (independent at every solution found): V V+ = 1 on S_xy x 1 and A_xy x sigma_a, Tr_qubit V J_i V+ = 0 on A_xy, Tr_C V J_i V+ = 0 on sigma_a: together 2m^2 - m + 3m(m-1)/2 + 9.
Contraction argument in double precision with every rounding error bounded beforehand, as in three_base.py (with the same remarks about the constants).     python two_qubits.py m m m ..."""
import sys, time, numpy as np; u_ = 2. ** -53
class Sys:
    def __init__(s, c):
        N = 2 * c; j = (N - 1) / 2; m = j - np.arange(N); up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1) / j; s.c, s.n, s.m = c, N, 4 * c * c; s.G = np.array([np.eye(N), (up + up.T) / 2, (up - up.T) / 2j, np.diag(m / j)]); sg = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]
        E, A, B, v, g, cst = [], [], [], [], [], []; e = 0
        def op(G, t, z):
            nonlocal e
            for a, b, w in t: E.append(e); A.append(a); B.append(b); v.append(w)
            g.append(G); cst.append(z); e += 1
        for x in range(c):
            for y in range(x, c): op(0, [(p * c + a, p * c + b, 1) for p in (0, 1) for a, b in {(x, y), (y, x)}], 2. * (x == y))
            for y in range(x + 1, c):
                for S in sg: op(0, [(p * c + a, q * c + b, z * 1j * S[p, q]) for p in (0, 1) for q in (0, 1) if S[p, q] != 0 for a, b, z in ((x, y, 1), (y, x, -1))], 0.)
        for G in (1, 2, 3):
            for x in range(c):
                for y in range(x + 1, c): op(G, [(p * c + a, p * c + b, 1j * z) for p in (0, 1) for a, b, z in ((x, y, 1), (y, x, -1))], 0.)
            for S in sg: op(G, [(p * c + x, q * c + x, S[p, q]) for p in (0, 1) for q in (0, 1) if S[p, q] != 0 for x in range(c)], 0.)
        s.M = e; s.E, s.A, s.B, s.v, s.g, s.cst = np.array(E), np.array(A), np.array(B), np.array(v, complex), np.array(g), np.array(cst); s.sign = (-1.) ** np.arange(c)
        s.co = 2 * np.sqrt(2 * sum(np.linalg.norm(s.G[s.g[e]]) ** 2 * n for e, n in zip(*np.unique(s.E, return_counts=True)))) * (1 + 1e-7)          # each V entry is +- one unknown, each unknown sits in two entries
    def V(s, y):                                                          # columns level 0 ... 2c-1; level N-1-i = (-1)^i T w_i, T w = (-conj w_1, conj w_0)
        c = s.c; w = (y[:2 * c * c] + 1j * y[2 * c * c:]).reshape(2 * c, c); T = np.concatenate([-w[c:].conj(), w[:c].conj()]) * s.sign; return np.concatenate([w, T[:, ::-1]], 1)
    def F(s, y): V = s.V(y); X = V @ s.G; Q = X @ V.conj().T; f = np.zeros(s.M); np.add.at(f, s.E, (s.v * Q[s.g[s.E], s.B, s.A]).real); return f - s.cst, X
    def J(s, X):                                                          # d f = 2 Re <dV, O V G>; dV = (dw, sign T dw reversed)
        c, N = s.c, s.n; out = np.zeros((s.M * N, N), complex); np.add.at(out, s.E * N + s.A, 2 * s.v[:, None] * X[s.g[s.E], s.B]); out = out.reshape(s.M, N, N); a, b = out[:, :, :c], out[:, :, :c - 1:-1] * s.sign       # b[e, row, i] belongs to T w_i
        re = a.real + np.concatenate([b[:, c:].real, -b[:, :c].real], 1); im = a.imag + np.concatenate([-b[:, c:].imag, b[:, :c].imag], 1); return np.concatenate([re.reshape(s.M, -1), im.reshape(s.M, -1)], 1)
def run(c, seeds=60):
    t0 = time.time(); S = Sys(c); n = S.n; ok = False
    for seed in range(seeds):
        y = np.random.default_rng(seed).normal(size=S.m); y *= (c / (y @ y)) ** .5; lam = 1e-1; f, X = S.F(y); q = f @ f; J = S.J(X)
        for _ in range(150):
            A = J @ J.T; A[np.diag_indices(S.M)] += lam; y2 = y - J.T @ np.linalg.solve(A, f); f2, X2 = S.F(y2); q2 = f2 @ f2
            if q2 < q: y, f, q, lam = y2, f2, q2, max(lam * .15, 1e-14); J = S.J(X2)
            else: lam *= 6
            if q < 1e-24 or lam > 1e6: break
        if q < 1e-20: ok = True; break
    if not ok: print('2 x 2 x %d x %d' % (c, 2 * c - 1), 'no start worked, best %.0e, %.0f s' % (q, time.time() - t0), flush=True); return False
    f, X = S.F(y); J = S.J(X); W = np.linalg.solve(J @ J.T, J).T; T = J @ W; T[np.diag_indices(S.M)] -= 1; V = S.V(y); aV = abs(V); aX = aV @ abs(S.G); Q = aX @ aV.T; Sk = np.zeros(S.M); np.add.at(Sk, S.E, 2 * abs(Q[S.g[S.E], S.B, S.A])); Jabs = 8 * np.sqrt((aX[S.g[S.E], S.B] ** 2).sum())
    fb = np.linalg.norm(f) + 8 * (n + 20) * u_ * np.linalg.norm(Sk) + 1e-15; w = np.linalg.norm(W) * (1 + 1e-7); nJ = np.linalg.norm(J) * (1 + 1e-7); e = np.linalg.norm(T) * (1 + 1e-7) + 4 * (S.m + 20) * u_ * nJ * w + 40 * u_ * Jabs * w; r = 2 * fb; ct = e + 2 * S.co * w * w * r; good = fb + e * r + S.co * w * w * r * r <= r and ct < 1
    miss = abs(V @ V.conj().T - np.eye(n)).max()                          # every condition, also those that hold by symmetry
    for G in S.G[1:]: Z = (V @ G @ V.conj().T).reshape(2, c, 2, c); miss = max(miss, abs(np.einsum('acbc->ab', Z)).max(), abs(np.einsum('cacb->ab', Z)).max())
    print('2 x 2 x %d x %d' % (c, 2 * c - 1), 'PROVEN' if good else 'not decided', 'equations', S.M, 'unknowns', S.m, 'start', seed, '|F| <= %.0e |JM-1| <= %.0e contraction %.0e | all conditions measured: %.0e' % (fb, e, ct, miss), '%.0f s' % (time.time() - t0), flush=True); return bool(good)
if __name__ == '__main__': sys.exit(not all([run(int(a)) for a in sys.argv[1:]]))
