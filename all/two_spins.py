"""2 x 2 x 6 x 9, 2 x 2 x 6 x 10 and 2 x 2 x 9 x 15:  k = 2c - d > 1 copies of a spin with N = 2c/k levels on C^2 x C^c, all partial traces of J_x, J_y, J_z equal to 0.  Proven with integers.
V commutes with time reversal, so it is fixed by the images w of the states with m > 0: c vectors in C^2 x C^c, 4 c^2 real numbers.  Equations: V V+ = 1 (2c^2 - c), (AC) Tr_B V J_i V+ = 0 (3c(c-1)/2), (AB) Tr_C V J_i V+ = 0 (9).
At the solutions q = k(k+1)/2 - 1 combinations of them are dependent.  So the (AC) equations get slack:  F(y) = Y eta  with a fixed matrix Y, eta in R^q.  This system is regular, and the contraction argument (see spin_cert.py) gives an exact zero (y*, eta*).
Then eta* = 0, for this reason.  V* is exactly unitary, so P = (N + 1 + sum_i sigma_i x 2 J_i') / 2N  on A x BC is an exact projector of rank 2c + k (the larger total spin).  Its blocks with respect to B are p, q, s, and Tr_B P = p + s = 1 + 1/N - E, where E is linear in eta*.
P^2 = P gives pq = q(1 - s) = q(p - 1/N + E).  If p e = e, then by induction p q^i e = (1 - i/N) q^i e + sum_(l=1..i) q^l E q^(i-l) e, and so (1 - s) q^(N-1) e = sum_(l=0..N-1) q^l E q^(N-1-l) e.  If also s f = f, then
        f+ ( sum_l q^l E q^(N-1-l) ) e = 0,
k x k linear equations for eta*.  They are injective at V0, by a margin that is much larger than what the step from V0 to V* can change.  (The identity is due to the second Claude; this program was written separately.)      python two_spins.py 6,9 6,10 9,15"""
import sys, time, numpy as np; from fractions import Fraction as Q; from math import isqrt; from spin_cert import QK, up, arrays, spin
def system(c, N):
    n = 2 * c; k = n // N; one = 1 << QK; G = [{(i, i): (one, 0) for i in range(n)}] + list(spin(N, k)); h = N // 2
    ix = lambda s, x, i, u, im: ((s * c + x) * c + i * k + u) * 2 + im   # column (level i, copy u), i < h, is free; level N-1-i is (-1)^i T (level i), T(e0 x v) = e1 x conj v, T(e1 x v) = - e0 x conj v
    def ent(row, col):                                                   # V[row, col]: signs and indices of the real and the imaginary part
        s, x = divmod(row, c); i, u = divmod(col, k)
        if i < h: return (1, ix(s, x, i, u, 0)), (1, ix(s, x, i, u, 1))
        i2 = N - 1 - i; g = (-1 if i2 % 2 else 1) * (1 if s == 1 else -1); return (g, ix(1 - s, x, i2, u, 0)), (-g, ix(1 - s, x, i2, u, 1))
    sg = [[(0, 1, 1, 0), (1, 0, 1, 0)], [(0, 1, 0, -1), (1, 0, 0, 1)], [(0, 0, 1, 0), (1, 1, -1, 0)]]; ops = []
    for x in range(c):
        for y in range(x, c): ops.append(([(s * c + p, s * c + q, 1, 0) for s in (0, 1) for p, q in ({(x, y), (y, x)})], 0, 2 if x == y else 0, None))
        for y in range(x + 1, c):
            for S in sg: ops.append(([(s * c + p, t * c + q, -b * z, a * z) for s, t, a, b in S for p, q, z in ((x, y, 1), (y, x, -1))], 0, 0, None))
    for g in (1, 2, 3):
        for x in range(c):
            for y in range(x + 1, c): ops.append(([(s * c + p, s * c + q, 0, z) for s in (0, 1) for p, q, z in ((x, y, 1), (y, x, -1))], g, 0, (g - 1, x, y)))
        for S in sg: ops.append(([(s * c + x, t * c + x, a, b) for s, t, a, b in S for x in range(c)], g, 0, None))
    K = []
    for O, g, _, _ in ops:                                               # y' K y = 2 Tr(O V G V+), G[1..3] = 2 J
        q = {}
        for r2, r, a1, b1 in O:
            for (p, t), (a2, b2) in G[g].items():
                re, im = a1 * a2 - b1 * b2, a1 * b2 + b1 * a2; (s1, i1), (s2, i2) = ent(r, p); (s3, i3), (s4, i4) = ent(r2, t)
                for sa, ia, sb, ib, v in ((s1, i1, s3, i3, re), (s2, i2, s4, i4, re), (s2, i2, s3, i3, -im), (s1, i1, s4, i4, im)):
                    if v: w = sa * sb * v; q[ia, ib] = q.get((ia, ib), 0) + w; q[ib, ia] = q.get((ib, ia), 0) + w
        K.append({t: v for t, v in q.items() if v})
    return K, [2 * t[2] for t in ops], [t[3] for t in ops], 4 * c * c, ent, G
def run(c, d, seeds=60, qx=36, qm=36, qy=20):
    t0 = time.time(); k = 2 * c - d; N = 2 * c // k; assert 2 * c % k == 0 and N % 2 == 0; n = 2 * c; K, cs, ac, m, ent, G = system(c, N); R, C, V, Vi, P = arrays(K); M = len(K); E = np.repeat(np.arange(M), np.diff(P)); cf = np.array(cs, float); flat = E * m + R; name = '2 x 2 x %d x %d' % (c, d)
    def FJ(y): J = np.bincount(flat, 2 * V * y[C], M * m).reshape(M, m); return J @ y / 2 - cf, J
    ok = False
    for seed in range(seeds):
        y = np.random.default_rng(seed).normal(size=m); y *= (n / (2 * (y @ y))) ** .5; lam = 1e-1; F, J = FJ(y); f = F @ F
        for _ in range(300):
            st = J.T @ np.linalg.solve(J @ J.T + lam * np.eye(M), F); F2, J2 = FJ(y - st); f2 = F2 @ F2
            if f2 < f: y, F, J, f, lam = y - st, F2, J2, f2, max(lam * .2, 1e-13)
            else: lam *= 5
            if f < 1e-25 or lam > 1e6: break
        if f < 1e-22: ok = True; break
    if not ok: print(name, 'no start worked', flush=True); return False
    X = 1 << qx; yi = [int(v) for v in np.rint(y * X)]; y = np.array(yi, float) / X; F, Jn = FJ(y)
    U, sv, _ = np.linalg.svd(Jn); nq = int((sv < 1e-7).sum()); assert nq == k * (k + 1) // 2 - 1 and sv[-nq - 1] > 1e-3; free = np.array([a is not None for a in ac])
    Yi = np.rint(np.where(free[:, None], U[:, M - nq:], 0) * 2 ** qy).astype(int); Y = Yi / 2. ** qy                                                                      # the slack, only in the (AC) equations
    sJ = 1 << (QK + qx); J = np.zeros((M, m + nq), object); J[:] = 0
    for e, i, j, v in zip(E, R, C, Vi): J[e, i] += 2 * v * yi[j]
    y0 = np.array(yi, object); f2 = 0
    for e in range(M): t = int(J[e, :m].dot(y0)) - 2 * cs[e] * sJ * X; f2 += t * t
    for e in range(M):
        for t in range(nq): J[e, m + t] = -int(Yi[e, t]) * (sJ >> qy)
    f = up(f2, (2 * sJ * X) ** 2); Jf = np.array(J / sJ, float); Mi = np.rint(Jf.T @ np.linalg.inv(Jf @ Jf.T) * (1 << qm)); Mi = np.array([[int(v) for v in r] for r in Mi], object); T = J.dot(Mi); one = sJ << qm
    for i in range(M): T[i, i] -= one
    e = up(sum(int(v) ** 2 for v in T.ravel()), one * one); mm = up(sum(int(v) ** 2 for v in Mi.ravel()), 1 << (2 * qm)); co = up(sum(v * v for v in Vi), 1 << (2 * QK)); y2 = up(sum(v * v for v in yi), X * X)
    eta = 8 * Q(isqrt(len(Vi)) + 1, 1 << QK); f += eta * y2 * y2; e += 2 * eta * y2 * mm; co += eta; r = 2 * f; ct = e + 2 * co * mm * mm * r; good = f + e * r + co * mm * mm * r * r <= r and ct < 1; rad = float(mm * r)                # |y* - y0| <= rad
    # now eta* = 0
    W = np.array([[(lambda a, b: a[0] * y[a[1]] + 1j * b[0] * y[b[1]])(*ent(r_, p)) for p in range(n)] for r_ in range(n)]); sig = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]]); Gf = np.zeros((3, n, n), complex)
    for g in range(3):
        for (p, q), (a, b) in G[g + 1].items(): Gf[g, p, q] = (a + 1j * b) / 2 ** QK
    Gp = W @ Gf @ W.conj().T; Pr = ((N + 1) * np.eye(2 * n) + sum(np.kron(sig[g], Gp[g]) for g in range(3))) / (2 * N); B = Pr.reshape(2, 2, c, 2, 2, c).transpose(1, 0, 2, 4, 3, 5); p, q, s = B[0, :, :, 0].reshape(n, n), B[0, :, :, 1].reshape(n, n), B[1, :, :, 1].reshape(n, n)
    lp, vp = np.linalg.eigh(p); ls, vs = np.linalg.eigh(s); e0, f0 = vp[:, -k:], vs[:, -k:]; gap = 1 - max(lp[-k - 1], ls[-k - 1]); pw = [np.eye(n, dtype=complex)]
    for _ in range(N - 1): pw.append(pw[-1] @ q)
    cols, size = [], []
    for t in range(nq):
        E1 = np.zeros((n, n), complex)
        for row, a in enumerate(ac):
            if a is not None: g, x, z = a; kap = Y[row, t] / 4; A = np.zeros((c, c), complex); A[x, z] = 1j * kap; A[z, x] = -1j * kap; E1 -= np.kron(sig[g], A) / (2 * N)              # 2 Tr(O V G V+) = 4 kappa, Tr_B 2J' = i kappa
        L = f0.conj().T @ sum(pw[l] @ E1 @ pw[N - 1 - l] for l in range(N)) @ e0; cols.append(np.concatenate([L.real.ravel(), L.imag.ravel()])); size.append(np.linalg.norm(E1, 2))
    low = np.linalg.svd(np.array(cols).T, compute_uv=False)[-1]; dl = 5 * rad + 1e-11; mu = 2 * dl / (gap - dl); err = k ** .5 * N * sum(v * v for v in size) ** .5 * ((1 + mu) ** 2 * (1 + dl) ** (N - 1) - 1) + 1e-9
    miss = max(abs(W @ W.conj().T - np.eye(n)).max(), max(max(abs(np.einsum('acbc->ab', Z)).max(), abs(np.einsum('cacb->ab', Z)).max()) for Z in Gp.reshape(3, 2, c, 2, c)), abs(Pr @ Pr - Pr).max()); done = bool(good and low > err and dl < gap / 4)
    print(name, 'PROVEN' if done else 'not decided', '(%d spins with %d levels)' % (k, N), 'equations', M, 'dependent', nq, 'start', seed, '| contraction %.1e, |y* - y0| <= %.0e | slack: smallest singular value %.2e, error <= %.0e | all conditions measured: %.0e' % (float(ct), rad, low, err, miss), '%.0f s' % (time.time() - t0), flush=True); return done
if __name__ == '__main__': sys.exit(not all([run(*[int(v) for v in a.split(',')]) for a in sys.argv[1:] or ('6,9', '6,10', '9,15')]))
