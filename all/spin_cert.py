"""Even splittings of a spin, proven to exist with integers.  2 x b x c x (bc -+ k), (2j+1) k = bc = n:  a unitary V: (spin j) x C^k -> C^b x C^c with Tr_B V J_i V+ = 0 and Tr_C V J_i V+ = 0.
Unknown: V, 2 n^2 real numbers.  Equations: V V+ = 1 (n^2), and for i = x, y, z the traceless parts of the two partial traces (3(b^2-1) + 3(c^2-1)).  All quadratic: y' K y = c.
The square roots in J_x, J_y are replaced by integers / 2^Q; the error eta of all K together is added to every bound, so the result is about the true numbers.
Same contraction argument as exact_cert.py: F0 = F(y0), J the Jacobian, M close to a right inverse, |F0| <= f, |J M - 1| <= e, |M| <= m, |K| <= co:  f + e r + co m^2 r^2 <= r, e + 2 co m^2 r < 1 with r = 2 f."""
import sys, time, numpy as np; from fractions import Fraction as Q; from math import isqrt; sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'knots')); from exact_cert import basis
QK = 44
def up(num, den): return Q(isqrt(num * (1 << 80) // den) + 1, 1 << 40)
def spin(N, k):                                           # entries of J_x, J_y, J_z (times 1) as {(row, col): (re, im)} integers / 2^QK, twice the spin operators so that everything is a root of an integer
    X, Y, Z = {}, {}, {}
    for i in range(N):
        for u in range(k):
            if N - 1 - 2 * i: Z[i * k + u, i * k + u] = ((N - 1 - 2 * i) << QK, 0)
            if i + 1 < N: r = isqrt(((i + 1) * (N - 1 - i)) << (2 * QK)); a, b = i * k + u, (i + 1) * k + u; X[a, b] = X[b, a] = (r, 0); Y[a, b] = (0, -r); Y[b, a] = (0, r)
    return X, Y, Z
def system(b, c, N):
    n = b * c; k = n // N; one = 1 << QK; G = spin(N, k); I = {(i, i): (one, 0) for i in range(n)}; ops = []
    for t in basis(n): ops.append(([(r, s, re, im) for r, s, re, im in t], I, 0))
    ops.append(([(i, i, 1, 0) for i in range(n)], I, n))
    for g in G:
        for t in basis(b): ops.append(([(r * c + x, s * c + x, re, im) for r, s, re, im in t for x in range(c)], g, 0))
        for t in basis(c): ops.append(([(x * c + r, x * c + s, re, im) for r, s, re, im in t for x in range(b)], g, 0))
    # Tr(O V G V+) = sum conj(z[s, q]) O[s, r] G[p, q] z[r, p]
    K = []; h = n * n
    for O, g, _ in ops:
        q = {}
        for s, r, a1, b1 in O:
            for (p, t), (a2, b2) in g.items():
                re, im = a1 * a2 - b1 * b2, a1 * b2 + b1 * a2; i, j = s * n + t, r * n + p
                for (u, v), w in (((i, j), re), ((h + i, h + j), re), ((i, h + j), -im), ((h + i, j), im)):
                    if w: q[u, v] = q.get((u, v), 0) + w
        K.append(q)
    return K, [t[2] for t in ops], h * 2
def arrays(K):
    R, C, V, P = [], [], [], [0]
    for q in K:
        for (i, j), v in q.items(): R.append(i); C.append(j); V.append(v)
        P.append(len(R))
    return np.array(R), np.array(C), np.array([v / 2 ** QK for v in V]), V, np.array(P)
def prove(K, cs, n, n2, name, info, seeds=40, qx=34, qm=34, off=1):          # unknown V: n x n2 matrix, isometric up to the first equations; off: every K entry is wrong by less than off / 2^QK
    t0 = time.time(); m = 2 * n * n2; R, C, V, Vi, P = arrays(K); M = len(K); E = np.repeat(np.arange(M), np.diff(P)); cf = np.array(cs, float)
    def FJ(y): J = np.zeros((M, m)); np.add.at(J, (E, R), 2 * V * y[C]); return J @ y / 2 - cf, J
    ok = False
    for seed in range(seeds):
        rng = np.random.default_rng(seed); U = np.linalg.qr(rng.normal(size=(n, n2)) + 1j * rng.normal(size=(n, n2)))[0]; y = np.concatenate([U.real.ravel(), U.imag.ravel()]); lam = 1e-2; F, J = FJ(y); f = F @ F
        for _ in range(200):
            st = J.T @ np.linalg.solve(J @ J.T + lam * np.eye(M), F); F2, J2 = FJ(y - st); f2 = F2 @ F2
            if f2 < f: y, F, J, f, lam = y - st, F2, J2, f2, max(lam * .2, 1e-15)
            else: lam *= 5
            if f < 1e-26 or lam > 1e6: break
        if f < 1e-24:
            sv = np.linalg.eigvalsh(J @ J.T); low = max(sv[0], 0) ** .5
            if low > 1e-4: ok = True; break
            print('  start', seed, 'found, but the equations are dependent there:', int((sv < 1e-8).sum()), 'of', M, flush=True)
    if not ok: print(name, 'NOT PROVEN, best miss %.1e, %d starts, %.0f s' % (f, seeds, time.time() - t0), flush=True); return None
    X = 1 << qx; yi = [int(v) for v in np.rint(y * X)]; J = np.zeros((M, m), object); J[:] = 0
    for e, i, j, v in zip(E, R, C, Vi): J[e, i] += 2 * v * yi[j]                                                                                                    # J * 2^(QK + qx)
    y0 = np.array(yi, object); sJ = 1 << (QK + qx); f2 = 0
    for e in range(M): t = int(J[e].dot(y0)) - 2 * cs[e] * sJ * X; f2 += t * t                                                                                      # F0 * 2 * sJ * X
    f = up(f2, (2 * sJ * X) ** 2); Jf = np.array(J / sJ, float); Mi = np.rint(Jf.T @ np.linalg.inv(Jf @ Jf.T) * (1 << qm)); Mi = np.array([[int(v) for v in r] for r in Mi], object)
    T = J.dot(Mi); one = sJ << qm
    for i in range(M): T[i, i] -= one
    e2 = sum(int(v) ** 2 for v in T.ravel()); e = up(e2, one * one); mm = up(sum(int(v) ** 2 for v in Mi.ravel()), 1 << (2 * qm)); co = up(sum(v * v for v in Vi), 1 << (2 * QK)); y2 = up(sum(v * v for v in yi), X * X)
    eta = off * Q(isqrt(len(Vi)) + 1, 1 << QK); f += eta * y2 * y2; e += 2 * eta * y2 * mm; co += eta; r = 2 * f; ct = e + 2 * co * mm * mm * r; good = f + e * r + co * mm * mm * r * r <= r and ct < 1
    print(name, 'PROVEN' if good else 'not decided', info, 'conditions', M, 'unknowns', m, 'start', seed, 'smallest singular value %.1e' % low, 'contraction %.1e' % float(ct), '%.0f s' % (time.time() - t0), flush=True); return y if good else None
def run(b, c, N):
    K, cs, m = system(b, c, N); n = b * c; y = prove(K, cs, n, n, '%d %d N=%d' % (b, c, N), '2 x %d x %d x %d and x %d' % (b, c, n - n // N, n + n // N))
    if y is not None: np.save('seeds/spin-%d-%d-%d.npy' % (b, c, N), y)
    return y is not None
if __name__ == '__main__':
    for a in sys.argv[1:]: run(*[int(v) for v in a.split(',')])
