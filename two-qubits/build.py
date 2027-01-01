"""From the closed formula straight to the state, no search: rho -> phases (roots of n(T) in the upper half plane, one per gap) -> u -> splitting of the spin -> k = 2, 3 copies turned about z -> all reduced states checked.
python build.py m1 m2 ..."""
import sys, numpy as np
sys.path.insert(0, '.')
from closed import rho_exact
from kernel import spin
def phases(a, G, H, G0, m):
    """n(T) = T R^2 - 2 S - S^2, R = -G0/T + sum G/(a^2-T), S = sum H/(a^2-T).  One root with Im > 0 per gap; returns zeta_a = phase of z_a, and that of z_0 if G0 > 0"""
    A = a * a; f = lambda T: (lambda R, S: T * R * R - 2 * S - S * S)(-G0 / T + (G / (A - T)).sum(), (H / (A - T)).sum())
    ends = np.concatenate([[0.], A]) if G0 > 0 else A; roots = []
    for lo, hi in zip(ends[:-1], ends[1:]):
        R = lambda T: -G0 / T + (G / (A - T)).sum(); x, y = lo + (hi - lo) * 1e-9, hi - (hi - lo) * 1e-9          # zero of R in the gap by bisection
        for _ in range(80):
            z = (x + y) / 2
            if R(z) < 0: x = z
            else: y = z
        best = None
        for im in (.02, .1, .3, .6, 1.):          # Newton from a few starts, keep the root that belongs to this gap
            T = z + 1j * im * (hi - lo) / 2
            for _ in range(60):
                h = 1e-6 * (hi - lo); d = (f(T + h) - f(T - h)) / (2 * h); st = f(T) / d; st = st / max(1, abs(st) / (.2 * (hi - lo))); T = T - st
                if abs(st) < 1e-13 * (hi - lo): break
            T = complex(T.real, abs(T.imag))
            if abs(f(T)) < 1e-7 * (1 + abs(d) * (hi - lo)) and lo - .5 * (hi - lo) < T.real < hi + .5 * (hi - lo) and all(abs(T - r) > 1e-6 * (hi - lo) for r in roots): best = T; break
        roots.append(best)
    if any(r is None for r in roots): return None
    r = np.array(roots); pts = ends; ph = np.array([np.exp(1j * np.angle(p - r).sum()) for p in pts])
    sg = np.array([(-1.) ** (len(pts) - 1 - i) for i in range(len(pts))]); return ph * sg
def vector(m):
    rho = np.array([float(x) for x in rho_exact(m)]); c = np.arange(1, m + 1); zI = {}; zII = {}
    kI = np.arange(1, m, 2); kII = np.arange(2, m, 2); r = lambda k: rho[k - 1]
    if m % 2:          # (I) real; (II) by roots:  tau = a -> c = a+1,  tau = -a -> c = a
        a = kII.astype(float); G = (m - a) * r(kII + 1) + (m + a) * r(kII); H = a * ((m - a) * r(kII + 1) - (m + a) * r(kII)); ph = phases(a, G, H, m * rho[0], m)
        if ph is None: return None
        th1 = np.ones(len(kI), complex); th2 = ph[1:]; th0 = -ph[0]
    else:              # (II) real; (I) by roots:  nu = a -> c = a,  nu = -a -> c = a+1
        a = kI.astype(float); G = (m + a) * r(kI) + (m - a) * r(kI + 1); H = a * ((m - a) * r(kI + 1) - (m + a) * r(kI)); ph = phases(a, G, H, 0., m)
        if ph is None: return None
        th1 = ph; th2 = np.ones(len(kII), complex); th0 = 1.
    out = None
    for s0 in (1, -1):          # sign of z_0 against the others
        an = np.zeros(m); an[0] = np.angle(th0 * s0) / 2; t = {**{k: x for k, x in zip(kI, th1)}, **{k: x for k, x in zip(kII, th2)}}
        for k in range(1, m): an[k] = np.angle(t[k]) - an[k - 1]
        u = np.sqrt(rho) * np.exp(1j * an); mu = np.array([(-1) ** (q - 1) * (q - .5) for q in c]); Bp = np.zeros((m, m)); Bm = np.zeros((m, m)); Bm[0, 0] = m
        for q in range(1, m): B = Bp if q % 2 else Bm; B[q - 1, q] = B[q, q - 1] = np.sqrt(m * m - q * q)
        Q = np.eye(m) - np.outer(u, u.conj()); w, V = np.linalg.eigh(Q @ np.diag(mu) @ Q + 1e6 * np.outer(u, u.conj())); V = V[:, :m - 1]; x = (u @ Bp) @ V; y = (u @ Bm) @ V; e = abs(abs(x) - abs(y)).max()
        if out is None or e < out[0]: out = (e, u, V, x, y)
    return out
def splitting(m, u, V, x, y):
    ph = np.sqrt(y.conj() / x + 0j); ph /= abs(ph); W = V * ph; n = 2 * m; pos = {round(2 * q): i for i, q in enumerate(m - .5 - np.arange(n))}; mu = [(-1) ** (q - 1) * (q - .5) for q in range(1, m + 1)]
    U = np.zeros((n, n), complex); I = [pos[round(2 * q)] for q in mu]; I2 = [pos[round(-2 * q)] for q in mu]
    U[I, 0] = u; U[I2, m] = u.conj(); U[np.ix_(I, range(m + 1, n))] = W; U[np.ix_(I2, range(1, m))] = -W.conj(); return U
def state(m, k, U):
    """|psi> on A x B x C x D, C = C^m x C^k, D = C^(2m-1) x C^k: the copy q of the spin j = m-1/2 is turned by 2 pi q / k about z and sits in A x D through 1/2 x (m-1)"""
    n = 2 * m; d = 2 * m - 1; M = np.zeros((2, 2, m * k, d * k), complex); mu = m - .5 - np.arange(n)
    for q in range(k):
        R = np.exp(-2j * np.pi * q / k * mu)[:, None] * U          # columns: cells |b,c>, rows: levels
        for i in range(n):          # level mu -> CG: |up, mu-1/2> sqrt((m-1/2+mu+1/2)/(2m-1)...) with j = (m-1) + 1/2
            x = mu[i]; l = m - 1; cu = np.sqrt((l + .5 + x) / (2 * l + 1)); cd = np.sqrt((l + .5 - x) / (2 * l + 1))
            for a, co, ml in ((0, cu, x - .5), (1, cd, x + .5)):
                if abs(ml) <= l + 1e-9: M[a, :, q * m:(q + 1) * m, q * d + int(round(l - ml))] += co * R[i].conj().reshape(2, m)
    return M / np.sqrt(2 * m * k)
def marg(M, keep):
    o = [x for x in range(4) if x not in keep]; X = M.transpose(*keep, *o).reshape(int(np.prod([M.shape[x] for x in keep])), -1); s = X @ X.conj().T if X.shape[0] <= X.shape[1] else (X.T @ X.conj()); return abs(s - np.eye(len(s)) / len(s)).max() * len(s)
if __name__ == '__main__':
    for m in map(int, sys.argv[1:]):
        v = vector(m)
        if v is None: print('m', m, 'phases not found'); continue
        e, u, V, x, y = v; U = splitting(m, u, V, x, y); J = [U.conj().T @ X @ U for X in spin(2 * m)]; tb = max(abs(X[:m, :m] + X[m:, m:]).max() for X in J); T3 = np.einsum('ajbj->ab', J[2].reshape(2, m, 2, m)); line = 'm %3d  the m-1 equations hold up to %.0e  tr_B J %.0e  tr_C Jz %.0e ' % (m, e, tb, abs(T3).max())
        if m <= 45:
            for k in (2, 3): M = state(m, k, U); line += '  2x2x%dx%d: worst of AB, AC, AD %.0e' % (k * m, k * (2 * m - 1), max(marg(M, p) for p in ((0, 1), (0, 2), (0, 3))))
        print(line, flush=True)
