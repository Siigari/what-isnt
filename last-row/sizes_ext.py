"""The last row, one size m: solve and certify.  2 x 2 x m x (2m-1) has an AME state if certify(m, z) returns True.

Levels: xi = m, m-2, ..., -m+2;  nu = xi (m odd), nu = 1 - xi (m even).  eps = 1/m.
m rho = y = (1 + xi eps)(a0 - b0 xi^2 eps^2) + beta nu/(nu^2-16) + delta_nu   (delta on nu = +-1, +-3, +-5, +-7),   z = (a0, b0, beta, delta x 8).
Two sides: E (a = m mod 2, the outer part is exact) and O (a = m+1 mod 2):   f = T R^2 - 2 S - S^2,  R = -G0/T + sum G_a/(a^2-T),  S = sum H_a/(a^2-T),
 E: G_a = (1-a eps) y(xi=a) + (1+a eps) y(xi=-a),   H_a = a[(1-a eps) y(a) - (1+a eps) y(-a)];     O: the same with xi = a+1 and xi = 1-a;   G0 = y(xi=0) (E) or y(xi=1) (O) if a = 0 is in the list.
G and H are linear in z, and their coefficients are written down with the cancellations done by hand.
Side I = odd a, side II = even a.  Roots x_j of f, one per gap, Im x_j > 0;  theta_j = arg(x_j - 1).
Equations: sum y = m;  sum xi y = m (m+2)/4;  sum y/nu = -1;  sum y/(nu-2) = lam - (m^2 - 2 sg m)/(m^2-1);  y(nu=-1) = lam y(nu=1),  lam = 4 (m^2 + k1^2 - 2 k2)/(m^2-1), k1 = 1/2 + sg m/4, k2 = sum nu^2 y/m;
 F1 = theta_1 - theta_2 - theta_3 - ... = 0 (side I),  F2 = theta_1 + theta_2 + ... - pi = 0 (side II)."""
import sys, math, time, numpy as np
LOC = np.array([v for k in range(1, 18, 2) for v in (k, -k)], float); KK = 3 + len(LOC); EPS = 2.3e-16; ACT = np.array([0, 1, 3, 4, 5, 6, 7])          # seven unknowns; beta, d-5, d7, d-7 stay
tt = lambda v: v / (v * v - 16.)
def coeff(m):
    e = 1. / m; odd = m % 2; out = {}
    for side in ('I', 'II'):
        a = np.arange(1. if side == 'I' else 2., m - .5, 2.); E = (side == 'I') == bool(odd); a2 = a * a; G = np.zeros((len(a), KK)); H = np.zeros((len(a), KK)); G0 = np.zeros(KK)
        if E: G[:, 0] = 2 * (1 - a2 * e * e); G[:, 1] = -2 * a2 * e * e * (1 - a2 * e * e)
        else: G[:, 0] = 2 * (1 + e) - 2 * a2 * e * e; G[:, 1] = -e * e * ((1 + e) * (2 * a2 + 2) - e * e * (2 * a2 * a2 + 6 * a2)); H[:, 0] = -2 * a2 * e * e; H[:, 1] = -e * e * a2 * (4 * (1 + e) - e * e * (6 * a2 + 2))
        # tail and the eight corrections: value at xi+ and xi- (xi+ = a or a+1, xi- = -a or 1-a), as functions of nu
        xp, xm = (a, -a) if E else (a + 1, 1 - a); np_, nm = (xp, xm) if odd else (1 - xp, 1 - xm); in_ = np.abs(xp) <= m          # xi+ = m has weight 1 - a eps; for O the top a = m-1 gives xi+ = m, fine
        for k, fun in [(2, tt)] + [(3 + i, (lambda v, L=L: (v == L) * 1.)) for i, L in enumerate(LOC)]:
            u, w = fun(np_), fun(nm); G[:, k] = (1 - a * e) * u + (1 + a * e) * w; H[:, k] = a * ((1 - a * e) * u - (1 + a * e) * w)
        if side == 'II':          # a = 0: xi = 0 (m even, E) or xi = 1 (m odd, O); nu = 1 in both cases
            x0 = 0. if E else 1.; G0[0] = 1 + x0 * e; G0[1] = -(1 + x0 * e) * (x0 * e) ** 2; G0[2] = tt(1.); G0[3] = 1.
        out[side] = (a2, G, H, G0)
    xi = np.arange(m, -m, -2.); nu = xi if odd else 1 - xi; b = 1 + xi * e; M = np.stack([b, -b * (xi * e) ** 2, tt(nu)] + [(nu == L) * 1. for L in LOC], 1); out['M'] = M; out['nu'] = nu; out['xi'] = xi; out['i1'] = int(np.where(nu == 1)[0][0]); out['im1'] = int(np.where(nu == -1)[0][0]); return out
def linear(m, C, z):          # E-equations: values, allowances, derivatives with respect to z (11 columns)
    M, nu, xi = C['M'], C['nu'], C['xi']; fs = math.fsum; y = M @ z; ay = np.abs(M) @ np.abs(z); sg = 1. if m % 2 else -1.; k1 = .5 + sg * m / 4; q = m * m - 1.; k2 = fs(nu * nu * y) / m; lam = 4 * (m * m + k1 * k1 - 2 * k2) / q
    g = np.array([fs(y) / m - 1, fs(xi * y) / m ** 2 - (m + 2.) / (4 * m), fs(y / nu) + 1, fs(y / (nu - 2)) + (m * m - 2 * sg * m) / q - lam, y[C['im1']] - lam * y[C['i1']]]); al = 12.
    ga = 40 * EPS * np.array([ay.sum() / m + 1, (np.abs(xi) @ ay) / m ** 2 + 1, (ay / np.abs(nu)).sum() + 1, (ay / np.abs(nu - 2)).sum() + al, ay[C['im1']] + al * ay[C['i1']]]); dl = -8 * (nu * nu @ M) / m / q
    J = np.array([M.sum(0) / m, xi @ M / m ** 2, (M / nu[:, None]).sum(0), (M / (nu - 2)[:, None]).sum(0) - dl, M[C['im1']] - lam * M[C['i1']] - dl * y[C['i1']]]); return g, ga, J, y, ay, lam, dl
def start_roots(a2, G, H, G0):          # real zeros of R, then one step off the axis
    pol = np.concatenate([[0.], a2]) if G0 > 0 else a2; lo, hi = pol[:-1].copy(), pol[1:].copy(); w = hi - lo; lo += 1e-10 * w; hi -= 1e-10 * w
    for _ in range(30): x = (lo + hi) / 2; R = (1 / (a2 - x[:, None])) @ G - G0 / x; up = R < 0; lo = np.where(up, x, lo); hi = np.where(up, hi, x)
    x = (lo + hi) / 2; k = 1 / (a2 - x[:, None]); R1 = (k * k) @ G + G0 / x ** 2; S = k @ H; return x + 1j * np.sqrt(np.maximum(-S * (2 + S), 1e-9)) / (np.sqrt(x) * R1)
def newton(a2, G, H, G0, x, its=40):
    for _ in range(its):
        k = 1 / (a2 - x[:, None]); k2 = k * k; R, S = k @ G - G0 / x, k @ H; R1, S1 = k2 @ G + G0 / x ** 2, k2 @ H; f = x * R * R - S * (2 + S); d = R * R + 2 * x * R * R1 - 2 * (1 + S) * S1; st = f / d; st = st / np.maximum(1, np.abs(st) / (.5 * np.abs(x.imag) + 1e-12)); x = x - st
        if np.abs(st / x).max() < 1e-14: break
    return x, np.abs(st / x).max()
def pattern(side, n): s = np.ones(n); s[1:] = -1. if side == 'I' else 1.; return s
def angles(C, z, X=None, der=True):
    F = np.zeros(2); J = np.zeros((2, KK)); out = {}; good = True
    for row, side in enumerate(('I', 'II')):
        a2, Gk, Hk, G0k = C[side]; G, H, G0 = Gk @ z, Hk @ z, float(G0k @ z); x = start_roots(a2, G, H, G0) if X is None else X[side]; x, st = newton(a2, G, H, G0, x); pol = np.concatenate([[0.], a2]) if side == 'II' else a2; s = pattern(side, len(x))
        good &= bool(st < 1e-12 and (x.imag > 0).all() and (np.abs(np.diff(np.sort_complex(x))) > 1e-6).all()); F[row] = (s * np.angle(x - 1)).sum() - (np.pi if side == 'II' else 0)
        if der:
            k = 1 / (a2 - x[:, None]); R, S = k @ G - G0 / x, k @ H; k2 = k * k; d = R * R + 2 * x * R * (k2 @ G + G0 / x ** 2) - 2 * (1 + S) * (k2 @ H); fk = 2 * (x * R)[:, None] * (k @ Gk - G0k / x[:, None]) - 2 * (1 + S)[:, None] * (k @ Hk); J[row] = s @ (-fk / d[:, None] / (x - 1)[:, None]).imag
        out[side] = x
    return F, J, out, good
WT = np.concatenate([[.3, .5, .7, .4, .4, .7, .7], np.ones(KK - 7)]) ** 2
def solve(m, z, C=None, X=None):          # Newton for 7 equations in 11 numbers, smallest weighted change
    C = C or coeff(m); 
    for it in range(25):
        g, _, J1, y, _, lam, _ = linear(m, C, z); F, J2, X, good = angles(C, z, X if it else X)
        if not good: return z, False, C, X
        r = np.concatenate([g, F]); J = np.concatenate([J1, J2])
        if np.abs(r).max() < 2e-13 and it: break
        dz = -WT * (J.T @ np.linalg.solve((J * WT) @ J.T, r)); z = z + dz * min(1, .4 / np.abs(dz).max())
    return z, bool(np.abs(r).max() < 1e-11 and y.min() > 0), C, X
def rows(X): return np.array([complex(math.fsum(x.real), math.fsum(x.imag)) for x in X])
def certify(m, z, C=None, X=None, rs=(3e-10, 3e-9, 3e-8, 3e-11)):
    C = C or coeff(m); base = None
    for r in rs:
        ok, info = _cert(m, z, C, X, r)
        if ok: return True, info
    return False, info
def _cert(m, z, C, X, r):
    """Krawczyk on |p - p0| <= r in the seven numbers ACT; the others stay."""
    c0 = 40 * EPS; g, ga, J1, y, ay, lam, dl = linear(m, C, z); dy = np.abs(C['M'][:, ACT]).sum(1) * r; ylo = y - dy - 1e-14 * ay
    if ylo.min() <= 0: return False, 'y'
    G7 = np.zeros(7); A7 = np.zeros(7); J = np.zeros((7, 7)); V = np.zeros((7, 7)); G7[:5], A7[:5], J[:5] = g, ga, J1[:, ACT]; V[:5] = 1e-11 * (1 + np.abs(J[:5])); V[4] += 14 * r * np.abs(dl[ACT]).max() * np.abs(C['M'][C['i1']][ACT]).max(); info = dict(r=r, lam=lam, ymin=float(ylo.min()))
    for row, side in ((5, 'I'), (6, 'II')):
        a2, Gk, Hk, G0k = C[side]; G, H, G0 = Gk @ z, Hk @ z, float(G0k @ z); x = X[side] if X is not None else newton(a2, G, H, G0, start_roots(a2, G, H, G0))[0]; n = len(x); Gz, Hz = np.abs(Gk) @ np.abs(z), np.abs(Hk) @ np.abs(z); aGk, aHk, aG0k = np.abs(Gk[:, ACT]), np.abs(Hk[:, ACT]), np.abs(G0k[ACT]); s7G, s7H, s7G0 = aGk.sum(1), aHk.sum(1), aG0k.sum()
        aG, aH, aG0 = np.abs(G) + s7G * r + 4 * EPS * Gz, np.abs(H) + s7H * r + 4 * EPS * Hz, abs(G0) + s7G0 * r; s = pattern(side, n); th = np.empty(n); eth = np.empty(n); D1 = np.empty((n, 7)); DV = np.empty((n, 7)); RAD = np.empty(n)
        for i0 in range(0, n, 256):
            q = slice(i0, min(n, i0 + 256)); xx = x[q]; k = 1 / (a2 - xx[:, None]); k2 = k * k; R, S = rows(k * G) - G0 / xx, rows(k * H); R1, S1 = k2 @ G + G0 / xx ** 2, k2 @ H; f = xx * R * R - S * (2 + S); d = R * R + 2 * xx * R * R1 - 2 * (1 + S) * S1; ax = np.abs(xx); ak0 = np.abs(k)
            eR, eS = c0 * (ak0 @ Gz + abs(G0) / ax), c0 * (ak0 @ Hz); err = 2 * ax * np.abs(R) * eR + ax * eR ** 2 + 2 * np.abs(1 + S) * eS + eS ** 2 + c0 * (ax * np.abs(R) ** 2 + np.abs(S) * np.abs(2 + S)); Rk, Sk = k @ Gk[:, ACT] - G0k[ACT] / xx[:, None], k @ Hk[:, ACT]; fk = 2 * (xx * R)[:, None] * Rk - 2 * (1 + S)[:, None] * Sk; rad = np.zeros(len(xx))
            for step in (0, 1):
                ak = 1 / (1 / ak0 - rad[:, None]); aX = ax + rad; iX = 1 / (ax - rad); 
                if (ak <= 0).any() or (iX <= 0).any(): return False, 'disc too large ' + side
                ak2 = ak * ak; ak3 = ak2 * ak; aRk, aSk = ak @ aGk + aG0k * iX[:, None], ak @ aHk; aR1, aS1 = ak2 @ aG + aG0 * iX ** 2, ak2 @ aH; aR2, aS2 = 2 * (ak3 @ aG) + 2 * aG0 * iX ** 3, 2 * (ak3 @ aH)          # bounds for |R'|, |S'|, |R''|, |S''| on disc x box
                bR = np.abs(R) + eR + aR1 * rad + aRk.sum(1) * r; bS = np.abs(S) + eS + aS1 * rad + aSk.sum(1) * r; bS1 = np.abs(1 + S) + eS + aS1 * rad + aSk.sum(1) * r
                bR1 = np.minimum(aR1, np.abs(R1) + 1e-11 * aR1 + aR2 * rad + (ak2 @ s7G + s7G0 * iX ** 2) * r); bS1p = np.minimum(aS1, np.abs(S1) + 1e-11 * aS1 + aS2 * rad + (ak2 @ s7H) * r)
                fTT = 4 * bR * bR1 + 2 * aX * bR1 ** 2 + 2 * aX * bR * aR2 + 2 * bS1p ** 2 + 2 * bS1 * aS2; afk = 2 * (aX * bR)[:, None] * aRk + 2 * bS1[:, None] * aSk; fk0 = np.abs(fk) + 1e-11 * afk
                aRk1, aSk1 = ak2 @ aGk + aG0k * iX[:, None] ** 2, ak2 @ aHk; fTk = 2 * (bR + aX * bR1)[:, None] * aRk + 2 * (aX * bR)[:, None] * aRk1 + 2 * bS1p[:, None] * aSk + 2 * bS1[:, None] * aSk1
                fkl = 2 * aX[:, None] * aRk * aRk.sum(1)[:, None] + 2 * aSk * aSk.sum(1)[:, None]          # sum over l
                bfk = np.minimum(afk, fk0 + fTk * rad[:, None] + fkl * r); low = np.abs(d) * (1 - 1e-9) - 1e-10 * (bR * aR1 * aX + aS1) - fTT * rad - fTk.sum(1) * r
                if (low <= 0).any(): return False, 'slope ' + side
                need = 1.0001 * (np.abs(f) + err + bfk.sum(1) * r) / low
                if step and (need > rad).any(): return False, 'disc ' + side
                if not step: rad = 1.5 * need + 1e-14 * ax
            iw = 1 / (np.abs(xx - 1) - rad)
            if (iw <= 0).any(): return False, 'one ' + side
            corr = -f / d; th[q] = np.angle(xx - 1) + (corr / (xx - 1)).imag; dc = np.abs(corr); eth[q] = 2 * iw * err / low + 2 * (dc * iw) ** 2 + 2 * iw * fTT / low * dc ** 2 + 1e-10 * dc * iw + 8 * EPS
            g1 = -fk / d[:, None]; D1[q] = (g1 / (xx - 1)[:, None]).imag; varg = (fTk * need[:, None] + fkl * r) / low[:, None] + bfk / low[:, None] ** 2 * (fTT * need + fTk.sum(1) * r)[:, None]; DV[q] = iw[:, None] * varg + (iw ** 2 * need)[:, None] * (bfk / low[:, None]) + 1e-10 * iw[:, None] * bfk / low[:, None]; RAD[q] = need
        xs = x[np.argsort(x.real)]
        if (x.imag - RAD <= 0).any() or (np.abs(np.diff(xs)) < 2.1 * RAD.max()).any(): return False, 'discs ' + side
        G7[row] = math.fsum(s * th) - (np.pi if side == 'II' else 0); A7[row] = eth.sum() + 1e-15; J[row] = s @ D1; V[row] = DV.sum(0) + 1e-13 * np.abs(D1).sum(0); info[side] = (n, float(RAD.max()), float(x.imag.min()))
    B = np.linalg.inv(J); aB = np.abs(B); c1 = aB @ (np.abs(G7) + A7) * (1 + 1e-9); K = np.abs(np.eye(7) - B @ J) + aB @ V + 1e-13 * aB @ np.abs(J); info.update(residual=float(c1.max()), contraction=float(K.sum(1).max())); return bool((c1 + K.sum(1) * r <= .999 * r).all()), info
if __name__ == '__main__':
    f, m0 = sys.argv[1], int(sys.argv[2]); D = np.load(f); z = D['z'][list(D['m']).index(m0)]
    for m in map(int, sys.argv[3:]):
        t0 = time.time(); zz, ok, C, X = solve(m, z); t1 = time.time(); z = zz if ok else z; c = certify(m, zz, C, X) if ok else (None, 'no'); print('m %5d solved %s (%.2f s) | proven %s %s (%.2f s)' % (m, ok, t1 - t0, c[0], {k: (float('%.2g' % v) if isinstance(v, float) else v) for k, v in c[1].items() if k in ('r', 'residual', 'contraction', 'ymin')} if isinstance(c[1], dict) else c[1], time.time() - t1), flush=True)
