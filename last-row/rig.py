"""All sizes m >= 1/E0 at once, with guaranteed error bounds (Arb balls).   Lucy, 12-31.
A cell = (p1, p2) in a small square, eps = 1/m in (0, E0].  For a cell this file proves
 (1) E1..E5 have exactly one solution (a0, b0, d1, d-1, d3) in a box, (2) all y > 0,
 (3) the first J roots of each side: one in each gap, not real, with enclosures of theta_j = arg(t_j^2 - 1),
 (4) the far gaps: f > 0 on the real line, at least one pair of roots in every gap, and an upper bound for the sum of their theta_j."""
import numpy as np, sys
from ball import *; from family import FAMILY; from eqs import residuals; import cf; from cf import case, parts, E12, lamq, LOC
E0 = arb(1) / 5000; J = 30; DEP = [0, 1, 3, 4, 5]; FREE = [2, 6, 7, 8, 9, 10]; PI = arb.pi(); H = PI / 2; NUM = lambda p, q: arb(p) / q
def free(par, P1, P2): a, b, c = FAMILY[par]; return [(arb(x) + P1 * y + P2 * w) / 1000 for x, y, w in zip(a, b, c)]
def krawczyk(par, P1, P2, e):
    """The five dependent numbers x = (a0, b0, d1, d-1, d3) as functions of th = (p1, p2, eps) on the cell.
    Returns ok, zc (balls at the centre of the cell), z (Dual: ball over the cell, derivatives with respect to p1, p2, eps), the box in which the solution is the only one."""
    import fam; th = (P1, P2, e); c = [arb(v.mid()) for v in th]; phi = np.array([[float(v) for v in r] for r in FAMILY[par]]) / 1000.; x0 = fam.complete(par, phi[0] + float(c[0]) * phi[1] + float(c[1]) * phi[2], float(c[2])); xc = [arb(float(x0[i])) for i in DEP]; ph1, ph2 = [arb(int(v)) / 1000 for v in FAMILY[par][1]], [arb(int(v)) / 1000 for v in FAMILY[par][2]]; Z = arb(0)
    def res(x, P1, P2, e):          # residuals with derivatives: 5 unknowns, p1, p2, eps
        z = [None] * 11
        for k, i in enumerate(DEP): z[i] = D(x[k], [arb(int(k == l)) for l in range(8)])
        for v, a, b, i in zip(free(par, P1, P2), ph1, ph2, FREE): z[i] = D(v, [Z] * 5 + [a, b, Z])
        return residuals(par, z, D(e, [Z] * 7 + [arb(1)]), NUM)[0]
    r = res(xc, *c); C = np.linalg.inv(np.array([[float(v.d[k].mid()) for k in range(5)] for v in r])); C = [[arb(float(v)) for v in row] for row in C]; mul = lambda M, v: [sum(M[i][k] * v[k] for k in range(5)) for i in range(5)]
    def kraw(th, X, r0): J = res(X, *th); s = mul(C, [v.v for v in r0]); return [xc[i] - s[i] + sum((arb(int(i == k)) - sum(C[i][l] * J[l].d[k] for l in range(5))) * (X[k] - xc[k]) for k in range(5)) for i in range(5)], J
    # 1. a wide box in which the solution exists and is unique for the whole cell
    r0 = res(xc, *th); s = mul(C, [v.v for v in r0]); X = [xc[i] + arb(0, 1) * (arb(2) * mag(s[i]) + arb(1e-9)).upper() for i in range(5)]
    for tr in range(8):
        K, J = kraw(th, X, r0)
        if all(a.contains_interior(b) for a, b in zip(X, K)): break
        X = [xc[i] + arb(0, 1) * (arb(1.3) * max(mag(K[i] - xc[i]), mag(X[i] - xc[i]), key=float)).upper() for i in range(5)]
    else: return False, None, None, None
    wide = X; Xc = [xc[i] + arb(0, 1) * arb(1e-9) for i in range(5)]; Kc, _ = kraw(c, Xc, r)
    if not all(a.contains_interior(b) for a, b in zip(Xc, Kc)): return False, None, None, None
    X = K
    for tr in range(3):          # 2. derivatives: J dx = - r_th, then the mean value form
        J = res(X, *th); E = [[arb(int(i == k)) - sum(C[i][l] * J[l].d[k] for l in range(5)) for k in range(5)] for i in range(5)]; nE = max((sum(mag(v) for v in row).upper() for row in E), key=float)
        if not nE < 1: return False, None, None, None
        dx = []
        for q in range(3):
            b = mul(C, [-v.d[5 + q] for v in J]); R = max((mag(v) for v in b), key=float) / (1 - nE); y = [arb(0, 1) * R.upper()] * 5
            for _ in range(3): y = [b[i] + sum(E[i][k] * y[k] for k in range(5)) for i in range(5)]
            dx.append(y)
        X = [Kc[i] + sum(dx[q][i] * (th[q] - c[q]) for q in range(3)) for i in range(5)]
    z = [None] * 11; zc = [None] * 11
    for k, i in enumerate(DEP): z[i] = D(X[k], [dx[q][k] for q in range(3)]); zc[i] = Kc[k]
    for v, vc, a, b, i in zip(free(par, P1, P2), free(par, c[0], c[1]), ph1, ph2, FREE): z[i] = D(v, [a, b, Z]); zc[i] = vc
    return True, zc, z, wide
def positive(par, z):          # y > 0:  the eight middle values, and (1+x)(a0 - b0 x^2) > |beta| 9/65 for x in [0, 1];  (1+x)(a0 - b0 x^2) > 0 and the tail helps on the other half
    a0, b0, be = z[0], z[1], z[2]; e = hull(0, E0); sg = 1 if par else -1; good = (be * sg < 0) and (a0 - b0 > 0)
    for v, d in zip(LOC, z[3:]): xi = v if par else 1 - v; good = good and ((1 + xi * e) * (a0 - b0 * xi * xi * e * e) + be * NUM(v, v * v - 16) + d > 0)
    for k in range(10): x = hull(arb(k) / 10, arb(k + 1) / 10); good = good and ((1 + x) * (a0 - b0 * x * x) - abs(be) * 9 / 65 > 0)
    return bool(good)
TH = acb(arb(1, 2e-3), arb(0, 2e-3)); W2 = acb(arb(0, 2e-9), arb(0, 2e-9))          # w(t, eps) = sum_{|s|>M} 1/(s-t), |t| <= 63, eps <= 1/5000:
          # w = t eps TH, w_t = eps TH, w_eps = t TH, w_t,eps = TH (all errors below 1.4e-3), |w_tt| <= 126/(1/eps - 1)^3 < 1.1e-9
LAMB = [(1 - arb(1) / 4 ** k) * arb(2 * k).zeta() for k in range(1, 25)]          # sum over odd n of n^(-2k)
def linf(side, x):          # (pi/2) tan(pi x/2) or -(pi/2) cot(pi x/2): value, first and second derivative
    L = (x * H).tan() * H if side == 'I' else -((x * H).cot() * H); L1 = H * H + L * L; return L, L1, 2 * L * L1
def quot(x, q, L):          # L(x)/(x-q), first and second derivative; near the zero x = q as a power series:  (pi/2) tan(pi h/2)/h = 2 sum LAMB_k h^(2k-2)
    h = x - q; r = mag(h)
    if not r < arb(.45): i = 1 / h; v = L[0] * i; d = (L[1] - v) * i; return v, d, (L[2] - 2 * d) * i
    h2 = h * h; v = acb(0); d = acb(0); c = acb(0)
    for k in range(23, -1, -1): v = v * h2 + 2 * LAMB[k]
    for k in range(23, 0, -1): d = d * h2 + 2 * LAMB[k] * (2 * k); c = c * h2 + 2 * LAMB[k] * (2 * k * (2 * k - 1))
    I = arb(0, 1); q1 = 1 / (1 - r * r); ball = lambda R: acb(I * R, I * R); return v + ball(arb(2.01) * r ** 48 * q1), d * h + ball(arb(2.01) * r ** 47 * 50 * q1 ** 2), c + ball(arb(2.01) * r ** 46 * 2500 * q1 ** 3)
def pair(cs, z, t, e):          # Lambda(t), Lambda(-t);  t, e and all z are Duals of the same length, their entries balls or T1
    a0, b0, bh, d = z[0], z[1], cs['sg'] * z[2], z[3:]; e2 = e * e; side = cs['side']; inner = isinstance(t.v, T1); tv = t.v.v if inner else t.v; ev = e.v.v if inner else e.v; wt = T1(ev * TH, W2) if inner else ev * TH; we = T1(tv * TH, TH) if inner else tv * TH; om = D(T1(tv * ev * TH, ev * TH) if inner else tv * ev * TH, [wt * p + we * q for p, q in zip(t.d, e.d)]); L0 = linf(side, tv)
    def lift(v, sg, even):          # function values (f, f', f'') at the point -> Dual of f(sg t) (f odd or already taken at sg t)
        f, f1, f2 = v
        if inner: a, b = T1(f, f1 * sg), T1(f1, f2 * sg)
        else: a, b = f, f1
        return D(a, [b * p * sg for p in t.d])
    lq = [(q, (1 - q * e) * q * lamq(cs, q, e)) for q in cs['q']]          # (1 - q eps) w(q) = eps * this
    if cs['E']: g = lambda t: (1 - t * t * e2) * (a0 - b0 * t * t * e2); ek = lambda t: t * e * (1 - e) * (-(a0 + b0) + b0 * (1 - 2 * e) / 3 + b0 * t * t * e2)
    else:
        a1 = a0 - b0 * e2; g1, g2, g3, g4 = -(a1 + 2 * b0 * (1 + e)), -a1 + 2 * b0 * e2 - b0 * (1 + e), 3 * b0, b0
        g = lambda t: (1 + e) * a1 + e2 * (g1 * t + g2 * t * t) + e2 * e2 * (g3 * t * t * t + g4 * t * t * t * t); ek = lambda t: e * (g1 + g2 * t + g3 * (t * t * e2 + (1 - e2) / 3) + g4 * (t * t * t * e2 + t * (1 - e2) / 3))
    def one(sg):
        x = t if sg == 1 else -t; w = om if sg == 1 else -om; Lx = (L0[0] * sg, L0[1], L0[2] * sg); s = 1 + ek(x) + g(x) * (lift(Lx, sg, 0) - w)
        for q, l in lq: s = s + bh / 2 * ((1 - x * e) * lift(quot(tv * sg, q, Lx), sg, 0) - ((1 - x * e) * w - e * l) / (x - q))
        for k, p in zip(d, cs['s']): s = s + k * (1 - p * e) / (p - x)
        return s
    return one(1), one(-1)
def first_roots(par, side, zc, z, th, guess):
    """th = (p1, p2, eps) balls.  For every j <= J: a box T with exactly one root for every point of the cell; theta_j in mean value form."""
    cs = case(par, side); c = [arb(v.mid()) for v in th]; dth = [a - b for a, b in zip(th, c)]; O = acb(0); I1 = acb(1); OO = T1(O, O); out = []; ims = []; zC = [D(acb(v), [O]) for v in zc]; Z3 = [D(acb(v.v), [acb(x) for x in v.d]) for v in z]; e3 = D(acb(th[2]), [O, O, I1]); ZZ = [D(T1(acb(v.v), O), [OO] + [T1(acb(x), O) for x in v.d]) for v in z]; ee = D(T1(acb(th[2]), O), [OO, OO, OO, T1(I1, O)])
    for j in range(J):
        gap = 2 * (j + 1) if side == 'I' else 2 * j + 1; t0 = acb(float(guess[j].real), float(guess[j].imag)); a, b = pair(cs, zC, D(t0, [I1]), D(acb(c[2]), [O])); f0 = 1 - a.v * b.v; df0 = -(a.d[0] * b.v + a.v * b.d[0]); a, b = pair(cs, Z3, D(t0, [O, O, O]), e3); fth = [-(a.d[k] * b.v + a.v * b.d[k]) for k in range(3)]; f1 = f0 + sum(fth[k] * dth[k] for k in range(3)); n0 = f1 / df0; r = (mag(n0.real) * arb(1.2) + arb(1e-12)).upper(); ri = (mag(n0.imag) * arb(1.2) + arb(1e-12)).upper(); ok = False
        for k in range(7):
            dT = acb(arb(0, 1) * r, arb(0, 1) * ri); T = t0 + dT; a, b = pair(cs, ZZ, D(T1(T, I1), [T1(I1, O), OO, OO, OO]), ee); h = [-(a.d[k] * b.v + a.v * b.d[k]).d for k in range(4)]; ft = df0 + h[0] * dT + sum(h[k + 1] * dth[k] for k in range(3))          # h: f_tt, f_t,th
            if ft.contains(O): return None, 'slope %s %d r %.4f' % (side, j + 1, float(r))
            N = t0 - f1 / ft
            if T.real.contains_interior(N.real) and T.imag.contains_interior(N.imag): ok = True; break
            r = max(r, (mag((N - t0).real) * arb(1.1)).upper(), key=float); ri = max(ri, (mag((N - t0).imag) * arb(1.1)).upper(), key=float)
        if not ok: return None, 'root %s %d r %.4f' % (side, j + 1, float(r))
        if not (N.imag > 0 and N.real > gap - 1 and N.real < gap + 1): return None, 'place %s %d' % (side, j + 1)
        g = [fth[k] + h[k + 1] * dT for k in range(3)]; rc = (mag(f0) / low(df0) * 4 + arb(1e-11)).upper(); Tc = acb(t0.real + arb(0, 1) * rc, t0.imag + arb(0, 1) * rc); a, b = pair(cs, zC, D(Tc, [I1]), D(acb(c[2]), [O])); dc = -(a.d[0] * b.v + a.v * b.d[0])
        if dc.contains(O) or not (T.real.contains(Tc.real) and T.imag.contains(Tc.imag)): return None, 'centre slope %s %d' % (side, j + 1)
        Nc = t0 - f0 / dc
        if not (Tc.real.contains_interior(Nc.real) and Tc.imag.contains_interior(Nc.imag)): return None, 'centre %s %d' % (side, j + 1)
        out.append(((Nc * Nc - 1).arg(), [(-(2 * N * g[k]) / (ft * (N * N - 1))).imag for k in range(3)])); ims.append(float(N.imag.lower() * N.real.lower()))
    return out, min(ims)
QB = arb(1) / 5          # |Im t| <= QB in the far gaps
def far(par, side, z):
    """Checks for all t >= first far gap, all eps <= E0.  Returns constants for the bound of the sum, or the name of the check that fails."""
    cs = case(par, side); c1 = 2 * J + 2 if side == 'I' else 2 * J + 1; tJ = c1 - 1; uJ = 1 / arb(tJ); A1 = []; A2 = []; ims = lambda r: arb(0, 1) * r
    yg = [0, .02, .05, .08, .11, .14, .17, .2]; w = acb(1, ims(QB / tJ))
    for k in range(len(yg) - 1):
        c = dict(y=(yg[k], yg[k + 1]), e1=arb(0), e2=arb(0), bb=arb(10), Y=arb(0), R1=arb(0), R2=arb(0), R3=arb(0), kap=arb(0))
        for u1, u2 in ((arb(0), uJ / 3), (uJ / 3, uJ * 2 / 3), (uJ * 2 / 3, uJ)):
            if u1 * arb(max(yg[k] - 1e-3, 0)) > E0: continue
            ur, yr = hull(u1, u2), hull(max(yg[k] - 1e-3, 0), yg[k + 1] + 1e-3); e = hull(0, min(E0.upper(), (u2 * arb(yg[k + 1] + 1e-3)).upper(), key=float)); q = E12(cs, z, D(ur / w, [-(ur / w)]), D(yr * w, [yr * w]), e); E1, E2, BB = q['E1'], q['E2'], q['BB']
            if not (E1.v.real > 0 and E2.v.real > 0 and BB.v.real > 0): return 'A1 sign %s y %s' % (side, yg[k])
            G, hh = q['G'], q['hh']; s = D(ur / w, [-(ur / w)]) * (D(yr * w, [yr * w]) * q['s1'] + D(ur / w, [-(ur / w)]) * q['s2']); n1 = -(G * q['r1']) / BB; n2 = ((1 + s) * hh - G * q['r2']) / BB
            ph = max((mag(E1.v.imag) / lo(E1.v.real)).upper(), (mag(E2.v.imag) / lo(E2.v.real) + 3 * QB / tJ).upper(), key=float); cosp = 1 - ph * ph; dh = max((mag(E1.d[0]) / low(E1.v)).upper(), (mag(E2.d[0] - 2 * E2.v) / low(E2.v)).upper(), key=float) / cosp; wp = dh / 2 + mag(BB.d[0] / BB.v)
            e1, e2, bb = mag(E1.v), mag(E2.v), low(BB.v); Wm = (E0 * e1 + u2 * u2 * e2).sqrt() / bb; y2 = arb(yg[k + 1] + 1e-3); om = y2 / (1 - y2 * y2) * arb(1.01); N = n1.v * yr * w + n2.v * ur / w; Yb = 2 / PI * (Wm + mag(N.imag) + QB * E0 * 2); kap = 2 / PI * (Wm + mag(N) + om)
            if not (ph < arb(.5) and Yb < arb(.5) and 2 / PI * Yb.atanh() < QB and kap < arb(.95)): return 'A1 size %s y %s: Yb %s kap %s Wm %s' % (side, yg[k], Yb, kap, Wm)
            den = 1 - Yb * Yb; Xl = 2 / PI * (lo(N.real) - QB * E0 * 2 - Wm * (ph / 2 + mag(BB.v.imag) / lo(BB.v.real))); x0 = -Xl * 2 / PI / den          # W = sqrt(D/4)/BB is not quite real at complex t
            if not x0 < arb(.1): return 'A1 side %s y %s: %s' % (side, yg[k], x0)          # Re t >= c - 0.1
            C1 = mag(n1.v + n1.d[0]) + arb(1.01) / (1 - y2 * y2); C2 = mag(n2.d[0] - n2.v); f = (2 / PI) ** 2 / den * (1 + arb(1) / tJ) ** 2          # rho on Q_c: 1/Re t <= 1/(c-1) <= (1/c)(1 + 1/tJ)
            for nm, v in (('e1', e1), ('e2', e2), ('Y', 2 / PI * Wm), ('R1', f * C1), ('R2', f * C2), ('R3', f * wp / bb), ('kap', kap)): c[nm] = max(c[nm], v.upper(), key=float)
            c['bb'] = min(c['bb'], bb.lower(), key=float)
        c['tau'] = (2 / PI * c['kap'] / (1 - c['kap'] ** 2)).upper(); A1.append(c)
    yg = [.2]; e = hull(0, E0)
    while yg[-1] < .705: yg.append(min(.705, yg[-1] + .005))
    for k in range(len(yg) - 1):
        y1, y2 = arb(yg[k]), arb(yg[k + 1]); w = acb(1, ims(QB * E0 / (y1 - 2 * E0))); yr = hull(y1 - E0 * 2, y2 + E0 * 2); y = D(yr * w, [yr * w]); u = e / y; u = D(e / y.v, [-(e / y.v)]); q = E12(cs, z, u, y, e); F = q['E1'] + e * (q['E2'] / (y * y)); BB = q['BB']
        if not (F.v.real > 0 and BB.v.real > 0): return 'A2 sign %s y %.2f' % (side, yg[k])
        h = u * q['hh']; r = y * q['r1'] + u * q['r2']; ss = u * (y * q['s1'] + u * q['s2']); N = ((1 + ss - r) / (q['G'] - h) - (1 + ss + r) / (q['G'] + h)) / 2; W0 = mag(F.v).sqrt() / low(BB.v); Wm = E0.sqrt() * W0; ylo, yhi = lo(yr), up(yr); omlo = (ylo / (1 + E0)).atanh(); omd = yhi / ((1 - E0) ** 2 - yhi * yhi); Yb = 2 / PI * (Wm + mag(N.v.imag) + QB * E0 * omd / ylo * arb(1.01)); Xl = 2 / PI * (lo(N.v.real) + omlo - QB * E0 * omd / ylo * arb(1.01) - Wm * (mag(F.v.imag) / lo(F.v.real) / 2 + mag(BB.v.imag) / lo(BB.v.real)))
        if not (Yb < arb(.9) and Xl > 0 and 2 / PI * Yb / (Xl * Xl + (1 - Yb) ** 2) < QB):          # |Im arctan(X+iY)| <= |Y|/(X^2+(1-|Y|)^2)
            return 'A2 size %s y %.2f: Yb %s Xl %s | Wm %s ImN %s omd %s N %s om %s' % (side, yg[k], Yb, Xl, Wm, N.v.imag, omd, N.v.real, omlo)
        kd = 2 / PI * (omd * arb(1.01) + mag(N.d[0]) + Wm * (mag(F.d[0] / F.v) / 2 + mag(BB.d[0] / BB.v))); R = 2 / PI / ylo * kd / (1 + Xl * Xl - Yb * Yb); Y0 = 2 / PI * Wm; v = hull(1 - Y0, 1 + Y0); ph = up(v / (Xl * Xl + v * v)); ph = min(ph, up(1 / (1 - Y0 * Y0)), key=float); A2.append(((y2 - y1).upper(), y1, (2 / PI * 2 / PI * W0 * ph).upper(), (R * arb(1.03)).upper()))          # q(c) <= sqrt(eps) a,  rho <= eps R
    km = arb(1) / 2 if cs['E'] else arb(1); B = []; yg = [.7]          # chart next to t = m:  eta = 1 - y, kp = eps/eta <= km
    while yg[-1] < .996: yg.append(yg[-1] + max(.003, .018 * (1 - yg[-1])))
    yg[-1] = 1.; nB = len(yg) - 1
    for k in range(nB):
        eta1, eta2 = 1 - arb(yg[k + 1]), 1 - arb(yg[k]); last = k == nB - 1; kmax = km if last else min(km, (E0 / (eta1 - 2 * E0)).upper(), key=float); nk = 110 if last else max(1, int(float(kmax) * 110) + 1); a_ = arb(0); R_ = arb(0); qh = QB if yg[k] < .9 else arb(1) / 25 if yg[k] < .99 else arb(1) / 100          # |Im t| <= qh here
        for i in list(range(nk)) + ([nk // 8 - 1] if last else []):          # the gap that lies across the border of the two heights needs one height for all of it: cell nk//8 - 1 is checked with both (found by the second Claude)
            if last and i >= nk // 8: qh = arb(1) / 250
            kr = hull(kmax * i / nk, kmax * (i + 1) / nk); er = hull(0, min((eta2 + 2 * E0).upper(), (E0 / lo(kr)).upper(), key=float) if i else eta2 + 2 * E0) if last else hull(eta1 - 2 * E0, eta2 + 2 * E0); wn = acb(1, ims(qh * up(kr) * arb(1.1))); eta = D(er * wn, [-(er * wn)]); kp = D(kr / wn, [kr / wn]); y = D(acb(1 - er, ims(qh * E0)), [er * wn]); u = D(e / y.v, [-(e / y.v) * (er * wn) / y.v]); p = parts(cs, z, u, y, e); a0, b0, bh = z[0], z[1], cs['sg'] * z[2]; q = cs['q']
            Sm = sum(1 / (y - x * e) for x in q); Sp = sum(1 / (y + x * e) for x in q); g0 = a0 - b0 * y * y
            if cs['E']: Bp = (1 + y) * g0 + bh / 2 * e * Sm; Bm = (1 + y) * (g0 - bh / 2 * kp * Sp)
            else: Bp = (1 + e + y) * (a0 - b0 * (y + e) * (y + e)) + bh / 2 * e * Sm; Bm = (1 + y) * ((1 + kp) * (a0 - b0 * (y - e) * (y - e)) - bh / 2 * kp * Sp)
            Gh = (Bp + Bm) / 2; Bh = Bp * Bm; h = p['hh'] / y; ss = p['s1'] + e * (p['s2'] / (y * y)); r = y * p['r1'] + e * (p['r2'] / y); X = eta * Gh * ss - h * r; Eh = -X * (2 * Gh + kp * X) - kp * h * h; Ap = 1 + e * ss + r; Am = 1 + e * ss - r
            if not (Bp.v.real > 0 and Bm.v.real > 0 and Eh.v.real > 0): return 'B sign %s y %.3f k %.2f' % (side, yg[k], float(kr.mid()))
            WB = (up(kr) * mag(Eh.v)).sqrt() / low(Bh.v); N = (Am / Bm - Ap / Bp) / 2; e2 = up(er); omd = ((1 / (1 - up(kr)) if cs['E'] else arb(1)) + e2) / 2 * arb(1.01); skew = qh * up(kr) * 2 + mag(Eh.v.imag) / lo(Eh.v.real) + mag(Bh.v.imag) / lo(Bh.v.real); tw = qh * up(kr) * arb(1.1); k0 = 2 / PI * (lo(N.v.real) - qh * E0 * omd - WB * skew - tw * (WB + mag(N.v.imag) + qh * E0 * omd)) / (1 + tw * tw)
            if not (k0 > arb(.008) and k0 > e2 * arb(1.2)): return 'B size %s y %.3f k %.2f: %s | N %s WB %s skew %s Eh %s Bh %s Ap %s Bp %s Am %s Bm %s' % (side, yg[k], float(kr.mid()), k0.str(3), N.v.str(4), WB.str(3), skew.str(3), Eh.v.str(4), Bh.v.str(4), Ap.v.str(4), Bp.v.str(4), Am.v.str(4), Bm.v.str(4))
            Xl = k0 / e2; qb = 1 / (2 * ((1 + Xl * Xl).sqrt() - 1)); Yb = 2 / PI * (WB + mag(N.v.imag) + qh * E0 * omd + tw * (mag(N.v) + 1)) / (lo(er) if lo(er) > 0 else arb(1e-9))
            if Yb * Yb < 1 + Xl * Xl: qb = min(qb.upper(), (Yb / (Xl * Xl + (1 - Yb) ** 2)).upper(), key=float)
            if not 2 / PI * qb < qh: return 'B height %s y %.3f k %.2f: %s' % (side, yg[k], float(kr.mid()), qb)
            om0 = e2 * (4 / e2).log() / 2 * arb(1.01); M0 = 2 / PI * (om0 + mag(N.v) + WB); M1 = 2 / PI * (e2 * omd + om0 + mag(N.d[0]) + WB * ((1 + mag(Eh.d[0] / Eh.v)) / 2 + mag(Bh.d[0] / Bh.v))); a_ = max(a_, ((2 / PI) ** 2 * mag(Eh.v).sqrt() / (low(Bh.v) * k0 ** 2) * e2.sqrt()).upper(), key=float); R_ = max(R_, (2 / PI * (M0 + M1) / (k0 ** 2 - (e2 * (1 + tw)) ** 2) * arb(1.03)).upper(), key=float)
        B.append(((arb(yg[k + 1]) - arb(yg[k])).upper(), arb(yg[k]), a_, R_))
    return dict(A1=A1, A2=A2, B=B, tJ=tJ, c1=c1)
def Iab(a, b, t1, t2):          # int_{t1}^{t2} sqrt(a + b/t^2) dt/t
    v = lambda t: (a + b / (t * t)).sqrt(); sa = a.sqrt(); F = lambda t: sa * (t * (sa + v(t))).log() - v(t); return F(t2) - F(t1)
def tail_sum(c):
    """Upper bound of the sum of theta_j over all far gaps, for every eps in (0, E0].  theta <= 2 q/p * d with p >= c - 0.1, q <= (2/pi) Im arctan kappa(c) + rho |t - c|.
    A1: q(c)/c is below a convex falling function, so its value at c is at most half its integral over [c-1, c+1]."""
    tJ = arb(c['tJ']); d = (1 + arb(.1) / (tJ - 1)) / (1 - arb(1.05) / (tJ * tJ)); y0 = arb(.02); A = c['A1']
    def part(b, e, t1, t2): return Iab(e * b['e1'], b['e2'], t1, t2) * ((2 / PI) ** 2 / (b['bb'] * (1 - b['Y'] ** 2)) + b['R3'] * b['tau'] / t1) + b['tau'] * (b['R1'] * e * (t2 / t1).log() + b['R2'] / (2 * t1 * t1))
    def rest(e): return sum(part(b, e, arb(b['y'][0]) / e, arb(b['y'][1]) / e + 2) for b in A[1:]) + sum(dy * (e.sqrt() * a + e * R) / (y1 - 2 * e) for dy, y1, a, R in c['A2'] + c['B'])          # rises with eps;  every box is wider by 2 E0 on both sides, so its constant holds on the whole cell [c-1, c+1]
    worst = arb(0); first = None; e = E0
    while e > arb(1e-14):
        n = e / arb(1.02); S = (part(A[0], e, tJ, y0 / n + 2) + rest(e)) * d; worst = max(worst, S.upper(), key=float); first = S.upper() if first is None else first; e = n if e > E0 / 3 else e / arb(1.25); 
        if e < E0 / 3: 
            S = (part(A[0], e * arb(1.25), tJ, y0 / e + 2) + rest(e * arb(1.25))) * d; worst = max(worst, S.upper(), key=float)
    b = A[0]; S = (((2 / PI) ** 2 / (b['bb'] * (1 - b['Y'] ** 2)) + b['R3'] * b['tau'] / tJ) * ((e * b['e1']).sqrt() * (y0 / (e * tJ) + 1).log() + b['e2'].sqrt() / tJ) + b['tau'] * (b['R1'] * e * (y0 / (e * tJ) + 1).log() + b['R2'] / (2 * tJ * tJ)) + rest(e)) * d          # eps < 1e-14: sqrt(a+b) <= sqrt a + sqrt b; every term rises with eps
    return max(worst, S.upper(), key=float), first
GUESS = {}
def guess(par, p1, p2, e):          # approximate roots, followed from the centre of the square (no proof needed here)
    import fam; phi = np.array([[float(v) for v in r] for r in FAMILY[par]]) / 1000.; key = (par, round(e * 1e9))
    if key not in GUESS: GUESS[key] = {(0., 0.): {sd: 2. * np.arange(1, J + 1) + (0 if sd == 'I' else -1) + .05 + .15j for sd in ('I', 'II')}}
    known = GUESS[key]; q0 = min(known, key=lambda q: abs(q[0] - p1) + abs(q[1] - p2)); t = dict(known[q0]); n = max(1, int(np.ceil(max(abs(q0[0] - p1), abs(q0[1] - p2)) / .1)))
    for k in range(1, n + 1):
        a, b = q0[0] + (p1 - q0[0]) * k / n, q0[1] + (p2 - q0[1]) * k / n; z = fam.complete(par, phi[0] + a * phi[1] + b * phi[2], e)
        for sd in ('I', 'II'):
            cs = case(par, sd); c = 2. * np.arange(1, J + 1) + (0 if sd == 'I' else -1); r, st = cf.roots(cs, z, e, c, t0=t[sd], its=30)
            if not ((r.imag > 0).all() and (abs(r.real - c) < 1).all() and st < 1e-6): return None
            t[sd] = r
        known[(a, b)] = dict(t)
    return t
def unique(par, G):
    """For every (p1, p2) in the square and every eps <= E0 there is at most one solution of E1..E5 in the box G."""
    I = arb(0, 1); Z = arb(0); fr = free(par, I, I); z = [None] * 11
    for k, i in enumerate(DEP): z[i] = D(G[k], [arb(int(k == l)) for l in range(5)])
    for v, i in zip(fr, FREE): z[i] = D(v, [Z] * 5)
    J = residuals(par, z, D(hull(0, E0), [Z] * 5), NUM)[0]; C = np.linalg.inv(np.array([[float(v.d[k].mid()) for k in range(5)] for v in J])); w = [arb(1), arb(1), arb(20), arb(20), arb(20)]
    E = [[mag(arb(int(i == k)) - sum(arb(float(C[i][l])) * J[l].d[k] for l in range(5))) for k in range(5)] for i in range(5)]; q = [sum(E[i][k] * w[k] for k in range(5)) / w[i] for i in range(5)]; return all(v < 1 for v in q), max(float(v.upper()) for v in q)
def cell(par, P1, P2, es=None, tail=True):
    """es: list of eps intervals that cover (0, E0]"""
    out = {'im': 9., 'FI': [], 'FII': []}; g = None; es = es or [hull(E0 * k / 4, E0 * (k + 1) / 4) for k in range(4)]; box = None
    for e in es:
        th = (P1, P2, e); ok, zc, z, wide = krawczyk(par, *th)
        if not ok: return 'krawczyk'
        zb = [v.v for v in z]; box = zb if box is None else [a.union(b) for a, b in zip(box, zb)]
        if not positive(par, zb): return 'positive'
        g = guess(par, float(P1.mid()), float(P2.mid()), float(e.mid())); dth = [v - arb(v.mid()) for v in th]
        if g is None: return 'guess'
        for side in ('I', 'II'):
            r, im = first_roots(par, side, zc, z, th, g[side])
            if r is None: return im
            sg = [1] + [-1 if side == 'I' else 1] * (J - 1); out['F' + side].append(sum(s * v[0] for s, v in zip(sg, r)) + sum(sum(s * v[1][k] for s, v in zip(sg, r)) * dth[k] for k in range(3)) - (PI if side == 'II' else 0)); out['im'] = min(out['im'], im)
    out['box'] = box
    if tail:
        for side in ('I', 'II'):
            c = far(par, side, box)
            if isinstance(c, str): return c
            out['S' + side] = tail_sum(c)
    return out
if __name__ == '__main__':
    import time
    par = int(sys.argv[1]); r = float(sys.argv[2])
    for P1, P2 in ((0, 0), (-1, 1), (1, -1), (1, 1), (-1, -1)):
        r_ = arb(0, 1) * arb(r); t = time.time(); ok, zc, z, w = krawczyk(par, arb(P1) + r_, arb(P2) + r_, hull(0, E0)); zb = [v.v for v in z]; o = []
        for side in ('I', 'II'):
            t1 = time.time(); c = far(par, side, zb); t2 = time.time()
            if isinstance(c, str): o.append(c); continue
            S, S0 = tail_sum(c); f = lambda L: float(sum((dy + 2 * E0) * (E0.sqrt() * a + E0 * R) / (y1 - 2 * E0) for dy, y1, a, R in L) / PI); o.append('%s: S/pi %.4f (at E0 %.4f, middle %.4f, end %.4f)  %.1f s %.1f s' % (side, float(S / PI), float(S0 / PI), f(c['A2']), f(c['B']), t2 - t1, time.time() - t2))
        print(par, P1, P2, r, ' | '.join(o), flush=True)
