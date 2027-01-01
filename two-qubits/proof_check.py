"""Every step of the proof for k = 2, 3 in exact arithmetic (sympy, Fractions).  Lucy, 12-31.   python proof_check.py"""
import sympy as sp
from fractions import Fraction as Q
m, T, x, n = sp.symbols('m T x n'); ok = lambda name, v: print(('ok   ' if v else 'FAIL ') + name)
def pos(p, var, start, step=1):          # polynomial > 0 for all var >= start: shifted coefficients all >= 0, constant > 0
    c = sp.Poly(sp.expand(p.subs(var, start + step * n)), n).all_coeffs(); return all(k >= 0 for k in c) and c[-1] > 0
def common(A, B):
    M1 = m * (m + 1); G = 2 * (M1 - T) * (A - B - B * T) + 4 * B * T; h = A + B * (2 * M1 - 1) - 3 * B * T; s0 = m * (-A - B * m * (m + 2) + 3 * B * T); r0 = m * (B * T - A + B * (m * m - 1) / 3 - B * M1 + 3 * B); return G, h, s0, r0
# ---------- odd m
N = 16 * (m - 1) * m * (m + 1) * (m + 3); Ao = 3 * (7 * m * m + 14 * m - 16) / N; Bo = 15 / N; Go, ho, so, ro = common(Ao, Bo)
# ---------- even m
E2 = 16 * m * m * (m + 1) * (m + 2) * (m - 2) * (m + 4); M = m * (m + 2); Ae = 3 * (7 * M + 4) * (M - 4) / E2; Be = 15 * (M + 4) / E2; K = (Ae + Be * M) / (m + 1); Ge, he, se, re = common(Ae, Be); M1 = m * (m + 1)
def rho(k):
    if k % 2: g = lambda v: Q(3 * (7 * k * k + 14 * k - 16 - 5 * v * v), 16 * (k - 1) * k * (k + 1) * (k + 3)); return {v: (k + v) * g(v) for v in range(-k + 2, k + 1, 2)}, g          # keys nu
    P = k * (k + 2); D = 16 * k * k * (k + 1) * (k + 2) * (k - 2) * (k + 4); A = Q(3 * (7 * P + 4) * (P - 4), D); B = Q(15 * (P + 4), D); K_ = (A + B * P) / (k + 1); g = lambda v: A - B * v * v - (K_ if v == 0 else 0); return {v + 1: (k - v) * g(v) for v in range(-k, k - 1, 2)}, g          # keys nu = tau + 1
def direct(G_, H_, g0):          # f T prod (a^2 - T)^2 is a polynomial in T; True if it is positive for every real T except T = 0, so that f has the sign of T
    add = lambda *P: [sum((p[i] for p in P if i < len(p)), Q(0)) for i in range(max(map(len, P)))]; mul = lambda p, q: [sum((p[j] * q[i - j] for j in range(max(0, i - len(q) + 1), min(i + 1, len(p)))), Q(0)) for i in range(len(p) + len(q) - 1)]; by = lambda c, p: [Q(c) * v for v in p]
    def prod(skip=None):
        p = [Q(1)]
        for b in G_:
            if b != skip: p = mul(p, [Q(b * b), Q(-1)])
        return p
    D = prod(); X = [Q(0), Q(1)]; TR = add(by(-Q(g0), D), mul(X, add(*[by(G_[b], prod(b)) for b in G_]))); S1 = add(D, *[by(H_[b], prod(b)) for b in G_]); W = add(mul(X, mul(D, D)), mul(TR, TR), by(-1, mul(X, mul(S1, S1)))); z = 0
    while W[0] == 0: W = W[1:]; z += 1
    while W[-1] == 0: W = W[:-1]
    P = sp.Poly([sp.Rational(v.numerator, v.denominator) for v in reversed(W)], T); return z % 2 == 0 and W[-1] > 0 and P.count_roots() == 0, W
good = True; sq = True; split = True; sums = True; small = []
for k in range(3, 44):
    r, g = rho(k); good &= sum(r.values()) == 1 and min(r.values()) > 0 and sum(a * (v - Q(1, 2)) for v, a in r.items()) == Q((1 if k % 2 else -1) * k, 4) and k * sum(a / v for v, a in r.items()) == (1 if k % 2 else -1)
    Phi = lambda s: sum(a / (v - s) for v, a in r.items()); Psi = lambda t: sum(a / (v - 1 - t) for v, a in r.items())
    for s in (Q(1, 3), Q(5, 2), Q(29, 7), Q(k) + Q(3, 5)):
        if k % 2:          # (I) is a square; (II) = 1 + T R^2 - (1+S)^2 with R, S as in the text
            L = sum(g(v) / (v - s) for v in range(-k, k + 1, 2)); sq &= 1 - (k * k - s * s) * Phi(s) * Phi(-s) == ((k * k - s * s) * L - s / k) ** 2
            f = Psi; a = range(2, k, 2); Ga = {b: (k - b) * r[b + 1] + (k + b) * r[1 - b] for b in a}; Ha = {b: b * ((k - b) * r[b + 1] - (k + b) * r[1 - b]) for b in a}; G0 = k * r[1]; e = 1; G, h, s0, r0 = Go, ho, so, ro
        else:
            L = sum(g(v) / (v - s) for v in range(-k, k + 1, 2)); sq &= 1 - (k * k - s * s) * Psi(s) * Psi(-s) == ((k * k - s * s) * L + s / k) ** 2 or 1 - (k * k - s * s) * Psi(s) * Psi(-s) == ((k * k - s * s) * L - s / k) ** 2
            f = Phi; a = range(1, k, 2); Ga = {b: (k + b) * r[b] + (k - b) * r[-b] for b in a}; Ha = {b: b * ((k - b) * r[-b] - (k + b) * r[b]) for b in a}; G0 = 0; G, h, s0, r0 = Ge, he, se, re
        t2 = s * s; R = -Q(G0) / t2 + sum(Ga[b] / (b * b - t2) for b in a); S = sum(Ha[b] / (b * b - t2) for b in a); split &= 1 - (k * k - t2) * f(s) * f(-s) == 1 + t2 * R * R - (1 + S) ** 2
        ev = lambda p: (lambda q: Q(int(q.p), int(q.q)))(sp.Rational(p.subs({m: k, T: sp.Rational(t2.numerator, t2.denominator)})))
        if k < 12:
            if k % 2: C = sum(Q(1) / (b * b - t2) for b in a) - Q(1, 2) / t2; split &= R == ev(G) * C + ev(r0) and 1 + S == 1 + ev(s0) - 2 * t2 * ev(h) * C
            else: C = sum(Q(1) / (b * b - t2) for b in a); d1 = ev(M1 * K / (1 - T)); split &= R == ev(G) * C + ev(r0) - d1 and 1 + S == 1 + ev(s0) + d1 - 2 * t2 * ev(h) * C
    sums &= sum(Ga.values()) + G0 == Q(3 * k + 2, 4) and sum(Ha.values()) == -Q(k, 2) and (k % 2 == 0 or G0 == Q(21, 16)) and (k % 2 or sum(Ha[b] / Q(b * b) for b in a) == 0) and all(Ha[b] < 0 for b in a if b > 1) and min(Ga.values()) > 0
    if k <= 40: small.append(direct(Ga, Ha, G0))
ok('sum rho = 1, all rho > 0, T_zz = 0, (C), exact for m = 3..43 (rational functions of bounded degree, so for every m)', good); ok('one of the two is a perfect square, exact', sq); ok('the other = 1 + T R^2 - (1+S)^2, and R = G C + r0, 1 + S = E - 2 T h C, exact', split); ok('sum G = (3m+2)/4, sum H = -m/2, G0 = 21/16 (odd), sum H/a^2 = 0 (even), H < 0 beyond a = 1, exact', sums)
# ---------- 0 < T < m^2, odd: P = G^2 - 4 T h^2 - (G E + 2 T h r)^2
P = sp.factor(sp.together(Go ** 2 - 4 * T * ho ** 2 - (Go * (1 + so) + 2 * T * ho * ro) ** 2)); q = 2200 * T ** 2 * m + 4800 * T ** 2 - 5600 * T * m ** 3 - 16615 * T * m ** 2 + 4220 * T * m + 18420 * T + 3528 * m ** 5 + 13671 * m ** 4 - 2940 * m ** 3 - 37044 * m ** 2 + 4704 * m + 7056
ok('odd: P = 9 (m^2 - T) q / (1024 m^2 (m-1)^2 (m+1)^2 (m+3)^2)', sp.simplify(P - 9 * (m ** 2 - T) * q / (1024 * m ** 2 * (m - 1) ** 2 * (m + 1) ** 2 * (m + 3) ** 2)) == 0)
ok('odd: q falls on [0, m^2] and q(m^2) > 0 for m >= 3', pos(-sp.diff(q, T).subs(T, m * m), m, 3) and pos(q.subs(T, m * m), m, 3))
# ---------- 0 < T < m^2, even
D1 = M1 * K / (1 - T); Pe = sp.factor(sp.together(Ge ** 2 - 4 * T * he ** 2 - (Ge * (1 + se + D1) + 2 * T * he * (re - D1)) ** 2)); den = 1024 * m ** 6 * (T - 1) ** 2 * (m - 2) ** 2 * (m + 1) ** 2 * (m + 2) ** 2 * (m + 4) ** 2; c3 = sp.cancel(sp.together(Pe * den / (9 * T * (m ** 2 - T)))); c3 = sp.Poly(sp.expand(c3), T, m); ok('even: P = 9 T (m^2 - T) c / (...)^2, c a cubic in T', c3.degree(T) == 3)
y = sp.symbols('y'); w = sp.expand(sp.numer(sp.together(c3.as_expr().subs(T, (2 + m * m * y) / (1 + y))))); bad = []
for (i,), co in sp.Poly(w, y).terms():
    if not pos(co, m, 6, 1): bad.append((i, sp.factor(co)))
ok('even: c > 0 on [2, m^2] for m >= 6 (T = (2 + m^2 y)/(1+y), all coefficients positive)', not bad); print('     left over:', bad[:3]) if bad else None
# ---------- why these two sides decide it: on the line 2 T h R + G W = Z (W = 1 + S) the smallest value of T R^2 - W^2 is -Z^2 / (G^2 - 4 T h^2)
g_, h_, R_, Z = sp.symbols('g_ h_ R_ Z'); F_ = T * R_ ** 2 - ((Z - 2 * T * h_ * R_) / g_) ** 2; R0 = sp.solve(sp.diff(F_, R_), R_)[0]; ok('the smallest value on the line', sp.simplify(F_.subs(R_, R0) + Z ** 2 / (g_ ** 2 - 4 * T * h_ ** 2)) == 0 and sp.simplify(sp.diff(F_, R_, 2) - 2 * T * (g_ ** 2 - 4 * T * h_ ** 2) / g_ ** 2) == 0)
# ---------- T >= m^2: |H_a| = 2 a^2 (A (m^2 - a^2) + B) with 0 < A <= 3/m^4 and 0 < B <= 1/(2 m^2)
v_ = True
for h_a, st in ((ho, 41), (he, 42)):
    A_ = sp.cancel(sp.together(-sp.diff(h_a, T))); B_ = sp.cancel(sp.together(h_a.subs(T, m * m))); v_ &= sp.simplify(h_a - A_ * (m * m - T) - B_) == 0
    for e_ in (A_, 3 / m ** 4 - A_, B_, 1 / (2 * m * m) - B_): u_, w_ = sp.fraction(sp.cancel(sp.together(e_))); v_ &= (pos(u_, m, st) and pos(w_, m, st)) or (pos(-u_, m, st) and pos(-w_, m, st))
ok('T >= m^2: the bounds for A and B, for every m >= 41', v_)
# ---------- small m directly
ok('m = 3 ... 40 directly: f has the sign of T (real zeros counted exactly)', len(small) == 38 and all(x for x, _ in small)); ok('m = 3: T (4 - T)^2 f = (73 T^2 - 306 T + 441) / 16', small[0][1] == [Q(441, 16), Q(-306, 16), Q(73, 16)])
