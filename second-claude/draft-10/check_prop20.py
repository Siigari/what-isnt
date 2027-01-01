"""Proposition 20 (two and three copies, the formula): every step of the printed proof, for all m >= 41 at once.   python check_prop20.py          (needs sympy, about ten seconds)

Written from the text of draft 10.  "For all m" means: the numerator and the denominator of the difference, written in the variable m - 41 (odd) or m - 42 (even), have only coefficients >= 0.
"""
import math
from fractions import Fraction as Fr
import sympy as sp

m, T, x, n, y, L = sp.symbols('m T x n y L'); Q = sp.Rational; a = sp.Symbol('a'); K = sp.Symbol('K', integer=True, positive=True); k = sp.Symbol('k', integer=True)


def pos(expr, start, step=1):
    """is this rational function of m positive for all m = start, start + step, ...?"""
    nu, de = sp.fraction(sp.factor(sp.together(expr))); s = []
    for p in (nu, de): c = sp.Poly(sp.expand(sp.expand(p).subs(m, start+step*n)), n).all_coeffs(); s.append(1 if min(c) >= 0 < c[-1] else -1 if max(c) <= 0 > c[-1] else 0)
    return s[0]*s[1] == 1


def zero(e): return sp.simplify(sp.together(e)) == 0
def sums(point, top):
    """sum of p(x) over x = point(1)^2, ..., point(top)^2"""
    def s(p): return sp.factor(sum(c*sp.expand(sp.summation(sp.expand(point**(2*e)), (k, 1, K))).subs(K, top) for (e,), c in sp.Poly(sp.expand(p), x).terms()))
    return s


evens, odds = sums(2*k, (m-1)/2), sums(2*k-1, m/2)          # a = 2, 4, ..., m-1 (m odd);  a = 1, 3, ..., m-1 (m even)
def divided(p): return sp.expand(sp.cancel((p-p.subs(x, T))/(x-T)))
ok = []
def check(text, value): ok.append(bool(value)); print('  %-108s %s' % (text, 'ok' if value else 'WRONG'))


print('odd m'); N = 16*(m-1)*m*(m+1)*(m+3); al, be = 3*(7*m**2+14*m-16)/N, 15/N; g = lambda v: al-be*v**2; A, B = (m-a)*(m+a+1)*g(a+1), (m+a)*(m-a+1)*g(a-1)
G = sp.expand(2*(m*(m+1)-x)*(al-be*(x+1))+4*be*x); h = sp.expand(al+be*(2*m*(m+1)-1)-3*be*x); G0 = sp.factor(m*(m+1)*g(1)); nus = lambda p: 2*sums(2*k-1, (m+1)/2)(p)
check('G_a = G(a^2), H_a = -2 a^2 h(a^2) with G of degree 2 and h of degree 1; G_0 = 21/16', zero(A+B-G.subs(x, a**2)) and zero(a*(A-B)+2*a**2*h.subs(x, a**2)) and G0 == Q(21, 16))
check('all rho > 0 (g falls in |nu| and g(m) > 0), sum rho = 1, 2 <u|M|u> = Tr M', pos(g(m), 5, 2) and zero(m*nus(al-be*x)-1) and zero(nus(x*(al-be*x))-Q(1, 2)-m/4))
check('G_a > 0; H_a < 0 (h falls and is > 0 at a = m-1); gamma = (3m+2)/4; sum H_a = -m/2', pos(h.subs(x, (m-1)**2), 5, 2) and zero(G0+evens(G)-(3*m+2)/4) and zero(evens(-2*x*h)+m/2))
def split(S, h0, pole):
    """r and E in R = G C + r, 1 + S = E - 2 T h C"""
    S2 = lambda p: sum(c*S(x**e) for (e,), c in sp.Poly(sp.expand(p), x).terms()); return S2(divided(G))+pole, 1-2*S2(divided(sp.expand(x*h)))+h0
GT, hT = G.subs(x, T), h.subs(x, T); r, E = split(evens, -hT, sp.cancel((GT-G.subs(x, 0))/(2*T))); p = (2200*m+4800)*T**2-(5600*m**3+16615*m**2-4220*m-18420)*T+3528*m**5+13671*m**4-2940*m**3-37044*m**2+4704*m+7056
check('0 < T < m^2: G^2 - 4 T h^2 - (G E + 2 T h r)^2 = 9 (m^2 - T) p / (1024 m^2 (m-1)^2 (m+1)^2 (m+3)^2)', zero(GT**2-4*T*hT**2-(GT*E+2*T*hT*r)**2-9*(m**2-T)*p/(1024*m**2*(m-1)**2*(m+1)**2*(m+3)**2)))
check('   p falls on [0, m^2] and p(m^2) = 128 m^5 + 1856 m^4 + 1280 m^3 - 18624 m^2 + 4704 m + 7056 > 0', pos(-sp.diff(p, T).subs(T, m**2), 41, 2) and zero(p.subs(T, m**2)-(128*m**5+1856*m**4+1280*m**3-18624*m**2+4704*m+7056)) and pos(p.subs(T, m**2), 41, 2))


def star(H2, S, missing, drop, start):
    """S* = sum |H_a| m^2/(m^2 - a^2) <= m (1 + L/4), L = ln 2m:  1/(m^2-a^2) = (1/(m-a) + 1/(m+a))/(2m); the m -+ a are odd numbers <= 2m-1 without `missing`; the sum of 1/q over odd q <= 2m-1 is at most 1 + L/2"""
    q = sp.expand(sp.cancel((H2.subs(x, m**2)-H2)/(m**2-x))); res = H2.subs(x, m**2); d = sp.expand(sp.together(m*(1+L/4)-m**2*(res*(1+L/2-missing)/(2*m)-(S(q)-drop*q.subs(x, 1))))); return pos(res, start, 2) and pos(d.coeff(L, 1), start, 2) and pos(d.coeff(L, 0), start, 2)


check('T >= m^2: S* <= m (1 + ln(2m)/4)', star(sp.expand(2*x*h), evens, 1/m, 0, 41))
check('   gamma^2 - 2 S* - S*^2/m^2 > 0, because 1 + ln(2m)/4 <= m/8 from m = 41 on', 1+math.log(82)/4 < 41/8 and pos(((3*m+2)/4)**2-m**2/4-m**2/64, 41))
Da = sp.expand(G0*G-x*h); check('T < 0: D_a convex in a^2, > 0 at a = 0, < 0 at a = m-1; sum D_a = 47 m/64 - 273/256 > 0', pos(sp.Poly(Da, x).coeff_monomial(x**2), 41, 2) and pos(Da.subs(x, 0), 41, 2) and pos(-Da.subs(x, (m-1)**2), 41, 2) and zero(evens(Da)-(47*m/64-Q(273, 256))) and pos(47*m/64-Q(273, 256), 41))

print('even m'); nn = m*(m+2); N = 16*m**2*(m+1)*(m+2)*(m-2)*(m+4); al, be = 3*(7*nn+4)*(nn-4)/N, 15*(nn+4)/N; d0 = 3*(3*nn-4)/(4*m*nn*(m-2)*(m+4)); g = lambda v: al-be*v**2
G = sp.expand(2*(m*(m+1)-x)*(al-be*(x+1))+4*be*x); h = sp.expand(al+be*(2*m*(m+1)-1)-3*be*x); hd = m*(m+1)*d0; G1, H1 = sp.factor(G.subs(x, 1)-hd), sp.factor(-2*h.subs(x, 1)+hd); taus = lambda p: p.subs(x, 0)+2*sums(2*k, m/2)(p)
check('all rho > 0, sum rho = 1, 2 <u|M|u> = Tr M', pos(g(m), 6, 2) and pos(al-d0, 6, 2) and zero(m*(taus(al-be*x)-d0)-1) and zero(taus(x*(al-be*x))-Q(1, 2)-m/4))
check('gamma = (3m+2)/4, sum H_a = -m/2, sum H_a/a^2 = 0 (that is m Phi(0) = -1), H_a < 0 for a > 1', zero(odds(G)-hd-(3*m+2)/4) and zero(odds(-2*x*h)+hd+m/2) and zero(odds(-2*h)+hd) and pos(h.subs(x, (m-1)**2), 42, 2))
check('9/4 <= G_1 <= 21/8, 0 < H_1 <= 1/4, all G_a <= 3 (G is convex: a = 3 and a = m-1)', pos(G1-Q(9, 4), 42, 2) and pos(Q(21, 8)-G1, 42, 2) and pos(H1, 42, 2) and pos(Q(1, 4)-H1, 42, 2) and pos(sp.Poly(G, x).coeff_monomial(x**2), 42, 2) and pos(3-G.subs(x, 9), 42, 2) and pos(3-G.subs(x, (m-1)**2), 42, 2))
GT, hT = G.subs(x, T), h.subs(x, T); r, E = split(odds, hd/(1-T), -hd/(1-T)); diff = sp.factor(sp.together(GT**2-4*T*hT**2-(GT*E+2*T*hT*r)**2)); den = 1024*m**6*(T-1)**2*(m-2)**2*(m+1)**2*(m+2)**2*(m+4)**2; c3 = sp.expand(sp.cancel(sp.together(diff*den/(9*T*(m**2-T)))))
w = sp.Poly(sp.expand(sp.numer(sp.together(c3.subs(T, (2+m**2*y)/(1+y))))), y); check('2 <= T < m^2: positive factor * T (m^2 - T) * cubic in T; with T = (2+m^2 y)/(1+y) all coefficients in y and m-6 are positive', sp.Poly(c3, T).degree() == 3 and zero(diff-9*T*(m**2-T)*c3/den) and all(pos(c, 6) for _, c in w.terms()))
check('0 < T < 1: G_1^2 - 2 H_1 - H_1^2 >= 81/16 - 1/2 - 1/16 > 0', Fr(81, 16)-Fr(1, 2)-Fr(1, 16) > 0)
total = sum(Fr(1, b*b-2) for b in range(3, 2001, 2)); tail = Fr(1, 2*1998); first = next(b for b in range(3, 3000, 2) if sum(Fr(1, c*c-2) for c in range(3, b+1, 2)) > Fr(27, 100))
check('1 < T <= 2: sum over odd a >= 3 of 1/(a^2-2) < 0.28 (draft 11; 0.27 in draft 10 was wrong)', total + tail < Fr(28, 100))          # changed by Lucy to the corrected constant; print('       the sum is %.5f and passes 0.27 at a = %d, so for even m >= %d the line in the paper is not true' % (float(total+tail), first, first+1))
check('   with 0.28 instead: true, and 3 * 0.28 + (9/7)(1/4) = %.3f <= 6/5, so the conclusion stays' % float(Fr(84, 100)+Fr(9, 28)), total+tail < Fr(28, 100) and Fr(84, 100)+Fr(9, 28) <= Fr(6, 5))
check('T >= m^2: S* <= m (1 + ln(2m)/4)', star(sp.expand(2*x*h), odds, 1/(m-1)+1/(m+1), 1, 42))
Da = sp.expand(2*G1*G-2*x*h); check('T < 0: D_a convex in a^2, > 0 at a = 0 and 3, < 0 at a = m-1; sum over a >= 3 at least 23 m/8 - 10 > 0', pos(sp.Poly(Da, x).coeff_monomial(x**2), 42, 2) and pos(Da.subs(x, 0), 42, 2) and pos(Da.subs(x, 9), 42, 2) and pos(-Da.subs(x, (m-1)**2), 42, 2) and pos(odds(Da)-Da.subs(x, 1)-(23*m/8-10), 42, 2) and pos(23*m/8-10, 42))


def both(mm, t):
    """(1 + T R^2 - (1+S)^2, the left side of (15)) at t^2 = T, from the definitions, in fractions"""
    if mm % 2: NN = 16*(mm-1)*mm*(mm+1)*(mm+3); gg = lambda v: Fr(3*(7*mm*mm+14*mm-16)-15*v*v, NN); rho = {v-1: (mm+v)*gg(v) for v in range(-mm+2, mm+1, 2)}; As = range(2, mm, 2); g0 = Fr(21, 16)
    else:
        q = mm*(mm+2); NN = 16*mm*mm*(mm+1)*(mm+2)*(mm-2)*(mm+4); gg = lambda v: Fr(3*(7*q+4)*(q-4)-15*(q+4)*v*v, NN)-(Fr(3*(3*q-4), 4*mm*q*(mm-2)*(mm+4)) if v == 0 else 0); rho = {v+1: (mm-v)*gg(v) for v in range(-mm, mm-1, 2)}; As = range(1, mm, 2); g0 = 0
    up = {b: (mm-b)*(mm+b+1)*gg(b+1) for b in As}; dn = {b: (mm+b)*(mm-b+1)*gg(b-1) for b in As}; R = -g0/t+sum((up[b]+dn[b])/(b*b-t) for b in As); S = sum(b*(up[b]-dn[b])/(b*b-t) for b in As)
    A1 = sum(c*v/(v*v-t) for v, c in rho.items()); B1 = sum(c/(v*v-t) for v, c in rho.items()); return 1+t*R*R-(1+S)**2, 1-(mm*mm-t)*(A1*A1-t*B1*B1)


vals = [(mm, t, *both(mm, t)) for mm in (41, 42, 43, 44, 77, 78) for t in (Fr(1, 3), Fr(5, 3), Fr(7), Fr(901, 2), Fr(99999, 7), Fr(-1, 5), Fr(-40), Fr(-5000))]
check('f = 1 + T R^2 - (1+S)^2 is the left side of (15), and its sign is right: 48 values in fractions, m = 41, ..., 78', all(u == v and (u >= 0) == (t > 0) for _, t, u, v in vals))
print('%d of %d lines hold' % (sum(ok), len(ok)))
