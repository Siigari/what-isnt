"""The five exact conditions E1..E5 for any size, in closed form (generic numbers: float, Dual, arb).
z = (a0, b0, beta, d1, d-1, d3, d-3, d5, d-5, d7, d-7), e = 1/m, par = m % 2, xi = nu (odd), 1 - nu (even).
E1: sum y/m = 1;  E2: sum xi y/m^2 = (1+2e)/4;  E3: Lambda_I(0) = -1 (odd), +1 (even);  E4: y(-1) = lam y(1);
E5: sum y/(nu-2) = lam - (1 - 2 sg e)/(1-e^2)  with  sum y/(nu-2) = Lambda_I(2)/(1-2e) (odd), -Lambda_I(-2)/(1+2e) (even)."""
from cf import LOC, case, lamq
def lamM(n, c, e): return sum(1 / (1 + e * (c - n + 2 * i)) for i in range(1, n + 1)) / n
def tt(v): return v * 1. / (v * v - 16)          # exact: v odd, |v| <= 9: used only through fractions below
def residuals(par, z, e, num=lambda p, q: p / q):
    a0, b0, be = z[0], z[1], z[2]; d = z[3:]; sg = 1 if par else -1; o1, o2 = 1 + e, 1 + 2 * e; xi = [v if par else 1 - v for v in LOC]; e2 = e * e
    S1 = o1 * (a0 - b0 * o2 / 3) + e * sum(d); S2o = o1 * o2 * (a0 / 3 - b0 * (3 + 6 * e - 4 * e2) / 15); lam4 = lamM(4, 0 if par else -1, e); inner = 1 - 16 * e2 * lam4 if not par else 1 - 16 * e2 * lam4 - 16 * e2 * e / (1 - 16 * e2)          # e * sum nu^2/(nu^2-16)
    if par: S1 = S1 + be * e2 / (1 - 16 * e2)
    S2 = S2o + e * sg * be * inner + e2 * sum(x * k for x, k in zip(xi, d))          # sum xi y / m^2;  inner: e * sum nu^2/(nu^2-16)  -> times e
    if par: K2 = S2o + e2 * be * (1 + 16 * e2 / (1 - 16 * e2)) + e2 * e * sum(v * v * k for v, k in zip(LOC, d))          # e^2 k2 = e^3 sum nu^2 y,  sum nu^2 tau = m + 16 m/(m^2-16)
    else: K2 = e2 * S1 - 2 * e * S2 + S2o + e2 * e * sum(x * x * k for x, k in zip(xi, d)) + e2 * be * (-2) * inner          # nu^2 = 1 - 2 xi + xi^2, sum xi^2 tau(1-xi) = -2 sum nu^2/(nu^2-16)
    k1 = num(sg, 4) + e / 2; lam = 4 * (1 + k1 * k1 - 2 * K2) / (1 - e2)
    cs = case(par, 'I'); s = cs['s']; q4 = lamq(cs, 4, e); l2 = -e * 2 * lamq(cs, 2, e); bh = sg * be; sig = 1 if par else -1
    if cs['E']: e0 = 0 * e; ge2 = lambda t: (1 - t * t * e2) * (a0 - b0 * t * t * e2); ek = lambda t: t * e * (1 - e) * (-(a0 + b0) + b0 * (1 - 2 * e) / 3 + b0 * t * t * e2)
    else:
        a1 = a0 - b0 * e2; g1, g2, g3, g4 = -(a1 + 2 * b0 * o1), -a1 + 2 * b0 * e2 - b0 * o1, 3 * b0, b0          # g_k / eps^2, eps^2, eps^4, eps^4
        ge2 = lambda t: o1 * a1 + e2 * (g1 * t + g2 * t * t) + e2 * e2 * (g3 * t * t * t + g4 * t * t * t * t); ek = lambda t: e * (g1 + g2 * t + g3 * (t * t * e2 + (1 - e2) / 3) + g4 * (t * t * t * e2 + t * (1 - e2) / 3))
    def Lam(t, L): A = 1 + ek(t) + bh / 2 * e * q4 * ((1 - 4 * e) * 4 * num(1, t - 4) - (1 + 4 * e) * 4 * num(1, t + 4)) + sum(k * (1 - x * e) * num(1, x - t) for x, k in zip(s, d)); B = ge2(t) + bh / 2 * (1 - t * e) * (num(1, t - 4) + num(1, t + 4)); return A + B * L
    L0 = Lam(0, 0 * e); L2 = Lam(2, l2) / (1 - 2 * e) if par else -Lam(-2, -l2) / (1 + 2 * e)
    y1 = a0 * (1 + (1 if par else 0) * e) - (b0 * (1 + e) * e2 if par else 0 * e) - be * num(1, 15) + d[0]; xm = -1 if par else 2; ym = (1 + xm * e) * (a0 - b0 * xm * xm * e2) + be * num(1, 15) + d[1]
    return [S1 - 1, S2 - o2 / 4, L0 + sig, ym - lam * y1, L2 - lam + (1 - 2 * sg * e) / (1 - e2)], lam
if __name__ == '__main__':          # the closed forms against the finished sizes
    import numpy as np
    D = np.load('numbers.npz'); w = 0
    for m, z in zip(D['m'], D['z']):
        if not z[11:].any(): w = max(w, max(abs(x) for x in residuals(int(m) % 2, z[:11], 1. / int(m))[0]))
    print('largest residual of E1..E5 over all sizes with 11 numbers: %.1e' % w)
