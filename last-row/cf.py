"""Closed forms for the last row, any size m = 1/eps (Lucy, 12-31).
Lambda(t) = 1 + sum_s (1 - s eps) y_s/(s-t) = A(t) + B(t) L(t),  f(t^2) = 1 - Lambda(t) Lambda(-t),  L(t) = sum_{|s|<=M, step 2} 1/(s-t).
Side E: s = xi (without xi = m), M = m-2.  Side O: s = xi - 1, M = m-1.   odd m: I = E, II = O;  even m: I = O, II = E.   nu = xi (odd m), 1 - xi (even m).
u = 1/t, y = t eps.   B(+-t) = Gc +- h,  A(+-t) = 1+s +- r,  h = u hh,  r = y r1 + u r2,  s = u (y s1 + u s2),
D/4 = u (y E1 + u E2),  kappa = (2/pi) [ om + ((1+s) h - r Gc)/(Gc^2-h^2) + i sqrt(D/4)/(Gc^2-h^2) ],  tan(pi (t-c)/2) = kappa(t),  c = middle of the gap."""
import numpy as np
LOC = [1, -1, 3, -3, 5, -5, 7, -7]
def case(par, side):
    E = (side == 'I') == bool(par); sg = 1 if par else -1
    q = {(1, 1): (4, -4), (0, 1): (-3, 5), (1, 0): (3, -5), (0, 0): (4, -4)}[(par, int(E))]
    pole = (lambda v: v if par else 1 - v) if E else (lambda v: v - 1 if par else -v)
    return dict(E=E, sg=sg, q=q, s=[pole(v) for v in LOC], cM=-2 if E else -1, side=side, par=par)
def lamq(cs, q, e): n = abs(q); return sum(1 / (1 + e * (cs['cM'] - n + 2 * i)) for i in range(1, n + 1)) / n          # L(q) = - eps q lamq
def parts(cs, z, u, y, e=None):
    """z = (a0, b0, beta, d1, d-1, d3, d-3, d5, d-5, d7, d-7)"""
    e = u * y if e is None else e; a0, b0, be = z[0], z[1], cs['sg'] * z[2]; d = z[3:]; q = cs['q']; y2 = y * y
    iq = [1 / (1 - k * k * u * u) for k in q]; ah = sum(iq); bh = sum(k * i for k, i in zip(q, iq)); lq = [(1 - k * e) * k * lamq(cs, k, e) for k in q]; ch = sum(l * i for l, i in zip(lq, iq)); dh = sum(l * k * i for l, k, i in zip(lq, q, iq))
    if cs['E']: ge = (1 - y2) * (a0 - b0 * y2); go = 0 * y; eo = (1 - e) * (-(a0 + b0) + b0 * (1 - 2 * e) / 3 + b0 * y2); ee = 0 * y
    else:
        a1 = a0 - b0 * e * e; ge = (1 + e) * a1 + y2 * (-a1 + 2 * b0 * e * e - b0 * (1 + e)) + b0 * y2 * y2; go = y2 * (-(a1 + 2 * b0 * (1 + e)) + 3 * b0 * y2)          # go = (odd part of g)/u
        eo = -a1 + 2 * b0 * e * e - b0 * (1 + e) + b0 * (1 - e * e) / 3 + b0 * y2; ee = -(a1 + 2 * b0 * (1 + e)) + b0 * (1 - e * e) + 3 * b0 * y2          # e_odd = y eo, e_even = eps ee
    hh = go + be / 2 * (ah - y * u * bh); G = ge + be / 2 * u * (u * bh - y * ah); w = [dk * (1 - s * e) / (1 - s * s * u * u) for dk, s in zip(d, cs['s'])]
    r1 = eo + be / 2 * u * u * ch; r2 = -sum(w); s1 = ee + be / 2 * u * u * dh; s2 = -sum(k * s for k, s in zip(w, cs['s'])); return dict(G=G, hh=hh, r1=r1, r2=r2, s1=s1, s2=s2, e=e)
def AB(cs, z, u, y): p = parts(cs, z, u, y); h = u * p['hh']; r = y * p['r1'] + u * p['r2']; s = u * (y * p['s1'] + u * p['s2']); return 1 + s + r, 1 + s - r, p['G'] + h, p['G'] - h
def E12(cs, z, u, y, e=None):
    p = parts(cs, z, u, y, e); G, hh = p['G'], p['hh']; k1, k2 = hh * p['r1'] - G * p['s1'], hh * p['r2'] - G * p['s2']; X = -u * (y * k1 + u * k2); W = 2 * G + X; E1, E2 = k1 * W, k2 * W - hh * hh; h = u * hh; r = y * p['r1'] + u * p['r2']; s = u * (y * p['s1'] + u * p['s2'])
    return dict(E1=E1, E2=E2, D=u * (y * E1 + u * E2), BB=G * G - h * h, num=(1 + s) * h - r * G, **p)
def omega(cs, t, e):          # tail sum_{|s| > M} 1/(s-t)
    from scipy.special import digamma; M = 1 / e + cs['cM']; return .5 * (digamma((M + 2 + t) / 2) - digamma((M + 2 - t) / 2))
def kappa(cs, z, t, e): q = E12(cs, z, 1 / t, t * e); return 2 / np.pi * (omega(cs, t, e) + q['num'] / q['BB'] + 1j * np.sqrt(q['D'] + 0j) / q['BB'])
def Lam(cs, z, t, e):
    Ap, Am, Bp, Bm = AB(cs, z, 1 / t, t * e); L = np.pi / 2 * (np.tan(np.pi * t / 2) if cs['side'] == 'I' else -1 / np.tan(np.pi * t / 2)) - omega(cs, t, e); return Ap + Bp * L, Am - Bm * L
def centres(cs, e): M = int(round(1 / e)) + cs['cM']; return np.arange(2., M, 2) if cs['side'] == 'I' else np.arange(1., M, 2)
def roots(cs, z, e, c, t0=None, its=60):          # Newton on Lambda(t) Lambda(-t) = 1, start from the fixed point
    t = c + .1 + .1j if t0 is None else t0.astype(complex)
    if t0 is None:
        for _ in range(6): k = kappa(cs, z, t, e); k = np.where(k.imag > 0, k, k.real + 1e-3j); t = c + 2 / np.pi * np.arctan(k)
    def f(t): a, b = Lam(cs, z, t, e); return 1 - a * b
    for _ in range(its):
        h = 1e-5; F = f(t); D = (f(t + h) - f(t - h)) / (2 * h); st = F / D; st = st / np.maximum(1, abs(st) / np.maximum(.3 * abs(t.imag), 1e-6)); t = t - st
        if abs(st).max() < 1e-13: break
    return t, abs(st).max()
def theta(t): return np.angle(t * t - 1)
