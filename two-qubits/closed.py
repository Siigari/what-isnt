"""Closed formula for rho (Lucy, 12-31).  Idea: if rho_nu = (m + e nu) g_nu with g even in nu, then 1 - (m^2-s^2) Phi(s) Phi(-s) is a perfect square, so (I) holds exactly; the same for (II) with tau.
odd m : (I) exact, rho_nu = (m+nu) g(nu), nu odd in [-m, m], g = A - B nu^2.      even m: (II) exact, rho_tau = (m-tau) g(tau), tau even in [-m, m], g = A - B tau^2 (tau != 0), g(0) = A - K.
All rational; the three conditions (sum 1, T_zz = 0, (C)) are checked in exact arithmetic, the other pair of inequalities on a grid.   python closed.py"""
import sys, numpy as np
from fractions import Fraction as Q
sys.path.insert(0, '.')
from formula import levels, margins
def rho_exact(m):
    M = m * (m + 2); out = []
    if m % 2:
        N = 16 * (m - 1) * m * (m + 1) * (m + 3); g = lambda x: Q(3 * (7 * M - 16 - 5 * x * x), N)
        for c in range(1, m + 1): nu = c if c % 2 else -(c - 1); out.append((m + nu) * g(nu))
    else:
        N = 16 * m * m * (m + 1) * (m + 2) * (m - 2) * (m + 4); A = Q(3 * (7 * M + 4) * (M - 4), N); B = Q(15 * (M + 4), N); K = (A + B * M) / (m + 1)
        for c in range(1, m + 1): tau = c - 1 if c % 2 else -c; out.append((m - tau) * (A - B * tau * tau - (K if tau == 0 else 0)))
    return out
if __name__ == '__main__':
    bad = []
    for m in list(range(3, 61)) + [80, 81, 100, 101, 200, 201, 400, 401]:
        r = rho_exact(m); mu = [Q((-1) ** (c - 1) * (2 * c - 1), 2) for c in range(1, m + 1)]
        ex = (sum(r) == 1, sum(a * b for a, b in zip(r, mu)) == sum(mu) / 2, m * sum(a / (b + Q(1, 2)) for a, b in zip(r, mu)), min(r) > 0)
        mg = margins(np.array([float(x) for x in r]), m); ok = ex[0] and ex[1] and abs(ex[2]) == 1 and ex[3] and min(mg) > -1e-7
        if not ok: bad.append(m)
        if m < 9 or m in (20, 21, 60, 200, 201, 401): print('m', m, 'sum=1', ex[0], 'Tzz=0', ex[1], '(C)', ex[2], 'positive', ex[3], 'slacks I real, I imag, II real, II imag', [round(float(x), 4) for x in mg])
    print('fails for m =', bad)
