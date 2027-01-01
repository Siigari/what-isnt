"""The family at finite size: free numbers phi = (beta, d-3, d5, d-5, d7, d-7) = phi0 + p1 phi1 + p2 phi2; a0, b0, d1, d-1, d3 from E1..E5."""
import numpy as np
from cf import *; from eqs import residuals
DEP = [0, 1, 3, 4, 5]; FREE = [2, 6, 7, 8, 9, 10]
def complete(par, phi, e, z=None):
    x = np.zeros(11) if z is None else z.copy(); x[FREE] = phi
    if z is None: x[0], x[1] = 21 / 16, 15 / 16
    for it in range(30):
        r = np.array(residuals(par, x, e)[0]); J = np.zeros((5, 5))
        for k, i in enumerate(DEP): h = 1e-6; a = x.copy(); a[i] += h; b = x.copy(); b[i] -= h; J[:, k] = (np.array(residuals(par, a, e)[0]) - np.array(residuals(par, b, e)[0])) / (2 * h)
        d = np.linalg.solve(J, r); x[DEP] -= d
        if np.abs(d).max() < 1e-12: break
    return x
def FF(par, z, m, J=30):
    e = 1. / m; out = {}
    for side in ('I', 'II'):
        cs = case(par, side); c = centres(cs, e); t = np.empty(len(c), complex); t[:12], s1 = roots(cs, z, e, c[:12], t0=c[:12] + .05 + .15j); x = c[12:] + 0j
        for _ in range(5): x1 = c[12:] + 2 / np.pi * np.arctan(kappa(cs, z, x, e)); s2 = abs(x1 - x).max(); x = x1
        t[12:] = x; th = theta(t); out[side] = (t, th, max(s1, s2), bool((t.imag > 0).all() and (abs(t.real - c) < 1).all()))
    a, b = out['I'][1], out['II'][1]; return (2 * a[0] - a.sum()) / np.pi, b.sum() / np.pi - 1, (2 * a[0] - a[:J].sum()) / np.pi, b[:J].sum() / np.pi - 1, out['I'][3] and out['II'][3], max(out['I'][2], out['II'][2]), out
if __name__ == '__main__':
    import sys
    par, f, m = int(sys.argv[1]), sys.argv[2], int(sys.argv[3]); D = np.load(f); z, V = D['z'], D['V']; print('par', par, 'phi0', np.round(z[FREE], 4), 'phi1', np.round(V[0][FREE], 4), 'phi2', np.round(V[1][FREE], 4)); zz = complete(par, z[FREE], 1. / m); print(' m', m, 'shift', np.round((zz - z) * m, 2)[DEP], ' (times eps)')
    for a in (-1, 0, 1):
        for b in (-1, 0, 1): zz = complete(par, z[FREE] + a * V[0][FREE] + b * V[1][FREE], 1. / m); F = FF(par, zz, m); print('   p %2d %2d  F/pi %8.4f %8.4f   first J only %8.4f %8.4f  tails %.4f %.4f %s step %.0e' % (a, b, *F[:4], F[2] - F[0], F[1] - F[3], F[4], F[5]), flush=True)
