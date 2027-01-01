"""Try to break rig.py: random cells, random sizes, true values by ordinary arithmetic against every guaranteed bound.   python sample.py par seed count"""
import sys, numpy as np, rig, cf, fam, eqs
from ball import *; from family import FAMILY
par, seed, count = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = np.random.default_rng(seed); phi = np.array(FAMILY[par]) / 1000.; PI = np.pi; bad = 0; worst = dict(q=0, rho=0, S=0, Fpos=0, y=9); checks = 0
def inside(b, x): return float(b.lower()) - 1e-9 <= x <= float(b.upper()) + 1e-9
for n in range(count):
    d = 14; i, j = rng.integers(-d, d, 2); P1, P2 = hull(arb(int(i)) / d, arb(int(i) + 1) / d), hull(arb(int(j)) / d, arb(int(j) + 1) / d); o = rig.cell(par, P1, P2)
    if isinstance(o, str): print('cell fails', i, j, o); bad += 1; continue
    C = {s: rig.far(par, s, o['box']) for s in ('I', 'II')}
    for m in (int(rng.integers(2500, 2600)) * 2 + par, int(10 ** rng.uniform(3.7, 4.5)) * 2 + par, int(10 ** rng.uniform(4.5, 5.5)) * 2 + par):
        e = 1. / m; p1, p2 = (i + rng.uniform()) / d, (j + rng.uniform()) / d; z = fam.complete(par, phi[0] + p1 * phi[1] + p2 * phi[2], e); r, lam = eqs.residuals(par, z, e); checks += 11
        if max(abs(np.array(r))) > 1e-9 or not all(inside(b, x) for b, x in zip(o['box'], z)): bad += 1; print('BOX', i, j, m)
        nu = np.array(cf.LOC, float); xi = nu if par else 1 - nu; y = (1 + xi * e) * (z[0] - z[1] * xi ** 2 * e * e) + z[2] * nu / (nu * nu - 16) + z[3:]; worst['y'] = min(worst['y'], y.min())
        for side in ('I', 'II'):
            cs = cf.case(par, side); c = cf.centres(cs, e); t1, st = cf.roots(cs, z, e, c[:rig.J], t0=c[:rig.J] + .05 + .15j); th1 = cf.theta(t1); sg = np.ones(rig.J)
            if side == 'I': sg[1:] = -1
            F = (sg * th1).sum() - (PI if side == 'II' else 0); k = min(3, int(e / 2e-4 * 4)); checks += 1
            if st > 1e-9 or (t1.imag <= 0).any() or not inside(o['F' + side][k], F): bad += 1; print('F', side, i, j, m, F, o['F' + side][k], st)
            b = o['F' + side][k]; worst['Fpos'] = max(worst['Fpos'], abs(F - float(b.mid())) / float(b.rad()))
            cc = c[rig.J:]; x = cc + 0j
            for _ in range(6): x = cc + 2 / PI * np.arctan(cf.kappa(cs, z, x, e))
            La, Lb = cf.Lam(cs, z, x[:2000], e); res = abs(La * Lb - 1).max(); q = x.imag; th = cf.theta(x).sum(); S = float(o['S' + side][0]); checks += len(cc)
            if res > 1e-6 or (q <= 0).any() or th > S: bad += 1; print('TAIL', side, i, j, m, th, S, res, q.min())
            worst['S'] = max(worst['S'], th / S) if m < 5300 else worst['S']; yy = cc * e; D = C[side]; bd = np.full(len(cc), np.nan); rho = np.full(len(cc), np.nan)
            for A in D['A1']:
                w = (yy >= A['y'][0] - e) & (yy <= A['y'][1] + e); Q = np.sqrt(e * float(A['e1']) + float(A['e2']) / cc[w] ** 2); R = float(A['R1']) * e + float(A['R2']) / cc[w] ** 2 + float(A['R3']) * Q / cc[w]; v = (2 / PI) ** 2 * Q / (float(A['bb']) * (1 - float(A['Y']) ** 2)) + float(A['tau']) * R; bd[w] = np.fmin(bd[w], v); rho[w] = np.fmin(rho[w], R)
            for dy, y1, a, R in D['A2'] + D['B']: w = (yy >= float(y1) - e) & (yy <= float(y1) + float(dy) + e); bd[w] = np.fmin(bd[w], np.sqrt(e) * float(a) + e * float(R)); rho[w] = np.fmin(rho[w], e * float(R))
            if np.isnan(bd).any() or (q > bd).any() or (x.real < cc - .1).any() or (x.real > cc + 1).any(): bad += 1; print('Q', side, i, j, m, np.nanmax(q / bd), np.isnan(bd).sum())
            worst['q'] = max(worst['q'], np.max(q / bd)); pick = rng.integers(0, len(cc), 400); pick[-3:] = [-1, -2, -3]; cp = cc[pick]; hb = np.minimum(.2, 8 * bd[pick]); tt = cp + rng.uniform(-1, 1, 400) * .999 + 1j * rng.uniform(-1, 1, 400) * hb; h = 1e-4; g = lambda t: 2 / PI * np.arctan(cf.kappa(cs, z, t, e)); gp = abs(g(tt + h) - g(tt - h)) / (2 * h); checks += 400
            if (gp > rho[pick] * 1.0001).any(): w = np.argmax(gp / rho[pick]); bad += 1; print('RHO', side, i, j, m, gp[w], rho[pick][w], tt[w])
            worst['rho'] = max(worst['rho'], np.max(gp / rho[pick]))
print('par %d seed %d: %d checks, broken bounds: %d;  closest: height %.3f of its bound, slope %.3f, far sum %.3f, first sum %.3f of its room, smallest y %.3f' % (par, seed, checks, bad, worst['q'], worst['rho'], worst['S'], worst['Fpos'], worst['y']), flush=True)
