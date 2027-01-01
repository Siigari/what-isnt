"""Second, independent certificate for single sizes 41 <= m <= 5001 (Lucy, 12-31).  Arb balls; the five sums are added up directly, the two sides use closed forms with the digamma function
(door4/sizes.py: double precision with error allowances, everything as direct sums over all poles).
python single.py threads first last [step]  |  python single.py one m
For the numbers z (from door4) and a radius r: Krawczyk's test for the seven equations in (a0, b0, d1, d-1, d3, d-3, d5) on the box |z - z0| <= r;  every root t_j enclosed for the whole box, one in each gap, Im > 0;  all y > 0."""
import sys, os, time, glob, json, numpy as np
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
from ball import *
ACT = [0, 1, 3, 4, 5, 6, 7]; PI = arb.pi(); H = PI / 2; O = acb(0)
def sources():          # numbers.npz: m, z (padded with zeros to 21 numbers), collected from door4
    D = np.load(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'numbers.npz')); return {int(m): [z[:11] if not z[11:].any() else z] for m, z in zip(D['m'], D['z'])}
def far(N, t, der=True):          # w(t) = sum_{s = N, N+2, ..} [1/(s-t) - 1/(s+t)] and w'
    a, b = (t + N) / 2, (N - t) / 2; w = (a.digamma() - b.digamma()) / 2; return (w, (acb(2).zeta(a) + acb(2).zeta(b)) / 4) if der else (w, None)
class Side:
    def __init__(s, m, side, loc):
        s.m, s.side = m, side; odd = m % 2; s.E = (side == 'I') == bool(odd); s.e = arb(1) / m; s.sg = 1 if odd else -1; s.M = m - 2 if s.E else m - 1; s.q = ((4, -4) if odd else (-3, 5)) if s.E else ((3, -5) if odd else (4, -4)); s.p = [(v if odd else 1 - v) if s.E else (v - 1 if odd else -v) for v in loc]; s.w = [1 - x * s.e for x in s.p]
        s.lq = [(1 - q * s.e) * (sum(arb(1) / (x - q) for x in range(-s.M, s.M + 1, 2))) for q in s.q]          # (1 - q eps) L(q), added up directly
        s.c = [float(v) for v in (range(2, s.M, 2) if side == 'I' else range(1, s.M, 2))]
    def basis(s, x, L, L1):          # Lambda_k(x) and d/dx for k = a0, b0, beta, d's:  Lambda = 1 + sum z_k Lambda_k
        e = s.e; e2 = e * e; x2 = x * x; v, d = [], []
        if s.E:
            g, g1 = 1 - x2 * e2, -2 * x * e2; k = (1 - 2 * e) / 3 - 1; v.append(g * L - x * e * (1 - e)); d.append(g1 * L + g * L1 - e * (1 - e)); h, h1 = -g * x2 * e2, -2 * x * e2 * (1 - 2 * x2 * e2); v.append(h * L + x * e * (1 - e) * (k + x2 * e2)); d.append(h1 * L + h * L1 + e * (1 - e) * (k + 3 * x2 * e2))
        else:
            g, g1 = 1 + e - e2 * x * (1 + x), -e2 * (1 + 2 * x); v.append(g * L - e * (1 + x)); d.append(g1 * L + g * L1 - e); a, b, c = e2 - 2 * (1 + e), 3 * e2 - 1 - e, (1 - e2) / 3
            h = e2 * (-(1 + e) + a * x + b * x2 + e2 * x2 * x * (3 + x)); h1 = e2 * (a + 2 * b * x + e2 * x2 * (9 + 4 * x)); v.append(h * L + e * (a + b * x + 3 * (x2 * e2 + c) + x * (x2 * e2 + c))); d.append(h1 * L + h * L1 + e * (b + 6 * x * e2 + 3 * x2 * e2 + c))
        t, t1 = O, O; f, f1 = (1 - x * e) * L, (1 - x * e) * L1 - e * L
        for q, l in zip(s.q, s.lq): i = 1 / (x - q); n = (f - l) * i; t += n; t1 += (f1 - n) * i
        v.append(t * s.sg / 2); d.append(t1 * s.sg / 2)
        for p, w in zip(s.p, s.w): i = 1 / (p - x); n = w * i; v.append(n); d.append(n * i)
        return v, d
    def both(s, t):
        L = (t * H).tan() * H if s.side == 'I' else -((t * H).cot() * H); w, w1 = far(s.M + 2, t); L1 = H * H + L * L - w1; L = L - w; v, d = s.basis(t, L, L1); a, b = s.basis(-t, -L, L1); return v, d, a, b
def start(m, side, z, loc):          # approximate roots (ordinary arithmetic)
    import cf; old = cf.LOC; cf.LOC = list(loc); cs = cf.case(m % 2, side); cf.LOC = old; e = 1. / m; c = cf.centres(cs, e); k = min(24, len(c)); a = c[:k] + .05 + .15j
    for tr in range(8):
        r, st = cf.roots(cs, z, e, c[:k], t0=a, its=80); bad = (r.imag <= 0) | (abs(r.real - c[:k]) >= 1) | ~np.isfinite(r) | (abs(np.prod(cf.Lam(cs, z, r, e), 0) - 1) > 1e-7)
        if not bad.any(): break
        a = np.where(bad, c[:k] + (.05, -.3, .3, -.6, .6, 0, -.8, .8)[tr] + (.3, .1, .1, .05, .05, .02, .3, .3)[tr] * 1j, r)
    x = c[k:] + 0j
    for _ in range(12): x = c[k:] + 2 / np.pi * np.arctan(cf.kappa(cs, z, x, e))
    return np.concatenate([r, x])
def certify(m, z, r):
    loc = [v for k in range(1, len(z) - 3, 2) for v in (k, -k)][:len(z) - 3]; odd = m % 2; sg = 1 if odd else -1; e = arb(1) / m; Z = [arb(float(v)) for v in z]; R = arb(r); one = arb(0, 1) * R; ZZ = [v + one if k in ACT else v for k, v in enumerate(Z)]; K = len(z)
    S = [[arb(0)] * K for _ in range(5)]; ymin = None
    for xi in range(m, -m, -2):
        nu = xi if odd else 1 - xi; b = 1 + xi * e; row = [b, -b * (xi * e) ** 2, arb(nu) / (nu * nu - 16)]; w = (arb(1), arb(xi), arb(1) / nu, arb(1) / (nu - 2), arb(nu * nu)); y = sum(p * q for p, q in zip(row, Z)); i = loc.index(nu) if abs(nu) <= loc[-2] else None
        if i is not None: y = y + Z[3 + i]
        low_ = (y - R * (abs(row[0]) + abs(row[1]) + 1)).lower()
        if not low_ > 0: return False, 'y'
        ymin = low_ if ymin is None or low_ < ymin else ymin
        for a, x in enumerate(w):
            for k in range(3): S[a][k] += x * row[k]
            if i is not None: S[a][3 + i] += x
        if nu == 1: M1 = row + [arb(int(k == i)) for k in range(K - 3)]
        if nu == -1: Mm = row + [arb(int(k == i)) for k in range(K - 3)]
    dot = lambda u, v: sum(a * b for a, b in zip(u, v)); q = arb(m * m - 1); k1 = arb(1) / 2 + arb(sg * m) / 4
    def lin(Y): lam = 4 * (m * m + k1 * k1 - 2 * dot(S[4], Y) / m) / q; return [dot(S[0], Y) / m - 1, dot(S[1], Y) / (m * m) - arb(m + 2) / (4 * m), dot(S[2], Y) + 1, dot(S[3], Y) + arb(m * m - 2 * sg * m) / q - lam, dot(Mm, Y) - lam * dot(M1, Y)], lam
    G, _ = lin(Z); _, lam = lin(ZZ); y1 = dot(M1, ZZ); dl = [-8 * v / m / q for v in S[4]]; J = [[S[0][k] / m for k in ACT], [S[1][k] / (m * m) for k in ACT], [S[2][k] for k in ACT], [S[3][k] - dl[k] for k in ACT], [Mm[k] - lam * M1[k] - dl[k] * y1 for k in ACT]]; imin = 9.; rad = 0.
    for side in ('I', 'II'):
        s = Side(m, side, loc); t0s = start(m, side, z, loc); F = -PI if side == 'II' else arb(0); row = [arb(0)] * 7
        if len(t0s) != len(s.c): return False, 'count'
        for j, (c, t) in enumerate(zip(s.c, t0s)):
            if not np.isfinite(t): return False, 'start %s %d' % (side, j + 1)
            t0 = acb(float(t.real), float(t.imag)); v, d, a, b = s.both(t0); P, Q = 1 + dot(v, Z), 1 + dot(a, Z); f0 = 1 - P * Q; ft = -(dot(d, Z) * Q - P * dot(b, Z)); fk = [-(v[k] * Q + P * a[k]) for k in ACT]; n0 = mag(f0) / low(ft); mv = sum(mag(x) for x in fk) / low(ft) * R; rho = ((n0 + mv) * arb(1.3) + arb(1e-15)).upper(); ok = False
            for tr in range(5):
                I = arb(0, 1) * rho; T = t0 + acb(I, I); v, d, a, b = s.both(T); P, Q = 1 + dot(v, ZZ), 1 + dot(a, ZZ); fT = -(dot(d, ZZ) * Q - P * dot(b, ZZ)); fk = [-(v[k] * Q + P * a[k]) for k in ACT]
                if fT.contains(O): return False, 'slope %s %d' % (side, j + 1)
                N = t0 - (f0 + sum(fk) * one * acb(1) if False else f0 + sum(x * one for x in fk)) / fT
                if T.real.contains_interior(N.real) and T.imag.contains_interior(N.imag): ok = True; break
                rho = (rho * 2).upper()
            if not ok or not (N.imag > 0 and N.real > c - 1 and N.real < c + 1): return False, 'root %s %d' % (side, j + 1)
            N0 = t0 - f0 / fT; sn = -1 if side == 'I' and j else 1; F = F + sn * (N0 * N0 - 1).arg(); u = 2 * N / ((N * N - 1) * fT); row = [x - sn * (u * y).imag for x, y in zip(row, fk)]; imin = min(imin, float(N.imag.lower()) * c); rad = max(rad, float(rho))
        G.append(F); J.append(row)
    C = np.linalg.inv(np.array([[float(v.mid()) for v in w] for w in J])); C = [[arb(float(v)) for v in w] for w in C]; res = [mag(sum(C[i][k] * G[k] for k in range(7))) for i in range(7)]; con = [sum(mag(arb(int(i == k)) - sum(C[i][l] * J[l][k] for l in range(7))) for k in range(7)) for i in range(7)]; good = all(a + b * R < R for a, b in zip(res, con)); return good, dict(residual=max(float(v) for v in res), contraction=max(float(v) for v in con), r=r, ymin=float(ymin), im=imin, disc=rad)
SRC = None
def work(m):
    global SRC
    SRC = SRC or sources(); t = time.time(); why = 'no numbers'
    for z in SRC.get(m, []):
        for r in (1e-8, 1e-9, 1e-10):
            ok, i = certify(m, z, r)
            if ok: return m, True, i, time.time() - t
            why = i
    return m, False, why, time.time() - t
def idle():
    if os.name != 'nt': return
    import ctypes; k = ctypes.WinDLL('kernel32'); k.GetCurrentProcess.restype = ctypes.c_void_p; k.SetPriorityClass.argtypes = [ctypes.c_void_p, ctypes.c_uint32]; k.SetPriorityClass(k.GetCurrentProcess(), 0x40)
if __name__ == '__main__':
    if sys.argv[1] == 'one':
        for m in map(int, sys.argv[2:]): print(work(m), flush=True)
    else:
        from multiprocessing import Pool
        n, a, b = map(int, sys.argv[1:4]); step = int(sys.argv[4]) if len(sys.argv) > 4 else 1; t0 = time.time(); out = []; bad = []; cpu = 0
        with Pool(n, initializer=idle) as P:
            for m, ok, i, t in P.imap_unordered(work, range(b, a - 1, -step), chunksize=1):
                cpu += t; (out.append((m, i['r'], i['residual'], i['contraction'], i['ymin'], i['im'])) if ok else (bad.append(m), print('NOT PROVEN', m, i, flush=True)))
                if (len(out) + len(bad)) % 250 == 0: print('%d done, last m %d, %.0f s' % (len(out) + len(bad), m, time.time() - t0), flush=True)
        A = np.array(sorted(out)); step == 1 and np.savetxt('single-%d-%d.csv' % (a, b), A, fmt=['%d'] + ['%.3g'] * 5, delimiter=',', header='m,r,residual,contraction,ymin,min(Im t * c)'); print('%d..%d: %d sizes, %d proven, not proven %s; worst contraction %.1e, worst residual/r %.1e, %.0f s, cpu %.0f s' % (a, b, len(out) + len(bad), len(out), sorted(bad), A[:, 3].max(), (A[:, 2] / A[:, 1]).max(), time.time() - t0, cpu))
