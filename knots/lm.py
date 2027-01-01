# fast hunt for perfect knots: damped Gauss-Newton without ever writing the big matrix down
import sys, time, itertools, numpy as np
from math import prod
from knots import splits, shadow
class Knot:
    def __init__(s, D):
        s.D = tuple(D); sp = splits(D); s.E = []
        for S, R, a, b in sp:
            if any(set(S) < set(T) for T, _, _, _ in sp): continue      # follows from a larger one
            s.E.append((S + R, tuple(np.argsort(S + R)), a, b, [D[i] for i in S + R]))
        s.eye = [np.eye(a) / a for _, _, a, _, _ in s.E]
    def mats(s, z): return [np.transpose(z, p).reshape(a, b) for p, _, a, b, _ in s.E]
    def res(s, M): return [m @ m.conj().T - e for m, e in zip(M, s.eye)]
    def back(s, Y, M):
        g = 0
        for (p, q, a, b, d), y, m in zip(s.E, Y, M): g = g + np.transpose((y @ m).reshape(d), q)
        return 2 * g
    def fwd(s, dz, M):
        o = []
        for (p, q, a, b, d), m in zip(s.E, M): t = np.transpose(dz, p).reshape(a, b) @ m.conj().T; o.append(t + t.conj().T)
        return o
    def solve(s, z, steps=400, tol=1e-28, tmax=1e9):
        t0 = time.time(); lam = 1e-2; M = s.mats(z); r = s.res(M); f = sum(float((np.abs(x) ** 2).sum()) for x in r); hist = [f]
        for k in range(steps):
            g = -s.back(r, M); x = np.zeros_like(z); rr = g.copy(); p = rr.copy(); rs = float((np.abs(rr) ** 2).sum()); r0 = rs; it = int(min(40 + 4 * k, 400))
            for _ in range(it):                                         # conjugate gradients on (J'J + lam) x = g
                Ap = s.back(s.fwd(p, M), M) + lam * p; al = rs / float((p.conj() * Ap).real.sum()); x += al * p; rr -= al * Ap; rn = float((np.abs(rr) ** 2).sum())
                if rn < 1e-6 * r0 * min(1, f * 1e3 + 1e-8): break
                p = rr + rn / rs * p; rs = rn
            zn = z + x; Mn = s.mats(zn); rnw = s.res(Mn); fn = sum(float((np.abs(y) ** 2).sum()) for y in rnw)
            if fn < f: z, M, r, lam = zn, Mn, rnw, max(lam * 0.2, 1e-14); hist.append(fn); f = fn
            else: lam *= 6
            if f < tol or lam > 1e4 or time.time() - t0 > tmax: break
            if len(hist) > 40 and hist[-1] > 0.97 * hist[-30]: break
        return z, f
def hunt(D, secs, seed=0, want=2, sym=None):
    K = Knot(D); rng = np.random.default_rng(seed); t0 = time.time(); best = 9; hit = n = 0; keep = None
    while time.time() - t0 < secs and hit < want:
        z = rng.normal(size=D) + 1j * rng.normal(size=D); z /= np.linalg.norm(z); z, f = K.solve(z, tmax=secs - (time.time() - t0) + .5); n += 1
        if f < best: best, keep = f, z
        if f < 1e-22: hit += 1
    return best, hit, n, keep, time.time() - t0
if __name__ == '__main__':
    secs = float(sys.argv[1]); 
    for a in sys.argv[2:]:
        D = tuple(map(int, a.split(','))); s = shadow(D)
        if s < -1e-9: print(*D, 'IMPOSSIBLE (shadow %.3f)' % s, flush=True); continue
        b, h, n, z, t = hunt(D, secs)
        if h: np.save('z-%s.npy' % '-'.join(map(str, D)), z)
        print(*D, 'FOUND' if h else 'none', 'miss %.1e' % b, 'hits %d of %d' % (h, n), '%.0fs' % t, flush=True)
