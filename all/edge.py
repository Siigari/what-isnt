"""The edge 2d = bc (found by the second Claude, redone here).  Cut the b x c rectangle into smaller rectangles x x y and give each its own block of D of size xy/2, weight xy/(bc).
Two different rectangles share B levels or C levels but not both, and no D level, so all cross terms vanish.  Tiles: 2 x y with y >= 4 (2 x 2 x y x y) for b >= 4; 3 x 4 (2346) and 3 x 6 (2369, proven below) for b = 3.
python edge.py          whole-number proof of 2 x 3 x 6 x 9, then the tilings and two built states"""
import sys, itertools, time, numpy as np; sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'knots'))
from lm import Knot; import exact_rest as R; from family import state as fam, off
def tiles(b, c):                                             # b <= c, bc even; list of (x0, y0, x, y)
    if b == 3: n6 = {0: 0, 2: 1}[c % 4]; w = [6] * n6 + [4] * ((c - 6 * n6) // 4); o = []; y = 0
    if b == 3:
        for t in w: o.append((0, y, 3, t)); y += t
        return o if y == c else None
    if b == 2: return [(0, 0, 2, c)]
    if b % 2 == 0: return [(i, 0, 2, c) for i in range(0, b, 2)]
    return [(0, j, b, 2) for j in range(0, c, 2)]
if __name__ == '__main__':
    t0 = time.time(); D = (2, 3, 6, 9); K = Knot(D); s = 0
    while True:
        rng = np.random.default_rng(s); z = rng.normal(size=D) + 1j * rng.normal(size=D); z /= np.linalg.norm(z); z, e = K.solve(z, tmax=60); print('start', s, 'miss %.1e' % e, '%.0f s' % (time.time() - t0), flush=True); s += 1
        if e < 1e-24: break
    np.save('seeds/z-2-3-6-9.npy', z); cols = [{t: 1} for t in itertools.product(*[range(k) for k in D])]; k, c = R.structured(D, [(1,), (2,)], cols); print('conditions', len(k), '%.0f s' % (time.time() - t0), flush=True)
    ok = R.prove('2369', k, c, np.concatenate([z.real.ravel(), z.imag.ravel()]), qx=32, qb=34, big=True); print('%.0f s' % (time.time() - t0), flush=True); assert ok
    bad = []
    for b in range(2, 61):
        for c in range(b, 121):
            if b * c % 2 or (b, c) in ((2, 2), (2, 3)): continue
            if b == 2 and c < 4: continue
            T = tiles(b, c); g = np.zeros((b, c), int)
            if T is None: bad.append((b, c)); continue
            for x0, y0, x, y in T: g[x0:x0 + x, y0:y0 + y] += 1; bad += [] if tuple(sorted((x, y))) in ((3, 4), (3, 6)) or (min(x, y) == 2 and max(x, y) >= 4) else [(b, c)]
            if (g != 1).any(): bad.append((b, c))
    print('tilings for b <= 60, c <= 120: bad ones', bad)
    def small(x, y):
        if (x, y) == (3, 4): w = np.load('../knots/z-2-3-4-6.npy'); return (w / np.linalg.norm(w)).reshape(2, 3, 4, 6)
        if (x, y) == (3, 6): return z
        return fam(x, y) if x == 2 else fam(y, x).transpose(0, 2, 1, 3)
    for b, c in ((3, 10), (5, 6), (4, 7), (6, 6)):
        Z = np.zeros((2, b, c, b * c // 2), complex); o = 0
        for x0, y0, x, y in tiles(b, c): m = x * y // 2; Z[:, x0:x0 + x, y0:y0 + y, o:o + m] = np.sqrt(x * y / (b * c)) * small(x, y); o += m
        print('2 x %d x %d x %d  off by %.0e' % (b, c, b * c // 2, off(Z)))
