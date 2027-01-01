"""Look for what does NOT exist. Every size with smallest >= 3 that passes the known test for all ways to make three groups, small enough to try, and not settled yet. Many random starts for the stubborn ones."""
import sys, os, time, itertools, numpy as np; sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'knots'))
def lme(a, b, c):
    while True:
        a, b, c = sorted((a, b, c))
        if c > a * b: return False
        if c == a * b or a == 0: return True
        if a == 1: return b == c
        if 2 * c <= a * b: return a >= 3 or b == c
        c = a * b - c
def group(x, y, z): x, y, z = sorted((x, y, z)); return z > x * y or lme(x, y, z)          # bigger than the other two together: no condition
def allowed(b, c, d): return all(group(*g) for g in ((2 * b, c, d), (2 * c, b, d), (2 * d, b, c), (b * c, 2, d), (b * d, 2, c), (c * d, 2, b), ))
def cands(top):
    I, II = [], []
    for b in range(3, 40):
        for c in range(b, 60):
            for d in range(c, b * c + 1):
                if 2 * b * c * d > top or not allowed(b, c, d): continue
                (I if 2 * d <= b * c else II).append((b, c, d))
    return I, II
if __name__ == '__main__':
    from lm import Knot; k, n, top, secs = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); I, II = cands(top); L = sorted(I + II, key=lambda t: t[0] * t[1] * t[2])[k::n]
    for t in L:
        f = 'holes/%d-%d-%d.txt' % t
        if os.path.exists(f): continue
        K = Knot((2,) + t); rng = np.random.default_rng(hash(t) % 2 ** 31); t0 = time.time(); tries = 0; best = 9; hit = False
        while time.time() - t0 < secs and not hit:
            z = rng.normal(size=(2,) + t) + 1j * rng.normal(size=(2,) + t); z /= np.linalg.norm(z); z, e = K.solve(z, tmax=secs); tries += 1; best = min(best, e); hit = e < 1e-22
        open(f, 'w').write('%s %s tries %d best %.1e %.0fs region %s\n' % (t, 'EXISTS' if hit else 'refuses', tries, best, time.time() - t0, 'I' if 2 * t[2] <= t[0] * t[1] else 'II'))
