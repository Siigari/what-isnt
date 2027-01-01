"""Builds a knot 2 x b x c x d by gluing, all the way down to pieces that are known, and tests it. No fitting, no solver: only the gluing rule."""
import sys, numpy as np; sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'knots'))
from functools import lru_cache; from family import state as fam, off; from glue import base
S = np.load('S64.npy') if __import__('os').path.exists('S64.npy') else None; Z = '../knots/z-%s.npy'; used = {}
def known(t):                                  # state with parts in sorted order
    b, c, d = t; z = None
    for x, y, ax in ((b, c, 2), (d, b, 0), (c, b, 1)):          # two equal ones: put the third first
        pass
    if c == d: z = fam(b, c); z = z if z is None else z
    if z is None and b == c: w = fam(d, b); z = None if w is None else w.transpose(0, 2, 3, 1)
    if z is None: z = np.load(Z % '-'.join(map(str, (2,) + t))); z = z / np.linalg.norm(z); z = z.reshape((2,) + t)
    used[t] = used.get(t, 0) + 1; return z
@lru_cache(None)
def make(b, c, d):                             # parts in the order asked for
    o = sorted(range(3), key=lambda i: (b, c, d)[i]); t = tuple((b, c, d)[i] for i in o); inv = [0, 0, 0]
    for k, i in enumerate(o): inv[i] = k
    z = known(t) if base(*t) else glued(*t); return z.transpose(0, *(1 + inv[i] for i in range(3)))
def glued(b, c, d):
    N = b * c * d
    for b1 in sorted(range(1, b + 1), key=lambda v: abs(2 * v - b)):
        for c1 in sorted(range(1, c + 1), key=lambda v: abs(2 * v - c)):
            for d1 in sorted(range(1, d), key=lambda v: abs(2 * v - d)):
                b2, c2, d2 = b - b1, c - c1, d - d1; x, y, w = b1 * c * d, c1 * b * d, d1 * b * c; P = (x + y + w - N, N + x - y - w, N + y - x - w, N + w - x - y); T = ((b1, c1, d1), (b1, c2, d2), (b2, c1, d2), (b2, c2, d1))
                if min(P) < 0 or not all(p == 0 or (min(t) > 1 and S[t]) for p, t in zip(P, T)): continue
                z = np.zeros((2, b, c, d), complex); at = ((0, 0, 0), (0, c1, d1), (b1, 0, d1), (b1, c1, 0))
                for p, t, (i, j, k) in zip(P, T, at):
                    if p: z[:, i:i + t[0], j:j + t[1], k:k + t[2]] = np.sqrt(p / (2 * N)) * make(*t)
                return z
    raise ValueError((b, c, d))
if __name__ == '__main__':
    rng = np.random.default_rng(int(sys.argv[1])); n = int(sys.argv[2]); worst = 0; done = []
    while len(done) < n:
        b = int(rng.integers(11, 20)); d = int(rng.integers(b, 2 * b + 3)); c = int(rng.integers(b, d + 1))
        if 2 * b * c * d > 26000 or (b, c, d) in done: continue
        try: z = make(b, c, d)
        except ValueError: continue            # needs one of the other two gluing patterns
        e = off(z); worst = max(worst, e); done.append((b, c, d))
    print(len(done), 'big knots built by gluing alone, biggest miss %.0e' % worst, '| norm of the last %.12f' % np.linalg.norm(z), '| e.g.', done[:6], '| small pieces used:', sorted(used))
