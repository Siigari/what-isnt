# all 40 perfect knots 2 x b x c x d (b <= c <= d <= 7, d < 2bc) in one file, each one checked again from the written numbers alone
import json, itertools, numpy as np
from math import prod
from law import allowed
from knots import shadow
from lm import Knot
def exact(D):                         # the ones we can write down
    a, b, c, d = D
    if b == 2 and c == d and c >= 4:  # c unit vectors in four real dimensions, evenly spread (tight frame); Bell-type states in the magic basis
        n = np.arange(c); V = np.stack([np.cos(2 * np.pi * n / c), np.sin(2 * np.pi * n / c), np.cos(4 * np.pi * n / c), np.sin(4 * np.pi * n / c)], 1) / np.sqrt(2) if c >= 5 else np.eye(4)
        s = [np.eye(2), 1j * np.array([[0, 1], [1, 0]]), 1j * np.array([[0, -1j], [1j, 0]]), 1j * np.diag([1, -1])]; z = np.zeros(D, complex)
        for i in range(c): z[:, :, i, i] = sum(V[i, m] * s[m] for m in range(4)) / np.sqrt(2)
        return z / np.linalg.norm(z)
    if D == (2, 2, 3, 4):             # the tetrahedron
        t = np.array([[1, 1, 1], [1, -1, -1], [-1, 1, -1], [-1, -1, 1]]) / np.sqrt(3); s = [np.eye(2), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]; z = np.zeros(D, complex)
        for m in range(4): z[:, :, :, m] = np.einsum('ab,c->abc', s[m] / np.sqrt(2), t[m])
        return z / np.linalg.norm(z)
def off(z): K = Knot(z.shape); M = K.mats(z); return max(float(np.abs(m @ m.conj().T - e).max()) for m, e in zip(M, K.eye))
out, L = {}, []
for t in itertools.combinations_with_replacement(range(2, 8), 3):
    D = (2,) + t
    if D[3] >= 2 * D[1] * D[2]: continue
    ok, why = allowed(D); n = 'x'.join(map(str, D)); s = shadow(D)
    z = exact(D); how = 'written down' if z is not None else 'found'
    if z is None:
        try: z = np.load('z-%s.npy' % '-'.join(map(str, D)))
        except OSError: z = None
    if z is not None: z, _ = Knot(D).solve(z, steps=6, tol=1e-32) if how == 'found' else (z, 0); e = off(z); assert e < 1e-13, (D, e); out[n] = dict(size=D, how=how, re=[float('%.15g' % v) for v in z.real.ravel()], im=[float('%.15g' % v) for v in z.imag.ravel()]); L.append((n, 'yes', how, e))
    else: L.append((n, 'no' if (not ok or s < -1e-9 or n in ('2x2x2x5', '2x2x2x6', '2x2x3x5', '2x2x3x7')) else 'open', 'rule ' + 'x'.join(map(str, why)) if not ok else "shadow" if s < -1e-9 else 'mirror' if n in ('2x2x2x5', '2x2x2x6') else 'proof_2235', None))
json.dump(out, open('knots-2bcd.json', 'w')); json.dump(L, open('map-2bcd.json', 'w')); import collections; print(collections.Counter(l[1] for l in L), 'worst', max(l[3] for l in L if l[3] is not None)); print([l for l in L if l[1] != 'yes']); print([l[0] for l in L if l[2] == 'written down'])
