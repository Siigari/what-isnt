"""Section 4, "Where it came from": Mara's state for 2 x 3 x 4 x 4 with 16 nonzero entries, and the formula in one line. Both are AME, and a change of basis in each of the four parts turns one into the other.
The first part is exact, the second is measured: it climbs |<a| U_A x U_B x U_C x U_D |b>| from random starts, and 1 means the same state. A third state for the same sizes, z-2-3-4-4.npy, shows that not all of them are the same."""
import numpy as np, sympy as sp, os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
T = {'0000': 1, '0022': 1, '0111': 1, '0133': 1, '1100': 1, '1122': -1, '1211': 1, '1233': -1}                      # these times 1/sqrt(12)
t = {'0201': 1, '0210': 1, '0223': 1, '0232': 1, '1001': -1, '1010': -1, '1023': 1, '1032': 1}                      # these times 1/sqrt(24)
E = {tuple(map(int, k)): v / sp.sqrt(n) for d, n in ((T, 12), (t, 24)) for k, v in d.items()}
def even(E, keep, dim):                       # is the part `keep` exactly maximally mixed?
    M = {}
    for x, u in E.items():
        for y, v in E.items():
            if all(x[i] == y[i] for i in range(4) if i not in keep): k = tuple(x[i] for i in keep), tuple(y[i] for i in keep); M[k] = M.get(k, 0) + u * sp.conjugate(v)
    return all(sp.nsimplify(sp.simplify(v - (sp.Rational(1, dim) if a == b else 0))) == 0 for (a, b), v in M.items()) and sum(a == b for a, b in M) == dim
print(len(E), 'nonzero entries; AB, AC, AD, B, C, D exactly even:', all(even(E, *q) for q in (((0, 1), 6), ((0, 2), 8), ((0, 3), 8), ((1,), 3), ((2,), 4), ((3,), 4))))
a = np.zeros((2, 3, 4, 4), complex)
for k, v in E.items(): a[k] = float(v)
s = 2 ** -.5; bell = [np.array(m) * s for m in ([[1, 0], [0, 1]], [[1, 0], [0, -1]], [[0, 1], [1, 0]], [[0, 1], [-1, 0]])]; b = np.zeros_like(a)
for i in range(2):
    for k in range(3):
        for p in range(2):
            for c in range(2):
                for d in range(2): b[i, k, 2 * c + p, 2 * d + p] += (-1) ** (i * p) * np.exp(2j * np.pi * i * k / 3) * bell[k][c, d] / 12 ** .5
def climb(a, b, starts, rng=np.random.default_rng(1)):
    best = 0
    for _ in range(starts):
        U = [np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0] for n in a.shape]; old = 0
        for _ in range(600):
            for x in range(4):
                q = b
                for y in range(4):
                    if y != x: q = np.moveaxis(np.tensordot(U[y], q, (1, y)), 0, y)
                o = [i for i in range(4) if i != x]; u, w, v = np.linalg.svd(np.tensordot(a, q.conj(), (o, o))); U[x] = u @ v
            if w.sum() - old < 1e-13: break
            old = w.sum()
        best = max(best, w.sum())
        if best > 1 - 1e-10: break
    return best
one, other = climb(a, b, 60), climb(b, np.load('z-2-3-4-4.npy'), 40)
print('the formula in one line has %d nonzero entries, overlap after the best change of basis: %.12f' % ((abs(b) > 1e-12).sum(), one)); print('a third state: %.3f' % other); print('all ok' if one > 1 - 1e-9 and other < .99 else 'FAIL')
