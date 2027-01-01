"""Three sides share the damage: 3L x 5L x (15L^2 - 2).   My own derivation, made before I saw Mara's proof.
The support of rho_AB misses a 2-dimensional space K. As a 2 x 3L x 5L tensor K has a subspace V of A (2L) and W of B (3L) with nothing of K in V x (rest of B). K takes k1, k2, k3 dimensions out of the blocks V x W, rest x W, rest x rest; k1 + k2 + k3 = 2.
For a given largest ratio t of eigenvalues (in A, B and C) the masses of the four blocks and k1, k2, k3 are a linear problem. Bisection for the smallest t.      python three_sides.py"""
import numpy as np; from scipy.optimize import linprog
def possible(L, t, flat=None):                                            # variables: m11, m12, m21, m22, k1, k2, k3; smallest eigenvalue of C = 1
    tA, tB, tC = [1. if flat == x else t for x in 'ABC']; G, h = [], []; dims = (6 * L * L, 4 * L * L, 3 * L * L, 2 * L * L); K = {0: 4, 2: 5, 3: 6}
    for i, d in enumerate(dims):                                          # d - k <= m <= tC (d - k)
        lo, hi = np.zeros(7), np.zeros(7); lo[i] = -1; hi[i] = 1
        if i in K: lo[K[i]] = -1; hi[K[i]] = tC
        G += [lo, hi]; h += [-d, tC * d]
    V, V_, W, W_ = np.array([1, 1, 0, 0, 0, 0, 0.]) / (2 * L), np.array([0, 0, 1, 1, 0, 0, 0.]) / L, np.array([1, 0, 1, 0, 0, 0, 0.]) / (3 * L), np.array([0, 1, 0, 1, 0, 0, 0.]) / (2 * L)
    for x, y, r in ((V, V_, tA), (W, W_, tB)): G += [x - r * y, y - r * x]; h += [0, 0]
    r = linprog(np.zeros(7), A_ub=np.array(G), b_ub=np.array(h), A_eq=[[0, 0, 0, 0, 1, 1, 1]], b_eq=[2], bounds=[(0, None)] * 7, method='highs'); return r.status == 0
def best(L, flat=None):
    lo, hi = 1., 2.
    for _ in range(46): m = (lo + hi) / 2; lo, hi = (lo, m) if possible(L, m, flat) else (m, hi)
    return hi
if __name__ == '__main__':
    r = max(np.roots([24, 12, -25, -12]).real); b = best(1); mara = dict(A=1.019789, B=1.020543, C=1.022452); ok = abs(b - r) < 1e-9; print('3 x 5 x 13, all three may give: %.9f   root of 24t^3 + 12t^2 - 25t - 12: %.9f' % (b, r))
    for f in 'ABC': x = best(1, f); ok &= abs(x - mara[f]) < 6e-7; print('   %s perfect: %.6f   Mara: %.6f' % (f, x, mara[f]))
    for L in (1, 2, 3, 5, 10, 30, 100): print('L = %3d   L^2 ln t = %.8f' % (L, L * L * np.log(best(L))))
    print('1/80 = %.8f' % (1 / 80), '| all ok' if ok else '| CHECK')
