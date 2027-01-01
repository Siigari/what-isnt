"""2 x 4 x 5 x 9. The two sizes 4 x 5 = 20 have 18 = 2 x 9 places filled, the empty plane is spin 1/2 inside spin 3/2 x spin 2 (the only even one, up to turning the parts). With that built in, AD even makes BC the
even projector onto the rest, so B and C are even by themselves and their equations are left out. What remains is regular: exact_rest.py's argument in whole numbers.
Levels are scaled by sqrt w: B (1,3,3,1), C (12,3,2,3,12). Taken out: 1,-2,3,-4 on the places with m = 1/2 and 4,-3,2,-1 on those with m = -1/2."""
import sys, os; sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'knots')); import numpy as np
import exact_rest as R
D = (2, 4, 5, 9); w = (None, (1, 3, 3, 1), (12, 3, 2, 3, 12), None); up = [(0, 3), (1, 2), (2, 1), (3, 0)]; dn = [(0, 4), (1, 3), (2, 2), (3, 1)]
bc = [{(i, j): 1} for i in range(4) for j in range(5) if (i, j) not in up + dn] + [{up[0]: 2, up[1]: 1}, {up[0]: -3, up[2]: 1}, {up[0]: 4, up[3]: 1}, {dn[0]: 1, dn[3]: 4}, {dn[1]: 1, dn[3]: -3}, {dn[2]: 1, dn[3]: 2}]
for e, v in ((up, (1, -2, 3, -4)), (dn, (4, -3, 2, -1))): assert all(sum(v[e.index(t)] * c for t, c in C.items()) == 0 for C in bc if set(C) <= set(e))
cols = [{(x, i, j, y): v for (i, j), v in C.items()} for x in range(2) for y in range(9) for C in bc]; print('places', len(bc), 'free numbers', len(cols)); K, c = R.structured(D, [(1,), (2,)], cols, w); n = 2 * len(cols)
idx = [(np.array([i for (i, j) in q]), np.array([j for (i, j) in q]), np.array(list(q.values()), float)) for q in K]; cf = np.array([float(t) for t in c])
def FJ(y):
    J = np.zeros((len(K), n)); [np.add.at(J[k], i, 2 * v * y[j]) for k, (i, j, v) in enumerate(idx)]; return J @ y / 2 - cf, J
best = None
for seed in range(40):
    y = np.random.default_rng(seed).normal(size=n); F, J = FJ(y); y /= np.sqrt((F[-1] + 1)); lam = 1e-2; F, J = FJ(y); f = F @ F
    for _ in range(80):
        st = J.T @ np.linalg.solve(J @ J.T + lam * np.eye(len(K)), F); F2, J2 = FJ(y - st); f2 = F2 @ F2
        if f2 < f: y, F, J, f, lam = y - st, F2, J2, f2, max(lam * .2, 1e-15)
        else: lam *= 5
        if f < 1e-28 or lam > 1e5: break
    if f < 1e-26: s = np.linalg.svd(J, compute_uv=False); print('found with seed', seed, 'miss %.0e' % f ** .5, 'conditions', len(K), 'unknowns', n, 'smallest singular value %.1e' % s[-1]); best = y; break
if best is not None:
    ok = R.prove('2459', K, c, best, qx=30, qb=32, big=True); np.save('seeds/y-459.npy', best)
    M = np.zeros((2 * 4 * 5 * 9,), complex); z = np.zeros(D, complex)
    for k, C in enumerate(cols):
        for t, v in C.items(): z[t] += v * np.sqrt(w[1][t[1]] * w[2][t[2]]) * (best[k] + 1j * best[k + len(cols)])
    from family import off; print('as a state: norm %.12f, off by %.0e' % (np.linalg.norm(z), off(z))); np.save('seeds/z-2-4-5-9.npy', z)
