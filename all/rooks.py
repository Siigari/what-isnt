"""Small grids, close to the edge: E = bc - 2d. A random search for E rook sets with 4k + 1 cells and one empty cell in total each; the numbers are then solved again in fractions.
    python rooks.py b c E [seed]"""
import sys, numpy as np; from fractions import Fraction as Q; from scipy.optimize import linprog; from scipy.sparse import coo_matrix; from sliding import finish, build, miss
def exact(b, c, E, cells, x):                                            # the same solution in fractions: solve on the support
    I = [k for k in range(len(x)) if x[k] > 1e-9]; M = [[Q(0)] * (len(I) + 1) for _ in range(b + c + E)]
    for a, k in enumerate(I):
        r, s, i = cells[k]
        for u in (r, b + s, b + c + i): M[u][a] = Q(1)
    for u in range(b + c + E): M[u][-1] = Q(E, b) if u < b else Q(E, c) if u < b + c else Q(1)
    piv = []; h = 0
    for a in range(len(I)):
        p = next((u for u in range(h, len(M)) if M[u][a]), None)
        if p is None: continue
        M[h], M[p] = M[p], M[h]; q = M[h][a]; M[h] = [v / q for v in M[h]]
        for u in range(len(M)):
            if u != h and M[u][a]: q = M[u][a]; M[u] = [v - q * w for v, w in zip(M[u], M[h])]
        piv.append(a); h += 1
    assert all(not row[-1] for row in M[h:]); y = [Q(0)] * len(x)
    for u, a in enumerate(piv): y[I[a]] = M[u][-1]
    return y
def search(b, c, E, rng, tries=20000):
    n = 4 * ((b - 1) // 4) + 1
    for u in range(tries):
        a = [int(round(i * c / E + (rng.random() - .5) * (u % 5) * c / E / 4)) % c for i in range(E)]; j = rng.permutation(E); r0 = [int(round(x * b / E + (rng.random() - .5) * (u % 7 > 2))) % b for x in j]
        cells = [((r0[i] + k) % b, (a[i] + k) % c, i) for i in range(E) for k in range(n)]
        if len({x[:2] for x in cells}) < len(cells): continue
        m = len(cells); k = np.arange(m); C = np.array(cells); A = coo_matrix((np.ones(3 * m), (np.concatenate([C[:, 0], b + C[:, 1], b + c + C[:, 2]]), np.concatenate([k] * 3))), shape=(b + c + E, m)).tocsr()
        q = linprog(np.zeros(m), A_eq=A, b_eq=np.concatenate([np.full(b, E / b), np.full(c, E / c), np.ones(E)]), bounds=(0, 1), method='highs')
        if q.status == 0: return cells, exact(b, c, E, cells, q.x)
if __name__ == '__main__':
    b, c, E = map(int, sys.argv[1:4]); q = search(b, c, E, np.random.default_rng(int(sys.argv[4]) if len(sys.argv) > 4 else 5))
    if not q: sys.exit('nothing found')
    cells, x = q; d = (b * c - E) // 2; ok = all(0 <= v <= 1 for v in x) and all(sum(v for k, v in zip(cells, x) if k[0] == r) == Q(E, b) for r in range(b)) and all(sum(v for k, v in zip(cells, x) if k[1] == s) == Q(E, c) for s in range(c)) and all(sum(v for k, v in zip(cells, x) if k[2] == i) == 1 for i in range(E))
    parts = finish(b, c, d, [([k[:2] for k in cells if k[2] == i], [1 - v for k, v in zip(cells, x) if k[2] == i]) for i in range(E)]); print('2 x %d x %d x %d   empty %d of %d cells   fractions %s   AB, AC, AD off by %.0e' % (b, c, d, E, b * c, 'ok' if ok else 'BAD', miss(build(b, c, d, parts))))
