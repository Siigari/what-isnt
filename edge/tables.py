"""The last 18 sizes: H = h vectors in E x X, each on a rook set of cells of its own.  Own random search for the supports, exact weights in fractions, then blocks, cutting, checking.  Lucy, 12-31."""
import sys, random, itertools, numpy as np
from fractions import Fraction as F
from scipy.optimize import linprog
from cut import System, solve, check
from edge2 import rule, good
LIST = [(12,4,4),(12,4,5),(13,3,6),(13,4,4),(14,4,4),(14,4,5),(14,6,3),(15,3,6),(15,4,4),(16,4,5),(17,5,4),(18,8,3),(19,4,6),(19,6,4),(22,10,3),(23,7,4),(25,3,10),(25,5,6)]
def exact(sup, E, x, w0):                         # nearest exact solution: w = w0 + A^T y with A A^T y = r, in fractions
    cells = [(a, e, m) for a, s in enumerate(sup) for e, m in s]; h = len(sup); rows = [[F(int(c[0] == a)) for c in cells] for a in range(h)] + [[F(int(c[1] == e)) for c in cells] for e in range(E)] + [[F(int(c[2] == m)) for c in cells] for m in range(x)]; rhs = [F(1)]*h + [F(h, E)]*E + [F(h, x)]*x
    w = [F(round(v*5040), 5040) for v in w0]; piv = []; A = [r + [t] for r, t in zip(rows, rhs)]; r = 0          # row reduction: free variables keep w, the others are solved
    order = sorted(range(len(cells)), key=lambda i: -min(w[i], 1 - w[i]))
    for i in order:
        p = next((k for k in range(r, len(A)) if A[k][i] != 0), None)
        if p is None: continue
        A[r], A[p] = A[p], A[r]; v = A[r][i]; A[r] = [z/v for z in A[r]]
        for k in range(len(A)):
            if k != r and A[k][i] != 0: f = A[k][i]; A[k] = [z - f*y for z, y in zip(A[k], A[r])]
        piv.append(i); r += 1
    if any(row[-1] != 0 for row in A[r:]): return None
    free = [i for i in range(len(cells)) if i not in piv]
    for k, i in enumerate(piv): w[i] = A[k][-1] - sum(A[k][j]*w[j] for j in free)
    return w if all(0 < v < 1 for v in w) else None
def proper(sup, w, E, x):                         # the table is right, in fractions: disjoint rook sets, sum 1 on each, rows h/E, columns h/x
    cells = [q for s in sup for q in s]; h = len(sup); it = iter(w); W = [[next(it) for _ in s] for s in sup]
    return len(set(cells)) == len(cells) and all(len({e for e, _ in s}) == len(s) == len({m for _, m in s}) >= 2 for s in sup) and all(sum(v) == 1 for v in W) and all(sum(v for s, u in zip(sup, W) for (e, m), v in zip(s, u) if e == i) == F(h, E) for i in range(E)) and all(sum(v for s, u in zip(sup, W) for (e, m), v in zip(s, u) if m == i) == F(h, x) for i in range(x))
def system(b, E, x, sup):
    own = {q: a for a, s in enumerate(sup) for q in s}; blocks = [len(s) - 1 for s in sup]; single = [(e, m) for e in range(E) for m in range(x) if (e, m) not in own]; own.update({q: len(sup) + i for i, q in enumerate(single)}); blocks += [1]*len(single)
    cols = [sum(blocks[own[e, m]] for e in range(E)) - 1 for m in range(x)]; at = []
    for k in range(len(blocks)):
        row = []
        for e in range(E):
            m = [m for m in range(x) if own[e, m] == k]; assert len(m) <= 1
            if m: row.append(m[0])
            else: row.append(len(cols)); cols.append(blocks[k])
        at.append(row)
    return System(b, b*E - x, E, blocks, cols, at)
def find(b, E, x, rnd, tries=20000):
    h = x*E - b
    for _ in range(tries):
        free = {(e, m) for e in range(E) for m in range(x)}; sup = []
        nr = [0]*E; nc = [0]*x
        for a in range(h):
            n = rnd.choice([2, 2, 2, 3, 3, min(E, x)]); s = []
            for _ in range(n):
                q = [(e, m) for e, m in free if all(e != u and m != v for u, v in s)]
                if not q: break
                q = min(q, key=lambda q: nr[q[0]]*E + nc[q[1]]*x + 3*E*rnd.random()); s.append(q); free.discard(q); nr[q[0]] += 1; nc[q[1]] += 1
            if len(s) < 2: break
            sup.append(sorted(s))
        if len(sup) < h or min(nr) < h//E + 1 or min(nc) < h//x + 1: continue
        cells = [(a, e, m) for a, s in enumerate(sup) for e, m in s]; n = len(cells)
        A = [[float(c[0] == a) for c in cells] + [0] for a in range(h)] + [[float(c[1] == e) for c in cells] + [0] for e in range(E)] + [[float(c[2] == m) for c in cells] + [0] for m in range(x)]
        r = linprog([0]*n + [-1], A_eq=A, b_eq=[1]*h + [h/E]*E + [h/x]*x, A_ub=[[-float(i == j) for j in range(n)] + [1] for i in range(n)] + [[float(i == j) for j in range(n)] + [1] for i in range(n)], b_ub=[0]*n + [1]*n, bounds=[(0, 1)]*n + [(None, None)], method='highs')
        if r.status or r.x[-1] < 1e-6: continue
        w = exact(sup, E, x, r.x[:n])
        if not w or not proper(sup, w, E, x): continue
        S = system(b, E, x, sup); q = solve(S, rnd, tries=6)
        if q and check(S, *q): return sup, w, len(S.rows), q[0]
    return None
if __name__ == '__main__':
    T = [LIST[int(i)] for i in sys.argv[1:]] if len(sys.argv) > 1 else LIST
    for b, E, x in T:
        assert rule(b, E, x) and (b*(b*E - x) - E) % 2 == 0; r = find(b, E, x, random.Random(b*E*x))
        if not r: print((b, E, x), 'NOTHING FOUND', flush=True); continue
        sup, w, K, mu = r; g = [['  .  ']*x for _ in range(E)]; it = iter(w)
        for a, s in enumerate(sup):
            for e, m in s: g[e][m] = '%s%-4s' % (chr(97 + a), next(it))
        print((b, E, x), 'found, K = %d, merges %d:' % (K, mu), ' / '.join(' '.join(v.strip() or '.' for v in r) for r in g), flush=True)
