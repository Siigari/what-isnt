"""How far does Lemma "diagonals" reach?  Every diagonal has the sum 4k, or a constant weight and the sum 4k+2 >= 6: a linear problem with some integers.   python diag_reach.py b c0 c1    prints one line for each c: x = weights exist, . = they do not, ? = time was up; the bar is at bc - 2d = c"""
import sys, numpy as np, time; from scipy.optimize import milp, LinearConstraint, Bounds; from scipy.sparse import lil_matrix
def feas(b, c, d, tl=8):
    H = list(range(6, b + 1, 4)); nh = len(H); n = b * c; N = n + c + c * nh; rows = b + c + c + n + (c if nh else 0); A = lil_matrix((rows, N)); lo = np.zeros(rows); hi = np.zeros(rows); k = 0
    Z = lambda j, h: n + c + j * nh + h
    for r in range(b):
        for j in range(c):
            A[k, j * b + r] = 1
            for h in range(nh): A[k, Z(j, h)] = H[h] / b
        lo[k] = hi[k] = 2 * d / b; k += 1
    for s in range(c):
        for r in range(b):
            j = (s - r) % c; A[k, j * b + r] = 1
            for h in range(nh): A[k, Z(j, h)] += H[h] / b
        lo[k] = hi[k] = 2 * d / c; k += 1
    for j in range(c): A[k, j * b:(j + 1) * b] = 1; A[k, n + j] = -4; k += 1
    for j in range(c):
        for r in range(b):
            A[k, j * b + r] = 1
            for h in range(nh): A[k, Z(j, h)] = 1
            lo[k] = -np.inf; hi[k] = 1; k += 1
    if nh:
        for j in range(c):
            for h in range(nh): A[k, Z(j, h)] = 1
            lo[k] = 0; hi[k] = 1; k += 1
    integ = np.concatenate([np.zeros(n), np.ones(c + c * nh)]); ub = np.concatenate([np.ones(n), np.full(c, b // 4), np.ones(c * nh)]); r = milp(np.zeros(N), constraints=LinearConstraint(A.tocsr(), lo, hi), integrality=integ, bounds=Bounds(np.zeros(N), ub), options=dict(time_limit=tl)); return {0: 1, 2: 0}.get(r.status, -1)
b, c0, c1 = map(int, sys.argv[1:4]); full = True
for c in range(c0, c1 + 1):
    line = ''.join({1: 'x', 0: '.', -1: '?'}[feas(b, c, d)] for d in range(c, b * c // 2 + 1)); k = (b * c - c) // 2 - c; print('b=%d c=%2d d=%2d..%2d  %s | %s   (| = bc-2d = c)' % (b, c, c, b * c // 2, line[:k + 1], line[k + 1:]), flush=True)
    full &= set(line[:k + 1]) <= {'x'}
print('all of bc - 2d >= c' if full else 'not all')
