"""Theorem 3 (b) for b = 10 ... 14: every piece of the chain is a code in the table (h) (box12.txt, written by box12.py).
Chain with n blocks, c/6 <= n <= c/4:  c_i = floor(i c/n) - floor((i-1) c/n), d_i the same;  pieces (floor(b/2), c_i, d_i) and (ceil(b/2), c_i, d_{i+1}).
First all kinds of pieces that can occur, then every size with c <= 300 one by one, and the weights of the chain in whole numbers for c <= 60."""
import os, re
from fractions import Fraction as F
T = {tuple(map(int, m.group(1, 2, 3))): m.group(4).strip() for m in re.finditer(r'^2 x (\d+) x (\d+) x (\d+)  (.*)$', open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'box12.txt')).read(), re.M)}; assert len(T) == 286
def code(*t): b, c, d = sorted(t); return 2 * d <= b * c and T.get((b, c, d), 'hole') not in ('hole', 'not allowed')
kinds = set()
for b in range(10, 15):
    for bi in (b // 2, b - b // 2):
        for X in (4, 5, 6): kinds |= {(bi, X, d) for d in range(X, 2 * X + 1)}                                              # c/n = X, a whole number;  X <= d/n <= 2 X
        for X in (4, 5): kinds |= {(bi, c, d) for c in (X, X + 1) for d in range(X, 2 * X + 3)}                             # X < c/n < X + 1
bad = sorted(k for k in kinds if not code(*k)); print(len(kinds), 'kinds of pieces, not in the table: %d' % len(bad), bad)
cut = lambda c, n: [i * c // n - (i - 1) * c // n for i in range(1, n + 1)]
num = wrong = 0
for b in range(10, 15):
    b1, b2 = b // 2, b - b // 2
    for c in range(b, 301):
        n = -(-c // 6); assert n >= 2 and 4 * n <= c, (b, c); C = cut(c, n)
        for d in range(c, 2 * c + 1):
            D = cut(d, n); num += 1; good = all(code(b1, C[i], D[i]) and code(b2, C[i], D[(i + 1) % n]) for i in range(n))
            if good and c <= 60:          # weights: u_i + v_i = c_i/c, u_(i+1) + v_i = d_(i+1)/d, sum u = b1/b
                s = [F(0)]
                for i in range(n - 1): s.append(s[-1] + F(D[i + 1], d) - F(C[i], c))
                u0 = (F(b1, b) - sum(s)) / n; u = [u0 + x for x in s]; v = [F(C[i], c) - u[i] for i in range(n)]; good = min(u) > 0 and min(v) > 0 and u[0] + v[-1] == F(D[0], d)
            wrong += not good
print('%d sizes with b = 10 ... 14, c <= 300, d <= 2c, wrong: %d' % (num, wrong))
