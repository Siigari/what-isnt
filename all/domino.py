"""DOMINOES.  k copies of the spin j, N = 2j+1 levels each, N k = b c, on C^b x C^c with all partial traces of J_x, J_y, J_z equal to 0:  for all b, c >= 4 and every N >= 2 that divides bc (4 x 4: spin_cert.py).
THE WALK.  b >= 4, c >= 5, b even if bc is even (else exchange b and c).  L = lcm(b, c),  w_i = (i mod b, i + [i/L] mod c),  i = 0 ... bc - 1.  It visits every cell once, and any four cells in a row differ pairwise in row
and column: the steps over h = 1, 2, 3 places are (h, h) or (h, h + 1).   For two such cells P, Q the operators |P><Q| have no partial traces.
Dominoes: {w_0, w_1}, {w_2, w_3}, ... ; if bc is odd: w_0 alone, then {w_1, w_2}, {w_3, w_4}, ...
k even: k/2 pieces of N dominoes. Two copies: on the i-th domino {P, Q} (|P> + |Q>)/sqrt2 = |m> of the first, (|P> - |Q>)/sqrt2 = |-m> of the second, m = j + 1 - i.
k odd, N odd: w_0 = |0>, the next j dominoes |m>, |-m>, m = 1 ... j. The rest as before.
k odd, N even: the first domino holds |1/2> = P, |-1/2> = Q unmixed, then |m>, |-m>, m = 3/2 ... j. The rest as before. Left over: J_z = 1/2 at (0,0), -1/2 at (1,1).
   The dominoes {(0,1),(1,2)}, {(2,0),(3,1)}, {(2,1),(3,2)} are all there (b is even, so every {(2a,s),(2a+1,s+1)} is). Mixing them with another angle gives them (-1/2, 1/2), (-1/2, 1/2), (1/2, -1/2). Then all rows and columns add up to 0."""
import sys, itertools, numpy as np; from math import lcm
free = lambda p, q: p[0] != q[0] and p[1] != q[1]
def walk(b, c): L = lcm(b, c); return [(i % b, (i + i // L) % c) for i in range(b * c)]
def dominoes(b, c): w = walk(b, c); o = b * c % 2; return ([(w[0],)] if o else []) + [(w[i], w[i + 1]) for i in range(o, b * c, 2)]
FIX = {((0, 1), (1, 2)): -.5, ((2, 0), (3, 1)): -.5, ((2, 1), (3, 2)): .5}
def right_way(b, c): return b >= 4 and c >= 5 and (b % 2 == 0 or b * c % 2 == 1)
def split(b, c, N):                                                       # columns: weight vectors (copy, m), rows: cells
    P = dominoes(b, c); n = b * c; k = n // N; j2 = N - 1; V = np.zeros((n, n)); ix = lambda x: x[0] * c + x[1]; col = lambda u, m2: u * N + (j2 - m2) // 2; fix = FIX if k % 2 and N % 2 == 0 else {}
    def put(d, a, e, m): t = np.arccos(max(-1, min(1, fix.get(d, 0) / m))) / 2 if m else np.pi / 4; V[ix(d[0]), a], V[ix(d[1]), a], V[ix(d[0]), e], V[ix(d[1]), e] = np.cos(t), np.sin(t), -np.sin(t), np.cos(t)
    i = u = 0
    if k % 2:
        if N % 2: V[ix(P[0][0]), col(0, 0)] = 1; ms = range(2, j2 + 1, 2)
        else: V[ix(P[0][0]), col(0, 1)] = 1; V[ix(P[0][1]), col(0, -1)] = 1; ms = range(3, j2 + 1, 2)
        i = 1; u = 1
        for m2 in ms: put(P[i], col(0, m2), col(0, -m2), m2 / 2); i += 1
    while u < k:
        for m2 in range(j2, -j2 - 1, -2): put(P[i], col(u, m2), col(u + 1, -m2), m2 / 2); i += 1
        u += 2
    assert i == len(P); return V
def miss(V, b, c, N):
    k = b * c // N; m = (N - 1) / 2 - np.arange(N); up = np.diag(np.sqrt((N - 1) / 2 * (N + 1) / 2 - m[1:] * (m[1:] + 1)), 1); w = np.abs(V @ V.T - np.eye(b * c)).max()
    for M in (up, np.diag(m)): X = (V @ np.kron(np.eye(k), M) @ V.T).reshape(b, c, b, c); w = max(w, np.abs(np.einsum('acbc->ab', X)).max() / N, np.abs(np.einsum('cacb->ab', X)).max() / N)
    return w
if __name__ == '__main__':
    n = 0
    for b in range(4, 61):
        for c in range(5, 61):
            w = walk(b, c); assert len(set(w)) == b * c and all(free(w[i], w[h]) for i in range(b * c) for h in range(i + 1, min(i + 4, b * c))); n += 1
            if b % 2 == 0: D = set(dominoes(b, c)); assert set(FIX) <= D and dominoes(b, c)[0] == ((0, 0), (1, 1))
    print('the walk: every b from 4 and c from 5 up to 60,', n, 'rectangles, all fine'); w = 0; n = 0
    for b in range(4, 15):
        for c in range(5, 15):
            if right_way(b, c):
                for N in range(2, b * c + 1):
                    if b * c % N == 0: e = miss(split(b, c, N), b, c, N); w = max(w, e); n += 1; assert e < 1e-12, (b, c, N, e)
    print('splittings built and measured: %d, all rectangles up to 14 x 14 and every N >= 2 that divides bc, worst miss %.0e' % (n, w))
    V = split(4, 5, 4); sg = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]; j = 1.5; m = j - np.arange(4); up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1); J = [np.kron(np.eye(5), x) for x in ((up + up.T) / 2, (up - up.T) / 2j, np.diag(m))]
    e, q = np.linalg.eigh(sum(np.kron(s, V @ x @ V.T) for s, x in zip(sg, J))); sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'knots'))
    for q, name in ((q[:, e > 0], '+'), (q[:, e < 0], '-')):
        d = q.shape[1]; z = (q / d ** .5).reshape(2, 4, 5, d); T = lambda ax, o: np.abs((lambda M: M @ M.conj().T - np.eye(o) / o)(z.transpose(ax).reshape(o, -1))).max(); print('2 x 4 x 5 x %d: off by AB %.0e AC %.0e BC %.0e D %.0e' % (d, T((0, 1, 2, 3), 8), T((0, 2, 1, 3), 10), T((1, 2, 0, 3), 20), T((3, 0, 1, 2), d)))
