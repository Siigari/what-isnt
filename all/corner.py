"""Codes 2 x b x c x d close to the edge: e = bc - 2d is small, and the empty part E of B x C (dimension e, both marginals even) is built in.
Then A x D -> S = the rest of B x C is a unitary U (2d x 2d) and what is asked is Tr_C U (s_i x 1) U+ = 0 and Tr_B U (s_i x 1) U+ = 0 for the three Pauli matrices. All in whole numbers, see spin_cert.py.
3 7 9: E = span over i of sum_(j != i) |j>|(ij)> + |i>|0>/sqrt3 (from the diagonal pencil 2 x 3 x 3 by taking complements).  4 6 11: E = spin 1/2 inside (spin 1/2 x C^2) x (spin 1 x C^2), the two C^2 in a Bell state."""
import sys, numpy as np; from math import isqrt; import spin_cert as X; from spin_cert import QK
QW = 110
def root(s, p, q): return s * isqrt((p << (2 * QW)) // q)                 # s sqrt(p/q) * 2^QW, error < 1
def space(name):                                                         # orthonormal basis of S: list of {(b level, c level): (sign, p, q)}; and of E for the test
    if name == '3 7 9':
        lab = {(i, j): n for n, (i, j) in enumerate((i, j) for i in range(3) for j in range(3) if i != j)}; used = set(); S, E = [], []
        for i in range(3):
            j, k = [x for x in range(3) if x != i]; t = [(j, lab[i, j]), (k, lab[i, k]), (i, 6)]; used |= set(t); E.append({t[0]: (1, 3, 7), t[1]: (1, 3, 7), t[2]: (1, 1, 7)}); S += [{t[0]: (1, 1, 2), t[1]: (-1, 1, 2)}, {t[0]: (1, 1, 14), t[1]: (1, 1, 14), t[2]: (-1, 6, 7)}]
        return 3, 7, 9, S + [{(r, s): (1, 1, 1)} for r in range(3) for s in range(7) if (r, s) not in used], E
    if name == '4 6 11':
        B = lambda s, u: 2 * s + u; C = lambda m, u: 2 * m + u; used = set(); S, E = [], []                    # s = 0 up, 1 down; m = 0, 1, 2 for +1, 0, -1
        for (x, y), (p, q) in ((((1, 0), (0, 1)), ((1, 1), (-1, 1))), (((1, 1), (0, 2)), ((1, 1), (-1, 1)))):  # up: sqrt(2/3)|+1,down> - sqrt(1/3)|0,up>; down: sqrt(1/3)|0,down> - sqrt(2/3)|-1,up>
            up_ = (x, y) == ((1, 0), (0, 1)); a, b = (2, 1) if up_ else (1, 2); cs = [((B(x[0], u), C(x[1], u)), (B(y[0], u), C(y[1], u))) for u in (0, 1)]; used |= {t for c in cs for t in c}
            E.append({cs[0][0]: (1, a, 6), cs[0][1]: (-1, b, 6), cs[1][0]: (1, a, 6), cs[1][1]: (-1, b, 6)}); S += [{c[0]: (1, b, 3), c[1]: (1, a, 3)} for c in cs] + [{cs[0][0]: (1, a, 6), cs[0][1]: (-1, b, 6), cs[1][0]: (-1, a, 6), cs[1][1]: (1, b, 6)}]
        return 4, 6, 11, S + [{(r, s): (1, 1, 1)} for r in range(4) for s in range(6) if (r, s) not in used], E
def run(name):
    b, c, d, S, E = space(name); n = 2 * d; assert len(S) == n; W = np.zeros((b * c, n + len(E)))
    for k, v in enumerate(S + E):
        for (r, s), (g, p, q) in v.items(): W[r * c + s, k] = g * (p / q) ** .5
    e = W[:, n:] @ W[:, n:].T; e = e.reshape(b, c, b, c); print(name, 'basis orthonormal %.0e' % np.abs(W.T @ W - np.eye(b * c)).max(), '| marginals of the empty part %.0e %.0e' % (np.abs(np.einsum('acbc->ab', e) - np.eye(b) * len(E) / b).max(), np.abs(np.einsum('cacb->ab', e) - np.eye(c) * len(E) / c).max()))
    w = [{t: root(*v) for t, v in s.items()} for s in S]; one = 1 << QK; sg = [{(0, 1): (one, 0), (1, 0): (one, 0)}, {(0, 1): (0, -one), (1, 0): (0, one)}, {(0, 0): (one, 0), (1, 1): (-one, 0)}]
    G = [{(p * d + x, q * d + x): v for (p, q), v in g.items() for x in range(d)} for g in sg]; I = {(i, i): (one, 0) for i in range(n)}; ops = [([(r, s, one, 0, 0) if False else (r, s, re * one, im * one) for r, s, re, im in t], I, 0) for t in X.basis(n)] + [([(i, i, one, 0) for i in range(n)], I, n)]
    def low(t, side):                                                    # <S_x| t |S_y> for t on B or C, rounded to 2^-QK
        o = {}
        for r, s, re, im in t:
            for x in range(n):
                for (p, q), v in w[x].items():
                    if (p if side == 0 else q) != r: continue
                    u = (s, q) if side == 0 else (p, s)
                    for y in range(n):
                        z = w[y].get(u)
                        if z is not None: a = o.get((x, y), (0, 0)); o[x, y] = (a[0] + re * v * z, a[1] + im * v * z)
        h = 2 * QW - QK; return [(x, y, (a + (1 << (h - 1))) >> h, (b_ + (1 << (h - 1))) >> h) for (x, y), (a, b_) in o.items() if a or b_]
    for g in G:
        for side, z in ((0, b), (1, c)):
            for t in X.basis(z): ops.append((low(t, side), g, 0))
    K = []; h = n * n
    for O, g, _ in ops:
        q = {}
        for s, r, a1, b1 in O:
            for (p, t), (a2, b2) in g.items():
                re, im = (a1 * a2 - b1 * b2) >> QK, (a1 * b2 + b1 * a2) >> QK; i, j = s * n + t, r * n + p
                for (u, v), x in (((i, j), re), ((h + i, h + j), re), ((i, h + j), -im), ((h + i, j), im)):
                    if x: q[u, v] = q.get((u, v), 0) + x
        K.append(q)
    y = X.prove(K, [o[2] for o in ops], n, n, name, '2 x %d x %d x %d' % (b, c, d), off=4)
    if y is None: return False
    U = (y[:h] + 1j * y[h:]).reshape(n, n); z = (W[:, :n] @ U).reshape(b, c, 2, d).transpose(2, 0, 1, 3) / n ** .5; sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'knots')); from family import off; print('   as a state: off by %.0e' % off(z)); np.save('seeds/z-2-%s.npy' % name.replace(' ', '-'), z); return True
if __name__ == '__main__': [run(a.replace(',', ' ')) for a in sys.argv[1:]]
