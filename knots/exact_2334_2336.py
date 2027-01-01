"""2 x 3 x 3 x 6: 18 equal entries, phases are sixth roots of unity. Checked with whole numbers.
2 x 3 x 3 x 4: the cube. D = E x spin 1/2. All entries in Q(sqrt2, sqrt3, sqrt13, i). Checked symbolically."""
import itertools, sympy as sp
from collections import defaultdict
S6 = '0110:0 1010:0 1200:0 0101:0 1001:2 1221:0 0002:0 0222:1 1102:0 0023:0 0213:0 1123:2 0014:0 0204:3 1114:4 0125:0 1025:4 1215:1'; Z = {tuple(map(int, t.split(':')[0])): int(t.split(':')[1]) for t in S6.split()}; ROOT = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]   # powers of e^(i pi/3) written as p + q e^(i pi/3)
D = (2, 3, 3, 6); ok = len(Z) == 18
for S in ((0, 1), (0, 2), (1, 2), (3,)):
    O = [i for i in range(4) if i not in S]; R = defaultdict(lambda: [0, 0]); a = sp.prod(D[i] for i in S)
    for u, k in Z.items():
        for v, l in Z.items():
            if all(u[i] == v[i] for i in O): r = ROOT[(k - l) % 6]; e = R[tuple(u[i] for i in S), tuple(v[i] for i in S)]; e[0] += r[0]; e[1] += r[1]
    for s in itertools.product(*[range(D[i]) for i in S]):
        for t in itertools.product(*[range(D[i]) for i in S]): ok &= tuple(R[s, t]) == ((18 // a, 0) if s == t else (0, 0))
print('2336 with 18 equal entries:', 'PROVEN' if ok else 'FAILED')
r2, r3, r6, r13, I = sp.sqrt(2), sp.sqrt(3), sp.sqrt(6), sp.sqrt(13), sp.I; Lam = [sp.diag(-1, -1, 2) / r6, sp.diag(1, -1, 0) / r2]; sig = [sp.Matrix([[0, 1], [1, 0]]), sp.Matrix([[0, -I], [I, 0]]), sp.diag(1, -1)]
u = [sp.Matrix([Lam[0][i, i], Lam[1][i, i]]) * sp.sqrt(sp.Rational(3, 2)) for i in range(3)]; v = [sp.Matrix([-x[1], x[0]]) for x in u]
def E(i, sgn): j, k = (i + 1) % 3, (i + 2) % 3; M = sp.zeros(3, 3); M[j, k] = 1 / r2; M[k, j] = sgn / r2; return M
def psi(p1, p2): return {(b, c, j): (Lam[j][b, c] * sp.eye(2) + sum((sig[i] * (p1 * u[i][j] * E(i, -1)[b, c] + p2 * v[i][j] * E(i, 1)[b, c]) for i in range(3)), sp.zeros(2, 2))) / 4 for b in range(3) for c in range(3) for j in range(2)}
z = lambda M: M.applyfunc(lambda x: sp.radsimp(sp.expand(x)))
for p1, p2 in [((2 + 3 * I) / r13, sp.Integer(1))]:
    P = psi(p1, p2)
    AB = all(z(sum((P[b, c, j] * P[d, c, j].H for c in range(3) for j in range(2)), sp.zeros(2, 2)) - (sp.eye(2) / 6 if b == d else sp.zeros(2, 2))) == sp.zeros(2, 2) for b in range(3) for d in range(3)); AC = all(z(sum((P[b, c, j] * P[b, d, j].H for b in range(3) for j in range(2)), sp.zeros(2, 2)) - (sp.eye(2) / 6 if c == d else sp.zeros(2, 2))) == sp.zeros(2, 2) for c in range(3) for d in range(3))
    AD = all(sp.expand(sum(P[b, c, j][x, s] * sp.conjugate(P[b, c, k][y, t]) for b in range(3) for c in range(3)) - (sp.Rational(1, 8) if (x, j, s) == (y, k, t) else 0)) == 0 for x in range(2) for y in range(2) for s in range(2) for t in range(2) for j in range(2) for k in range(2)); print('2334, the cube, phases', p1, p2, '| A and B even:', AB, 'A and C even:', AC, 'A and D even:', AD, 'PROVEN' if AB and AC and AD else 'FAILED'); break
else: print('2334: none of these phases')
