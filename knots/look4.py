# The first three parts alone carry a projector P. Free phases on the levels of a, b, c are used to make as many entries of P real as possible. What numbers are in it?
import sys, numpy as np, itertools
from fractions import Fraction as Q
def polish(V, z, D):                         # a few exact Newton steps with all conditions
    from lm import Knot
    Z = np.zeros(D, complex); Z[tuple(V.T)] = z; return Z / np.linalg.norm(Z)
def P_of(f):
    q = np.load(f); V, z = q['V'], q['z']; D = tuple(V.max(0) + 1); Z = polish(V, z, D); M = Z.reshape(-1, D[3]); return D, D[3] * M @ M.conj().T
def gauge(P, D):                             # phases x_a + y_b + w_c so that entries become real; greedy over a spanning set
    idx = list(itertools.product(*[range(d) for d in D[:3]])); n = sum(D[:3]); off = [0, D[0], D[0] + D[1]]; E = []
    for i in range(len(idx)):
        for j in range(i + 1, len(idx)):
            if abs(P[i, j]) > 1e-9: r = np.zeros(n); [r.__setitem__(off[k] + idx[i][k], r[off[k] + idx[i][k]] + 1) for k in range(3)]; [r.__setitem__(off[k] + idx[j][k], r[off[k] + idx[j][k]] - 1) for k in range(3)]; E.append((r, np.angle(P[i, j]), i, j))
    A, b = [], []
    for r, t, i, j in E:
        if np.linalg.matrix_rank(np.array(A + [r])) > len(A): A.append(r); b.append(-t)
    x = np.linalg.lstsq(np.array(A), np.array(b), rcond=None)[0]; ph = np.exp(1j * np.array([sum(x[off[k] + t[k]] for k in range(3)) for t in idx])); return idx, ph[:, None] * P * ph.conj()[None], len(A)
if __name__ == "__main__":
    for f in sys.argv[1:]:
        D, P = P_of(f); idx, G, k = gauge(P, D); print(f, D, 'P^2=P', '%.0e' % np.abs(G @ G - G).max(), 'free phases used', k); seen = {}
        for i in range(len(idx)):
            for j in range(i, len(idx)):
                if abs(G[i, j]) > 1e-9: v = G[i, j]; key = (round(abs(v) ** 2, 9), round(np.angle(v) / np.pi, 6)); seen.setdefault(key, []).append(''.join(map(str, idx[i])) + '-' + ''.join(map(str, idx[j])))
        for (m, a), L in sorted(seen.items()): fr = Q(m).limit_denominator(4096); print('   |P|^2 %.9f = %s  angle %+.6f pi  (%d) %s' % (m, fr if abs(float(fr) - m) < 2e-9 else '?', a, len(L), ' '.join(L[:7])))
