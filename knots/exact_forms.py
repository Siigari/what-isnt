"""Four knots written down exactly. Arithmetic in Z[sqrt2, sqrt3, i]: a number is 8 integers, for 1, r2, r3, r6 and i times these."""
import numpy as np, itertools
from math import sqrt
from fractions import Fraction as Q
MUL = {}                                    # products of 1, r2, r3, r6
for a, x in enumerate((1, 2, 3, 6)):
    for b, y in enumerate((1, 2, 3, 6)): n = x * y; f = 1; [(f := f * k, n := n // (k * k)) for k in (2, 3) if n % (k * k) == 0]; [(f := f * k, n := n // (k * k)) for k in (2, 3) if n % (k * k) == 0]; MUL[a, b] = ((1, 2, 3, 6).index(n), f)
def mul(A, B):                              # matrix product, entries as last axis of length 8, python ints
    n, k, m = A.shape[0], A.shape[1], B.shape[1]; C = np.zeros((n, m, 8), object)
    for (a, b), (c, f) in MUL.items():
        rr = A[:, :, a].dot(B[:, :, b]); ii = A[:, :, 4 + a].dot(B[:, :, 4 + b]); ri = A[:, :, a].dot(B[:, :, 4 + b]); ir = A[:, :, 4 + a].dot(B[:, :, b]); C[:, :, c] += f * (rr - ii); C[:, :, 4 + c] += f * (ri + ir)
    return C
val = lambda t: sum(int(t[i]) * sqrt((1, 2, 3, 6)[i]) for i in range(4)) + 1j * sum(int(t[4 + i]) * sqrt((1, 2, 3, 6)[i]) for i in range(4))
CAND = []
for i in range(4):
    for c in range(1, 9):
        for ph in range(4): t = [0] * 8; t[i + (4 if ph % 2 else 0)] = c if ph < 2 else -c; CAND.append(tuple(t))
for s1 in (1, -1):
    for s2 in (1, -1): t = [0] * 8; t[0], t[7] = 2 * s1, s2; CAND.append(tuple(t)); t = [0] * 8; t[4], t[3] = 2 * s1, s2; CAND.append(tuple(t))
CV = np.array([val(t) for t in CAND])
def projector(name, scale):                 # recognize scale * P entry by entry, then prove P^2 = P and the evenly mixed pairs with whole numbers
    from look4 import P_of, gauge
    D, P = P_of('tiny-%s-1.npz' % name); D = tuple(int(x) for x in D); idx, G, _ = gauge(P, D); n = len(idx); X = np.zeros((n, n, 8), object); worst = 0
    for i in range(n):
        for j in range(n):
            if abs(G[i, j]) > 1e-8: k = int(np.argmin(abs(CV - scale * G[i, j]))); worst = max(worst, abs(CV[k] - scale * G[i, j])); X[i, j] = CAND[k]
    ok = (mul(X, X) == scale * X).all(); H = X.copy(); H[:, :, 4:] = -H[:, :, 4:]; herm = (H.transpose(1, 0, 2) == X).all(); a, b, c, d = D; T = X.reshape(a, b, c, a, b, c, 8)
    def even(S, dim): M = {(0, 1): np.einsum('abkxykq->abxyq', T), (0, 2): np.einsum('akcxkzq->aczxq' if 0 else 'akcxkzq->acxzq', T), (1, 2): np.einsum('kbckyzq->bcyzq', T)}[S].reshape(dim, dim, 8); W = np.zeros((dim, dim, 8), object); [W.__setitem__((i, i, 0), Q(scale * d, dim)) for i in range(dim)]; return (M == W).all()
    r = [even((0, 1), a * b), even((0, 2), a * c), even((1, 2), b * c)]; trace = sum(X[i, i, 0] for i in range(n)); print(name, 'read off to %.0e' % worst, '| P^2 = P:', ok, 'hermitian:', herm, 'rank', Q(int(trace), scale), '| pairs evenly mixed:', r); return ok and herm and all(r) and trace == scale * d, X, idx
if __name__ == '__main__':
    import json; out = {}
    for name, s in (('2246', 4), ('2247', 8)): ok, X, idx = projector(name, s); print('   PROVEN' if ok else '   FAILED'); out[name] = dict(scale=s, basis=[''.join(map(str, t)) for t in idx], entries=[[i, j, [int(v) for v in X[i, j]]] for i in range(len(idx)) for j in range(len(idx)) if any(X[i, j])], numbers='1, sqrt2, sqrt3, sqrt6, i, i sqrt2, i sqrt3, i sqrt6')
    json.dump(out, open('exact-projectors.json', 'w'))
