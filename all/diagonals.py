"""Quaternions on diagonals: 2 x b x c x d exists for b >= 8 and 2c <= d <= (b/2 - 2) c.
The cells of the b x c grid are cut into the c diagonals T_j = {(r, j + r)}. Cells on one diagonal differ pairwise in row and column, so partial traces only see diagonal entries.
Weights w in [0,1] with equal row sums 2d/b, equal column sums 2d/c, and on every diagonal the sum 2f: f even, or f >= 3 and w constant there.  Then every diagonal carries f copies of a spin 1/2 without diagonal entries (f even: a real projector with diagonal w, and the quaternions i, j, k on its range).
    python diagonals.py weights B C     all sizes b <= B, c <= C, fractions only
    python diagonals.py states N seed   builds N random states and measures every pair"""
import sys, numpy as np; from fractions import Fraction as Q; from math import gcd, floor, ceil
def weights(b, c, d):                                                    # w_j(r) = lam/b + p_j(r) - p_{j-1}(r+1),  p_j(0) = p_j(b) = 0, sum_r p_j = Phi_j, sum_j p_j = 0
    lam = Q(2 * d, c); k = floor(lam / 4)
    if d % 2 == 0:
        q = Q(d, 2 * c).denominator; Phi = [Q(2 * (q - 1), q) - 4 * (j * lam / 4 - floor(j * lam / 4)) for j in range(c)]; p = [[Q(0)] + [Phi[j] / (b - 1)] * (b - 1) + [Q(0)] for j in range(c)]
    elif lam.denominator == 1 and lam % 4 == 2: return [[lam / b] * b for j in range(c)]
    else:
        h = 4 * k + 2; f0 = h - lam; Phi = []
        for j in range(c):
            x = (j * lam - f0 / 2) / 4; n = floor(x + Q(1, 2)); n -= (x + Q(1, 2)).denominator == 1 and 2 * j < c - 1; Phi.append(4 * (n - x))      # nearest integer; ties so that Phi_{c-1-j} = - Phi_j
        C = -sum(Phi) / c; assert abs(C) <= Q(2, c); Phi = [f + C for f in Phi]; g = [Q(0)] + [Q(1, b - 2)] * (b - 2) + [Q(0), Q(0)]
        p0 = [f0 * r / (b * (b - 1)) + C * g[r] if r < b else Q(0) for r in range(b + 1)]; pm = [Q(0)] + [-f0 * (b - r) / (b * (b - 1)) + C * g[r - 1] for r in range(1, b)] + [Q(0)]
        y = [Q(0)] + [-(p0[r] + pm[r] - (Phi[0] + Phi[-1]) / (b - 1)) / (c - 2) for r in range(1, b)] + [Q(0)]
        p = [[Q(0)] + [Phi[j] / (b - 1) + y[r] for r in range(1, b)] + [Q(0)] for j in range(c)]; p[0] = p0; p[-1] = pm
    return [[lam / b + p[j][r] - p[j - 1][r + 1] for r in range(b)] for j in range(c)]
def check(b, c, d, w):                                                   # w[j][r] is the cell (r, j + r)
    ok = all(0 <= v <= 1 for t in w for v in t) and all(sum(w[j][r] for j in range(c)) == Q(2 * d, b) for r in range(b)) and all(sum(w[(s - r) % c][r] for r in range(b)) == Q(2 * d, c) for s in range(c)); odd = 0
    for t in w:
        s = sum(t); ok &= s.denominator == 1 and s % 2 == 0 and s >= 4 and (s % 4 == 0 or len(set(t)) == 1); odd += s % 4 != 0
    return bool(ok), odd
def horn(w):                                                             # real b x m matrix with orthonormal columns and squared row lengths w (Horn's theorem, one rotation for each row)
    b = len(w); m = int(round(sum(w))); w = np.array(w, float); a = np.zeros((b, m)); a[:m] = np.eye(m); left = list(range(b)); goal = list(np.argsort(-w)); out = np.zeros((b, m))
    while len(goal) > 1:                                                 # rows still to give away: lengths majorize the goals
        g = goal.pop(0); n = [(a[i] @ a[i], i) for i in left]; hi = [x for x in n if x[0] >= w[g] - 1e-15]; lo = [x for x in n if x[0] <= w[g] + 1e-15]
        if not hi: x = max(n); left.remove(x[1]); out[g] = a[x[1]]; continue
        i = min(hi)[1]                                                   # shortest one that is long enough
        if abs(a[i] @ a[i] - w[g]) < 1e-15 or not lo: left.remove(i); out[g] = a[i]; continue
        l = max(x for x in lo if x[1] != i)[1]; x, y, z = a[i] @ a[i], a[l] @ a[l], a[i] @ a[l]                                    # longest one that is not
        r = np.roots([y - w[g], 2 * z, x - w[g]]).real; s = r[np.argmin(abs(r))]; ci = 1 / np.hypot(1, s); si = s * ci; ai, al = a[i].copy(), a[l].copy(); out[g] = ci * ai + si * al; a[l] = -si * ai + ci * al; left.remove(i)
    out[goal[0]] = a[left[0]]; return out
I4 = [np.array(x, float) for x in ([[0, -1, 0, 0], [1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]], [[0, 0, -1, 0], [0, 0, 0, 1], [1, 0, 0, 0], [0, -1, 0, 0]], [[0, 0, 0, -1], [0, 0, -1, 0], [0, 1, 0, 0], [1, 0, 0, 0]])]          # left multiplication by i, j, k
def state(b, c, d, w):                                                   # isometry C^2 x C^d -> C^b x C^c as an array [a, i, r, s]
    sg = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]; W = np.zeros((2, d, b, c), complex); at = 0
    for j, t in enumerate(w):
        v = [float(x) for x in t]; m = int(sum(t)); f = m // 2; r = np.arange(b); s = (j + r) % c
        if m % 4 == 0:
            a = horn(v); S = [1j * np.kron(np.eye(m // 4), x) for x in I4]; P = (np.eye(m) + S[2]) / 2; l, u = np.linalg.eigh(P); up = u[:, l > .5]; dn = (S[0] - 1j * S[1]) / 2 @ up; V = np.stack([a @ up, a @ dn])                       # spin up and spin down, (cells, copies)
        else: e = np.exp(2j * np.pi / b); k = np.arange(f); V = np.stack([e ** (2 * k * r[:, None]), np.exp(2j * np.pi * k / f) * e ** ((2 * k + 1) * r[:, None])]) / b ** .5
        W[:, at:at + f, r, s] = V.transpose(0, 2, 1); at += f
    assert at == d; return W / (2 * d) ** .5
def miss(W):                                                             # W[a, i(D), r(B), s(C)]
    x = W.transpose(0, 2, 3, 1); n = x.shape; out = 0
    for ax in ((0, 1), (0, 2), (0, 3)):
        o = [i for i in range(4) if i not in ax]; M = x.transpose(*ax, *o).reshape(n[ax[0]] * n[ax[1]], -1); R = M @ M.conj().T; out = max(out, abs(R - np.eye(len(R)) / len(R)).max())
    return out
if __name__ == '__main__':
    if sys.argv[1] == 'weights':
        B, C = int(sys.argv[2]), int(sys.argv[3]); b0 = int(sys.argv[4]) if len(sys.argv) > 4 else 8; n = bad = no = 0
        for b in range(b0, B + 1):
            for c in range(b, C + 1):
                for d in range(2 * c, (b - 4) * c // 2 + 1):
                    ok, odd = check(b, c, d, weights(b, c, d)); n += 1; no += d % 2
                    if not ok: bad += 1; print('BAD', b, c, d) if bad < 12 else None
        print(n, 'sizes (%d with d odd), bad: %d' % (no, bad))
    else:
        rng = np.random.default_rng(int(sys.argv[3])); worst = 0
        for _ in range(int(sys.argv[2])):
            b = int(rng.integers(8, 15)); c = int(rng.integers(b, 22)); d = int(rng.integers(2 * c, (b - 4) * c // 2 + 1)); w = weights(b, c, d); assert check(b, c, d, w)[0]; e = miss(state(b, c, d, w)); worst = max(worst, e); print('2 x %d x %d x %d  AB, AC, AD off by %.0e' % (b, c, d, e), flush=True)
        print('worst %.0e' % worst)
