"""Section 3, "How far away?": the lower bounds 2, 6 and 3/2 of Theorem 12 are reached by the splittings printed there; the splittings of 2235 with the symmetry of a cube, for every phase;
and what D says about the state: |rho_AB - 1/2b|^2 + |rho_AC - 1/2c|^2 = 2 k^2 D / (bcd)^2. Numbers in double precision, so "measured"."""
import itertools, numpy as np
from scipy.linalg import expm
def spin(n):                                  # J1, J2, J3 on n levels, highest m first
    j = (n - 1) / 2; m = np.arange(j, -j - 1, -1); p = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1); return [(p + p.T) / 2, (p - p.T) / 2j, np.diag(m).astype(complex)]
def D(J, b, c):
    T = [X.reshape(b, c, b, c) for X in J]; return sum(np.linalg.norm(np.einsum('iaib->ab', t)) ** 2 + np.linalg.norm(np.einsum('aibi->ab', t)) ** 2 for t in T)
def put(cells, n, b, c):                      # one list of cells for each copy of the spin, highest m first
    U = np.zeros((b * c, n * len(cells)))
    for k, C in enumerate(cells):
        for i, (r, s) in enumerate(C): U[r * c + s, k * n + i] = 1
    return [U @ np.kron(np.eye(len(cells)), X) @ U.T for X in spin(n)]
ok = True
for name, cells, n, b, c, want in (('2222', [[(0, 0), (1, 1)], [(0, 1), (1, 0)]], 2, 2, 2, 2), ('2223', [[(0, 0), (1, 1), (0, 1), (1, 0)]], 4, 2, 2, 6), ('2233', [[(0, 0), (1, 1)], [(0, 1), (1, 0)], [(1, 2), (0, 2)]], 2, 2, 3, 1.5)):
    j, v = (n - 1) / 2, D(put(cells, n, b, c), b, c); low = j * b * c * ((j + 1) - j * (b - 1) * (c - 1)); ok &= abs(v - want) < 1e-12 and abs(low - want) < 1e-12; print(name, 'D =', round(v, 12), ' the bound of Theorem 12:', low)
S, L, J, rng = spin(2), spin(3), spin(6), np.random.default_rng(0); sq = np.sqrt
els = [(np.array([0, 0, 1.]), 0., 1.)]        # the 24 rotations of the cube; half turns come up twice, so they count half
for a in itertools.product((-1, 0, 1), repeat=3):
    if any(a): els += [(np.array(a) / np.linalg.norm(a), t, w) for t, w in {1: ((np.pi / 2, 1), (np.pi, .5)), 2: ((np.pi, .5),), 3: ((2 * np.pi / 3, 1),)}[np.count_nonzero(a)]]
rot = lambda g, a, t: expm(-1j * t * sum(x * y for x, y in zip(a, g)))
def sign(a, t):                               # -1 for the quarter turns and for half turns about an edge: the parity on the four diagonals
    M = expm(t * np.array([[0, -a[2], a[1]], [a[2], 0, -a[0]], [-a[1], a[0], 0]])); d = np.array([(1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)]); return round(np.linalg.det((abs(abs(d @ M.T @ d.T) - 3) < 1e-6).astype(float)))
def inter(): X = rng.normal(size=(6, 6)) + 1j * rng.normal(size=(6, 6)); return sum(w * sign(a, t) * np.kron(rot(S, a, t), rot(L, a, t)) @ X @ rot(J, a, t).conj().T for a, t, w in els)
A, B = inter(), inter(); w, v = np.linalg.eigh(A.conj().T @ A); g = np.argmax(np.diff(w)) + 1; parts = []
for q in (v[:, :g], v[:, g:]): u, s, h = np.linalg.svd(B @ q @ q.conj().T); r = q.shape[1]; parts.append(u[:, :r] @ h[:r])
X, V = [], []
for f in np.linspace(0, 2 * np.pi, 1441):
    U = parts[0] + np.exp(1j * f) * parts[1]; T = [U @ Q @ U.conj().T for Q in J]; X.append((np.trace(np.einsum('aibi->ab', T[2].reshape(2, 3, 2, 3)) @ (2 * S[2])) / 2).real); V.append(D(T, 2, 3))
X, V = np.array(X), np.array(V); fit = abs(V - 6 * (X ** 2 + ((-.5 - X) / 2) ** 2)).max(); ends = abs(X.min() - (7 / 18 - 8 * sq(10) / 9)) + abs(X.max() - (7 / 18 + 8 * sq(10) / 9)); ok &= sorted(p.shape[0] and round(np.linalg.norm(p) ** 2) for p in parts) == [2, 4] and fit < 1e-9 and ends < 1e-4 and .3 - 1e-9 < V.min() < .3005 and X.min() < -.1 < X.max()
print('2235 with the symmetry of a cube: x runs from %.5f to %.5f (7/18 -+ 8 sqrt(10)/9), D from %.4f up, D = 6(x^2+y^2) with x + 2y = -1/2 up to %.0e' % (X.min(), X.max(), V.min(), fit))
for b, c, k in ((2, 3, 3), (2, 3, 1), (3, 4, 2), (2, 2, 1)):
    n = b * c // k; Q = np.linalg.qr(rng.normal(size=(b * c,) * 2) + 1j * rng.normal(size=(b * c,) * 2))[0]; JJ = [Q @ np.kron(np.eye(k), x) @ Q.conj().T for x in spin(n)]; j = (n - 1) / 2; W = sum(np.kron(2 * s, x) for s, x in zip(S, JJ))
    for P in (((j + 1) * np.eye(2 * b * c) + W) / n, (j * np.eye(2 * b * c) - W) / n):
        d = round(np.trace(P).real); r = (P / d).reshape(2, b, c, 2, b, c); l = np.linalg.norm(np.einsum('abixyi->abxy', r).reshape(2 * b, -1) - np.eye(2 * b) / (2 * b)) ** 2 + np.linalg.norm(np.einsum('aibxiy->abxy', r).reshape(2 * c, -1) - np.eye(2 * c) / (2 * c)) ** 2; ok &= abs(l - 2 * k * k * D(JJ, b, c) / (b * c * d) ** 2) < 1e-12 and np.linalg.norm(P @ P - P) < 1e-9
print('what D says about the state: 8 random splittings'); print('all ok' if ok else 'FAIL')
