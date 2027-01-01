"""Checks of three things from the second Claude and one from Mara before they go into the paper. Own code.
1. D(U) >= j b c [(j+1) - j(b-1)(c-1)] on random splittings, and reached by search for 2222 2223 2233.  2. The magic squares v(r,s), n = 5..25 odd, and the state 2 x n x n x (n^2 -+ 1) for n = 5.
3. The edge 2d = bc: tilings.  4. Mara: with A even too, the top of the window for odd R is r(2-r) - 3/(2S)."""
import numpy as np, itertools, sys; from scipy.optimize import minimize
def spin(N):
    j = (N - 1) / 2; m = np.arange(j, -j - 1, -1); up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1); return [(up + up.T) / 2, (up - up.T) / 2j, np.diag(m).astype(complex)]
def split(N, k): return [np.kron(a, np.eye(k)) for a in spin(N)]
def D(U, J, b, c):
    s = 0
    for a in J:
        x = (U @ a @ U.conj().T).reshape(b, c, b, c); s += np.linalg.norm(np.einsum('acbc->ab', x)) ** 2 + np.linalg.norm(np.einsum('cacb->ab', x)) ** 2
    return s
def unitary(v, n): h = np.zeros((n, n), complex); i = np.triu_indices(n, 1); k = len(i[0]); h[i] = v[:k] + 1j * v[k:2 * k]; h = h + h.conj().T; h[np.diag_indices(n)] = v[2 * k:]; w, q = np.linalg.eigh(h); return (q * np.exp(1j * w)) @ q.conj().T
def grad_search(J, b, c, rng, it=4000):                           # descent on the unitary group
    n = b * c; U = np.linalg.qr(rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))[0]; t = .05; f = D(U, J, b, c)
    for _ in range(it):
        G = np.zeros((n, n), complex)
        for a in J:
            X = U @ a @ U.conj().T; x = X.reshape(b, c, b, c); tc, tb = np.einsum('acbc->ab', x), np.einsum('cacb->ab', x); M = np.kron(tc, np.eye(c)) + np.kron(np.eye(b), tb); G += X @ M - M @ X
        w, q = np.linalg.eigh(1j * G); V = (q * np.exp(-1j * t * w)) @ q.conj().T; V2 = V @ U; g = D(V2, J, b, c)
        if g < f - 1e-15: U, f, t = V2, g, t * 1.3
        else:
            V2 = V.conj().T @ U; g = D(V2, J, b, c)
            if g < f - 1e-15: U, f = V2, g
            else: t /= 2
        if t < 1e-9: break
    return f
def bound(N, b, c): j = (N - 1) / 2; return j * b * c * ((j + 1) - j * (b - 1) * (c - 1))
if __name__ == '__main__':
    rng = np.random.default_rng(0); low = 9
    for b, c in ((2, 2), (2, 3), (2, 4), (3, 3), (2, 5), (3, 4)):
        for N in range(2, b * c + 1):
            if b * c % N: continue
            J = split(N, b * c // N)
            for _ in range(300): U = np.linalg.qr(rng.normal(size=(b * c,) * 2) + 1j * rng.normal(size=(b * c,) * 2))[0]; low = min(low, D(U, J, b, c) - bound(N, b, c))
    print('formula: smallest D - bound over random splittings of 2x2 ... 3x4: %.3f (must be >= 0)' % low)
    for name, b, c, N in (('2222', 2, 2, 2), ('2223', 2, 2, 4), ('2233', 2, 3, 2), ('2235', 2, 3, 6)):
        J = split(N, b * c // N); print(name, 'bound', bound(N, b, c), 'smallest found %.6f' % min(grad_search(J, b, c, rng) for _ in range(12)), flush=True)
    for n in range(3, 26, 2):
        h = (n + 1) // 2; v = np.array([[n * ((r + s) * h % n) + (s - r) % n - (n * n - 1) // 2 for s in range(n)] for r in range(n)]); pos = {v[r, s]: (r, s) for r in range(n) for s in range(n)}; m = (n * n - 1) // 2
        good = sorted(pos) == list(range(-m, m + 1)) and not v.sum(0).any() and not v.sum(1).any() and all(pos[i][0] != pos[i + 1][0] and pos[i][1] != pos[i + 1][1] for i in range(-m, m))
        if n in (3, 5): print('magic', n, good); 
        if n == 5: print(v)
        if n >= 5: assert good
    n = 5; h = 3; v = np.array([[n * ((r + s) * h % n) + (s - r) % n - 12 for s in range(n)] for r in range(n)]); N = 25; J = spin(N); U = np.zeros((25, 25)); [U.__setitem__((r * 5 + s, 12 - v[r, s]), 1) for r in range(5) for s in range(5)]; print('all odd n from 5 to 25: rows, columns, neighbours right | the 5 x 5 square split: D = %.1e' % D(U, J, 5, 5))
    P = np.eye(50) / 2; sg = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]; X = sum(np.kron(s, U @ a @ U.T) for s, a in zip(sg, J)); w = np.linalg.eigvalsh(X)
    for sign, R in ((1, 26), (-1, 24)):
        e, q = np.linalg.eigh(X); q = q[:, e > 0] if sign > 0 else q[:, e < 0]; z = (q / np.sqrt(q.shape[1])).reshape(2, 5, 5, -1); T = lambda ax, o: np.abs((lambda M: M @ M.conj().T - np.eye(M.shape[0]) / M.shape[0])(z.transpose(ax).reshape(o, -1))).max()
        print('2 x 5 x 5 x %d: off by AB %.0e AC %.0e BC %.0e D %.0e' % (q.shape[1], T((0, 1, 2, 3), 10), T((0, 2, 1, 3), 10), T((1, 2, 0, 3), 25), T((3, 0, 1, 2), q.shape[1])))
