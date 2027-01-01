"""How rigid is the ladder? Two qubits, C with m levels, one spin with 2m levels, put into the 2 x m cells the standard way (tr_B J = 0 exactly).
Which small changes K keep tr_B J = 0, and what do they do to T = tr_C J?   python kernel.py 3 4 5 ..."""
import sys, numpy as np
def spin(n):
    j = (n - 1) / 2; mu = j - np.arange(n); Jz = np.diag(mu).astype(complex); up = np.zeros((n, n), complex)
    for i in range(1, n): up[i - 1, i] = np.sqrt(j * (j + 1) - mu[i] * (mu[i] + 1))
    return [(up + up.conj().T) / 2, (up - up.conj().T) / 2j, Jz]
def ladder(m):          # level i sits in row i mod 2, column min(i, 2m-1-i); index of a cell = row * m + column
    n = 2 * m; W = np.zeros((n, n)); 
    for i in range(n): W[(i % 2) * m + min(i, n - 1 - i), i] = 1
    return [W @ J @ W.T for J in spin(n)]
def trB(X, m): return X[:m, :m] + X[m:, m:]
def trC(X, m): Y = X.reshape(2, m, 2, m); return np.einsum('ajbj->ab', Y)
def basis(n):
    B = []
    for a in range(n):
        for b in range(a, n):
            E = np.zeros((n, n), complex); E[a, b] = E[b, a] = 1 / (1 if a == b else 2 ** .5); B.append(E)
            if a < b: E = np.zeros((n, n), complex); E[a, b] = 1j / 2 ** .5; E[b, a] = -1j / 2 ** .5; B.append(E)
    return B
def study(m, J=None):
    n = 2 * m; J = J or ladder(m); assert max(abs(trB(X, m)).max() for X in J) < 1e-9; B = basis(n); rows = []; T = []
    for K in B:
        d = [1j * (K @ X - X @ K) for X in J]; v = np.concatenate([trB(x, m).ravel() for x in d]); rows.append(np.concatenate([v.real, v.imag])); t = np.concatenate([trC(x, m).ravel() for x in d]); T.append(np.concatenate([t.real, t.imag]))
    A = np.array(rows).T; T = np.array(T).T; u, s, vh = np.linalg.svd(A); r = (s > 1e-9 * s[0]).sum(); N = vh[r:]; gauge = m * m + 3; dT = np.linalg.matrix_rank(T @ N.T, tol=1e-8)
    return n * n - r - gauge, dT, s[r - 1], N, T, B
if __name__ == '__main__':
    for m in map(int, sys.argv[1:]):
        k, dT, gap, *_ = study(m); t = [trC(X, m) for X in ladder(m)]; print('m %2d: small changes besides the trivial ones: %3d (3 of them turn the whole spin), directions they move T: %d, smallest nonzero %.3f, T = diag %s' % (m, k, dT, gap, [round(float(np.trace(t[i] @ s).real / 2), 3) for i, s in enumerate(([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]))]), flush=True)
