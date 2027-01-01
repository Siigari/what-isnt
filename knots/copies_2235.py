"""How far away is 2235?   python bounds.py n [processes]          (n = 2, 3, 4: seconds to a minute;  n = 5: ten minutes with 12 processes, 6 GB)

D(U) = sum_i |tr_B J_i|^2 + |tr_C J_i|^2 for the spin 5/2 on C^2 x C^3 (U = the unitary that puts the six levels of the spin on B x C).  An AME state 2 x 2 x 3 x 5 is a U with D(U) = 0.
This program finds a LOWER bound for D over all U from n copies, by semidefinite programming.  Ordinary floating-point numbers, no error bounds: strong evidence, not a proof.

 (C^6)^n = sum_J V_J x M_J  (total spin J),   (C^2)^n = sum_l W_l x S^l,   (C^3)^n = sum_m W'_m x S^m   (l, m: Young diagrams with n boxes, S^l: representation of the permutations).
 For given U and (J, l, m) let omega(U) = 1/(2J+1) sum A* A, where A are the matrix elements of U^n between V_J x M_J and W_l x W'_m x S^l x S^m, summed over V, W, W'.
 omega(U) is positive semidefinite on the vectors of S^l x S^m x M_J that all permutations leave alone, and D is a linear function of all these omegas.
 All omega(U) lie in an affine space; random U find it (its dimension is far below the number of samples).  The minimum of D over all positive omegas in this space is the bound."""
import sys, os
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
import numpy as np, time
from scipy.linalg import eigh, cho_factor, cho_solve
J2, dB, dC, d = 5, 2, 3, 6
def permop(p, d): return np.arange(d ** len(p)).reshape((d,) * len(p)).transpose(p).ravel()
def swap(n, k): return [k + 1 if i == k else k if i == k + 1 else i for i in range(n)]
def null(A): w, v = np.linalg.eigh(A.T @ A); return v[:, w < 1e-9]
def seminormal(n):          # S^l in Young's orthogonal form: the matrices of the neighbor swaps
    T = {}
    def go(shape, cont):
        if sum(shape) == n: T.setdefault(tuple(shape), []).append(cont); return
        for r in range(len(shape) + 1):
            if r == len(shape): go(shape + [1], cont + (-r,))
            elif r == 0 or shape[r - 1] > shape[r]: s = list(shape); s[r] += 1; go(s, cont + (s[r] - 1 - r,))
    go([1], (0,)); R = {}
    for l, L in T.items():
        R[l] = []
        for k in range(n - 1):
            M = np.zeros((len(L), len(L)))
            for i, t in enumerate(L):
                r = 1. / (t[k + 1] - t[k]); M[i, i] = r; u = t[:k] + (t[k + 1], t[k]) + t[k + 2:]
                if u in L and abs(r) < .999: M[L.index(u), i] = np.sqrt(1 - r * r)
            R[l].append(M)
    return R
def adapted(n, q, R):          # (C^q)^n = sum_l W_l x S^l:  arrays (q^n, dim W, dim S)
    N = q ** n; out = {}
    for l, mats in R.items():
        if len(l) > q: continue
        f = len(mats[0]); X = null(np.concatenate([np.kron(np.eye(N)[permop(swap(n, k), q)], np.eye(f)) - np.kron(np.eye(N), m.T) for k, m in enumerate(mats)])).T.reshape(-1, N, f); out[l] = np.sqrt(f) * X.transpose(1, 0, 2)
    return out
def spins(n):          # weight spaces: index lists and orthogonal matrices whose columns are the states |J, M, x>
    j = J2 / 2; wt = sum(np.meshgrid(*[np.arange(J2, -J2 - 1, -2)] * n, indexing='ij')).ravel(); I = {M: np.where(wt == M)[0] for M in range(-J2 * n, J2 * n + 1, 2)}; dig = np.array(np.unravel_index(np.arange(d ** n), (d,) * n)); pos = np.empty(d ** n, int)
    for a in I.values(): pos[a] = np.arange(len(a))
    W = {}; mult = {}; prev = None
    for M in range(J2 * n, -J2 * n - 1, -2):
        cols = {}
        if prev is not None:
            L = np.zeros((len(I[M]), len(I[M + 2])))
            for f in range(n):
                a = dig[f][I[M + 2]]; ok = a < d - 1; m = j - a[ok]; L[pos[I[M + 2][ok] + d ** (n - 1 - f)], np.where(ok)[0]] += np.sqrt(j * (j + 1) - m * (m - 1))
            for J, c in prev.items():
                if J >= -M: cols[J] = L @ c / np.sqrt((J / 2) * (J / 2 + 1) - (M + 2) / 2 * ((M + 2) / 2 - 1))
        if M >= 0:
            Q = np.concatenate(list(cols.values()), 1) if cols else np.zeros((len(I[M]), 0)); k = len(I[M]) - Q.shape[1]
            if k: cols[M] = np.linalg.eigh(np.eye(len(I[M])) - Q @ Q.T)[1][:, -k:]; mult[M] = k
        W[M] = cols; prev = cols
    return I, W, mult, pos
class Setup:
    def __init__(s, n):
        s.n = n; R = seminormal(n); AB, AC = adapted(n, dB, R), adapted(n, dC, R); s.I, s.W, s.mult, pos = spins(n); rng = np.random.default_rng(7); unit = lambda k: (lambda v: v / np.linalg.norm(v))(rng.normal(size=k)); a0 = {l: unit(x.shape[2]) for l, x in AB.items()}; c0 = {m: unit(x.shape[2]) for m, x in AC.items()}
        s.blocks = []; EB = {l: x @ a0[l] for l, x in AB.items()}; EC = {m: x @ c0[m] for m, x in AC.items()}; s.oB, s.oC = {}, {}; o = 0
        for l, x in EB.items(): s.oB[l] = slice(o, o + x.shape[1]); o += x.shape[1]
        o = 0
        for m, x in EC.items(): s.oC[m] = slice(o, o + x.shape[1]); o += x.shape[1]
        MB, MC = np.concatenate(list(EB.values()), 1), np.concatenate(list(EC.values()), 1); s.nw, s.nq = MB.shape[1], MC.shape[1]; s.R0 = np.einsum('iw,jq->ijwq', MB, MC).reshape((dB,) * n + (dC,) * n + (-1,)).transpose(tuple(v for k in range(n) for v in (k, n + k)) + (2 * n,)).reshape((d,) * n + (-1,))
        for J, m in s.mult.items():
            H = s.W[J][J]; P = [H.T @ H[pos[permop(swap(n, k), d)[s.I[J]]]] for k in range(n - 1)]
            for l in AB:
                for mu in AC:
                    f, g = len(a0[l]), len(c0[mu]); C = sum(np.kron(np.kron(a, b), c) for a, b, c in zip(R[l], R[mu], P)); Z = eigh((C + C.T) / 2, subset_by_value=(n - 1 - 1e-6, n))[1]          # vectors that all swaps leave alone
                    if Z.shape[1]: z = np.einsum('a,c,acxk->xk', a0[l], c0[mu], Z.reshape(f, g, m, -1)); s.blocks.append((J, l, mu, Z.shape[1], np.linalg.pinv(z).T))          # one direction in S^l and one in S^mu determine everything, by symmetry
    def omega(s, U):
        y = s.R0.astype(complex); n = s.n
        for _ in range(n): y = np.tensordot(U.T, y, axes=(1, n - 1))
        Y = y.reshape(d ** n, -1); A = {J: np.empty((s.nw, s.nq, J + 1, m), complex) for J, m in s.mult.items()}
        for M, cols in s.W.items():
            y = Y[s.I[M]].T
            for J, c in cols.items(): A[J][:, :, (J - M) // 2] = (y @ c).reshape(s.nw, s.nq, -1)
        out = []
        for J, l, mu, k, Pi in s.blocks: P = A[J][s.oB[l], s.oC[mu]].reshape(-1, s.mult[J]) @ Pi; w = (P.conj().T @ P).real / (J + 1); out += [np.diag(w), np.sqrt(2) * w[np.triu_indices(k, 1)]]          # real part: complex conjugation leaves D alone
        return np.concatenate(out)
def haar(rng): q, r = np.linalg.qr(rng.normal(size=(d, d)) + 1j * rng.normal(size=(d, d))); return q * (np.diag(r) / abs(np.diag(r)))
def D(U):
    j = J2 / 2; m = np.arange(j, -j - 1, -1); Jp = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1); r = 0
    for X in ((Jp + Jp.T) / 2, (Jp - Jp.T) / 2j, np.diag(m)): Y = (U @ X @ U.conj().T).reshape(dB, dC, dB, dC); r += np.linalg.norm(np.einsum('iaib->ab', Y)) ** 2 + np.linalg.norm(np.einsum('aibi->ab', Y)) ** 2
    return r
def work(a): n, seed, N = a; s = Setup(n); rng = np.random.default_rng([n, seed]); L = [haar(rng) for _ in range(N)]; return np.array([s.omega(U) for U in L]), np.array([D(U) for U in L])
def solve(s, X, Dv):
    x0 = X.mean(0); _, sv, vt = np.linalg.svd(X - x0, full_matrices=False); r = int((sv > 1e-10 * sv[0]).sum()); assert r < len(X) - 1, 'too few samples'; B = vt[:r].T; T = (X - x0) @ B; c = np.linalg.lstsq(T, Dv - Dv.mean(), rcond=None)[0]; d0 = Dv.mean(); print('%d copies: %d samples, dimension %d (singular values %.0e and then %.0e), D is linear up to %.0e' % (s.n, len(X), r, sv[r - 1] / sv[0], sv[r] / sv[0], abs(T @ c + d0 - Dv).max()), flush=True); A0, A = [], []; o = 0
    for *_, k, _ in s.blocks:
        q = k * (k + 1) // 2; iu = np.triu_indices(k, 1); g = np.arange(k); P = np.concatenate([x0[None, o:o + q], B[o:o + q].T]); M = np.zeros((r + 1, k, k)); M[:, g, g] = P[:, :k]; M[:, iu[0], iu[1]] = M[:, iu[1], iu[0]] = P[:, k:] / np.sqrt(2); o += q; w, v = np.linalg.eigh(M[0]); v = v[:, w > 1e-9]; M = v.T @ M @ v; A0.append(M[0]); A.append(M[1:])
    t = np.zeros(r); mu = 3.; Rt = 2 * np.linalg.norm(T, axis=1).max(); best = -np.inf
    def value(t):
        v = c @ t
        for a0, a in zip(A0, A):
            try: v -= 2 * mu * np.log(np.diag(np.linalg.cholesky(a0 + np.tensordot(t, a, 1)))).sum()
            except np.linalg.LinAlgError: return np.inf
        return v
    while mu > 1e-9:
        for _ in range(40):
            g = c.copy(); H = np.zeros((r, r))
            for a0, a in zip(A0, A): Li = np.linalg.inv(np.linalg.cholesky(a0 + np.tensordot(t, a, 1))); W = Li @ a @ Li.T; g -= mu * np.einsum('kii->k', W); W = W.reshape(r, -1); H += mu * (W @ W.T)
            dt = -cho_solve(cho_factor(H + 1e-14 * np.trace(H) / r * np.eye(r)), g); dec = -g @ dt; st = 1.; f0 = value(t)
            while value(t + st * dt) > f0 - .1 * st * dec and st > 1e-9: st *= .5
            t = t + st * dt
            if dec < 1e-4 * mu or st < 1e-8: break
        S = [mu * np.linalg.inv(a0 + np.tensordot(t, a, 1)) for a0, a in zip(A0, A)]; rest = c - sum(np.einsum('kij,ij->k', a, q) for a, q in zip(A, S)); low = d0 - sum((a0 * q).sum() for a0, q in zip(A0, S)) - np.linalg.norm(rest) * Rt          # the other side: D(U) >= low for every U, because every omega(U) >= 0
        if low > best: best = low
        else: break
        mu *= .3
    print('   D >= %.6f for every U   (the relaxation itself lies at %.6f)' % (best, d0 + c @ t), flush=True); return best
if __name__ == '__main__':
    from multiprocessing import Pool
    n = int(sys.argv[1]); W = int(sys.argv[2]) if len(sys.argv) > 2 else 4; N = {2: 30, 3: 60, 4: 260, 5: 1300}[n]; t0 = time.time(); k = -(-N // W)
    with Pool(W) as P: L = P.map(work, [(n, i, k) for i in range(W)])
    X, Dv = np.concatenate([a for a, _ in L]), np.concatenate([b for _, b in L]); print('%.0f s' % (time.time() - t0)); solve(Setup(n), X, Dv); print('%.0f s' % (time.time() - t0))
