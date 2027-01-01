"""The upper edge of the window for odd R.  P = (1 x X + sum sigma_i x Y_i) / 2 is a projector of odd rank R on C^2 x C^S.   u^2 = r(2-r) - (1/S) sum tr Y_i^2.
Claim: sum tr Y_i^2 >= 1, and >= 3/2 if A is maximally mixed (tr Y_i = 0).  Here a search tries to get below, and both values are reached.     python window_top.py"""
import numpy as np; from scipy.optimize import minimize
sg = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
def parts(P, S): P = P.reshape(2, S, 2, S); return np.einsum('axay->xy', P), [np.einsum('ba,axby->xy', s, P) for s in sg]
def look(S, R, even, tries, rng):
    n = 2 * S; best = 9.
    def f(z, back=False):
        A = (z[:n * R] + 1j * z[n * R:]).reshape(n, R); G = np.linalg.inv(A.conj().T @ A); P = A @ G @ A.conj().T; X, Y = parts(P, S); v = sum(np.trace(y @ y).real for y in Y); m = sum(np.trace(y).real ** 2 for y in Y)
        D = sum(np.kron(s, 2 * y + even * 2 * mu * np.trace(y).real * np.eye(S)) for s, y in zip(sg, Y)); g = 2 * (np.eye(n) - P) @ D @ A @ G; w = v + even * mu * m
        return (v, m, P) if back else (w, np.concatenate([g.real.ravel(), g.imag.ravel()]))
    for _ in range(tries):
        z = rng.normal(size=2 * n * R)
        for mu in ((1., 30., 1e3, 1e5) if even else (0.,)): z = minimize(f, z, jac=True, method='L-BFGS-B', options=dict(maxiter=600)).x
        v, m, P = f(z, True)
        if not even or m < 1e-8: best = min(best, v)
    return best
if __name__ == '__main__':
    rng = np.random.default_rng(1); bad = 0; worst = [9., 9.]; form = 0
    for S in range(1, 9):                                                # the formula for u^2 and the two bounds on random projectors
        for R in range(1, 2 * S, 2):
            for _ in range(200): A = np.linalg.qr(rng.normal(size=(2 * S, R)) + 1j * rng.normal(size=(2 * S, R)))[0]; P = A @ A.conj().T; X, Y = parts(P, S); r = R / S; u2 = np.trace(X @ X).real / S - r * r; v = sum(np.trace(y @ y).real for y in Y); form = max(form, abs(u2 - (r * (2 - r) - v / S))); bad += v < 1 - 1e-9
    print('formula for u^2: %.0e, random projectors below 1: %d' % (form, bad)); ok = form < 1e-12 and not bad
    for S in (2, 3, 4):
        for R in range(1, 2 * S, 2): a, b = look(S, R, 0, 6, rng), look(S, R, 1, 6, rng); ok &= abs(a - 1) < 1e-4 and abs(b - 1.5) < 1e-3; print('S = %d, R = %d: lowest sum found %.6f (claim 1), with A maximally mixed %.6f (claim 1.5)' % (S, R, a, b), flush=True)
    print('all ok' if ok else 'BAD')
