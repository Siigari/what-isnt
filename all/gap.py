"""Two qubits by hand, and Theorem 5 (no smallest gap).   python gap.py states     all explicit states and the formula        python gap.py search 0..3     blind search for states below the bound"""
import sys, numpy as np
from math import sqrt
SG = np.array([[[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])
def spin(n): m = (n - 1) / 2 - np.arange(n); up = np.diag(np.sqrt(np.arange(1, n) * (n - np.arange(1, n))), 1); return np.array([(up + up.T) / 2, (up - up.T) / 2j, np.diag(m)])
def quats(k): t = 2 * np.pi * np.arange(k) / k; return np.eye(4) if k == 4 else np.stack([np.cos(t), np.sin(t), np.cos(2 * t), np.sin(2 * t)], 1) / sqrt(2)
def rot(q): w, v = q[0], q[1:]; K = np.array([[0, -v[2], v[1]], [v[2], 0, -v[0]], [-v[1], v[0], 0]]); return (2 * w * w - 1) * np.eye(3) + 2 * np.outer(v, v) + 2 * w * K
def split(n, k):                                                         # J_1, J_2, J_3 of k copies of a spin with n levels on C^2 x C^(kn/2), by the rules in Section "Two qubits"
    c = k * n // 2; J = np.zeros((3, 2 * c, 2 * c), complex); j = spin(n); i = np.arange(n)
    if n % 2:
        assert k % 2 == 0
        for t in range(k):
            o = t // 2 * n; cell = (i % 2) * c + o + i if t % 2 == 0 else ((i + 1) % 2) * c + o + n - 1 - i; J[np.ix_(range(3), cell, cell)] = j
    else:
        assert k >= 4; O = [rot(q) for q in quats(k)]; assert abs(sum(O)).max() < 1e-12
        for t in range(k): cell = (i % 2) * c + t * n // 2 + np.minimum(i, n - 1 - i); J[np.ix_(range(3), cell, cell)] = np.einsum('ab,bxy->axy', O[t], j)
    x = J.reshape(3, 2, c, 2, c); m = max(abs(np.einsum('axayb->xyb' if 0 else 'zaxay->zxy', x)).max(), abs(np.einsum('zaxbx->zab', x)).max()); assert abs(J[0] @ J[1] - J[1] @ J[0] - 1j * J[2]).max() < 1e-9; return J, m
def lower(J, n):                                                         # projector onto total spin j - 1/2 of the qubit and the spin
    d = J.shape[1]; return ((n - 1) / 2 * np.eye(2 * d) - sum(np.kron(s, x) for s, x in zip(SG, J))) / n
def purify(P): l, u = np.linalg.eigh(P); return u[:, l > .5]
def e(M): M = M / np.linalg.norm(M); s = M.shape[0]; R = M @ M.conj().T; return sqrt(max(s * np.vdot(R, R).real - 1, 0))
def cuts(x):                                                             # x[a, b, c, d]: e of A, B, C, D, AB, AC, BC
    out = {}
    for name in ('A', 'B', 'C', 'D', 'AB', 'AC', 'BC'): ax = ['ABCD'.index(z) for z in name]; o = [i for i in range(4) if i not in ax]; out[name] = e(x.transpose(ax + o).reshape(int(np.prod([x.shape[i] for i in ax])), -1))
    return out
def ame(n, k): J, m = split(n, k); c = k * n // 2; V = purify(lower(J, n)); return V.reshape(2, 2, c, -1) / sqrt(V.shape[1]), m
def neighbors(r): L = sorted({1 - 1 / n for n in range(1, 400)} | {1 + 1 / n for n in range(1, 400)} | {1.}); return max(x for x in L if x <= r + 1e-12), min(x for x in L if x >= r - 1e-12)
def bound(S, R): r = R / S; a, b = neighbors(r); return sqrt(max((r - a) * (b - r), 0)) / (r + sqrt(a * b))
def block(n, up):                                                        # qubit x n levels x (n +- 1) levels, everything but one part maximally mixed
    if n == 1: return (np.eye(2)[:, None, :] if up else np.zeros((2, 1, 0)))
    J = spin(n); P = lower(J, n); P = np.eye(2 * n) - P if up else P; V = purify(P); return V.reshape(2, n, -1)
def three(S, R):                                                         # the state that attains the bound of (i)
    dl = abs(R - S)
    if dl == 0: return np.einsum('a,xy->axy', [1, 0], np.eye(S)), 0
    N, rho = divmod(S, dl); up = R > S; parts = [(N, dl - rho), (N + 1, rho)]; r = R / S; q = [(n + (1 if up else -1)) / n for n, _ in parts]; t = parts[0][0] * parts[0][1] / S; p = t * sqrt(q[0]) / (t * sqrt(q[0]) + (1 - t) * sqrt(q[1])) if rho else 1.
    x = np.zeros((2, S, R), complex); i = j = 0
    for (n, m), w in zip(parts, (p, 1 - p)):
        for _ in range(m): z = block(n, up); z = z / np.linalg.norm(z) * sqrt(w / m) if z.size else z; x[:, i:i + n, j:j + z.shape[2]] = z; i += n; j += z.shape[2]
    assert (i, j) == (S, R); return x, 1
def spreads(x): S, R = x.shape[1:]; a = np.linalg.svd(x.transpose(1, 0, 2).reshape(S, -1), compute_uv=False)[:S] ** 2; b = np.linalg.svd(x.transpose(2, 0, 1).reshape(R, -1), compute_uv=False)[:R] ** 2; return np.log(a[0] / a[-1]), np.log(b[0] / b[-1])
def f2(v, S, R, k):                                                       # smooth upper bound for the sum of the two spreads: (1/k) ln sum l^k + (1/k) ln sum l^-k
    n = 2 * S * R; x = (v[:n] + 1j * v[n:]).reshape(2, S, R); tot = 0; G = np.zeros_like(x)
    for ax, D in (((1, 0, 2), S), ((2, 0, 1), R)):
        M = x.transpose(ax).reshape(D, -1); l, U = np.linalg.eigh(M @ M.conj().T); l = np.maximum(l, 1e-300); L = np.log(l); p = np.exp(k * (L - L[-1])); q = np.exp(-k * (L - L[0])); tot += (L[-1] + np.log(p.sum()) / k) - (L[0] - np.log(q.sum()) / k) - 2 * np.log(D) / k; w = (p / p.sum() - q / q.sum()) / l; h = 2 * (U * w) @ U.conj().T @ M; G += h.reshape([x.shape[i] for i in ax]).transpose(np.argsort(ax))
    return tot, np.concatenate([G.real.ravel(), G.imag.ravel()])
def F(n): return 1 / ((2 * n - 1) * sqrt(n * (n + 1)) + (2 * n + 1) * sqrt(n * (n - 1)))
def f(x, S, R, p):
    n = 2 * S * R; z = (x[:n] + 1j * x[n:]).reshape(2, S, R); N = (abs(z) ** 2).sum(); XS = np.einsum('asr,atr->st', z, z.conj()); XR = np.einsum('asr,asq->rq', z, z.conj()); u, v = np.vdot(XS, XS).real, np.vdot(XR, XR).real; A = max(S * u / N ** 2 - 1, 0) + 1e-15; B = max(R * v / N ** 2 - 1, 0) + 1e-15; k = max(A, B); m = k * ((A / k) ** p + (B / k) ** p) ** (1 / p)
    g = (A / m) ** (p - 1) * 4 * S * (np.einsum('st,atr->asr', XS, z) / N ** 2 - z * u / N ** 3) + (B / m) ** (p - 1) * 4 * R * (np.einsum('asq,rq->asr', z, XR) / N ** 2 - z * v / N ** 3); return m, np.concatenate([g.real.ravel(), g.imag.ravel()])
if __name__ == '__main__':
    ok = True
    if sys.argv[1] == 'states':
        w = 0
        for n, ks in [(n, range(4, 9)) for n in range(2, 13, 2)] + [(n, (2, 4)) for n in range(3, 14, 2)]:
            for k in ks:
                x, m = ame(n, k); w = max([w, m] + list(cuts(x).values()) if k * n <= 40 else [w, m])
        print('two qubits: explicit splittings, partial traces and all seven parts of the states off by %.0e' % w); ok &= w < 1e-6
        w = 0
        for S in range(2, 15):
            for R in range((S + 1) // 2, 2 * S + 1): x, _ = three(S, R); a, b = e(x.transpose(1, 0, 2).reshape(S, -1)), e(x.transpose(2, 0, 1).reshape(R, -1)); w = max(w, abs(max(a, b) - bound(S, R)))
        print('(ii) the bound is attained for all S <= 14: off by %.0e' % w); ok &= w < 1e-6; w = 0
        for S in range(2, 15):
            for R in range((S + 1) // 2, 2 * S + 1): x, _ = three(S, R); u, v = neighbors(R / S); w = max(w, abs(sum(spreads(x)) - np.log(v / u)))
        print('(i) these states have the sum ln(a_/a): off by %.0e' % w); ok &= w < 1e-6
        for n in range(2, 9):
            (x, _), (y, _) = ame(n, 4), ame(n + 1, 4); a, b = 1 - 1 / n, 1 - 1 / (n + 1); t = n / (2 * n + 1); p = t * sqrt(a) / (t * sqrt(a) + (1 - t) * sqrt(b)); c1, d1, c2, d2 = x.shape[2], x.shape[3], y.shape[2], y.shape[3]; z = np.zeros((2, 2, c1 + c2, d1 + d2), complex); z[:, :, :c1, :d1] = sqrt(p) * x; z[:, :, c1:, d1:] = sqrt(1 - p) * y; q = cuts(z); g = abs(max(q.values()) - F(n)) < 1e-7 and abs(bound(2 * (c1 + c2), d1 + d2) - F(n)) < 1e-12 and (c1 + c2, d1 + d2) == (4 * n + 2, 8 * n - 4); ok &= g
            print('(iii) 2 x 2 x %d x %d: largest of the seven %.8f, formula %.8f, times n^2: %.4f %s' % (c1 + c2, d1 + d2, max(q.values()), F(n), F(n) * n * n, 'ok' if g else 'BAD'))
        print('limit of n^2 times the formula at n = 10^6: %.6f' % (F(10 ** 6) * 1e12))
        w = 0
        for n in range(2, 40):
            a, b = 1 - 1 / n, 1 - 1 / (n + 1); g = np.log(b / a); r = np.linspace(a, b, 200001); h = np.sqrt(np.clip((r - a) * (b - r), 0, None)); w = max(w, abs((h / (r + sqrt(a * b))).max() / np.sinh(g / 4) - 1), abs((h / r).max() / np.sinh(g / 2) - 1), abs(sqrt((sqrt(a * b) - a) * (b - sqrt(a * b))) / (2 * sqrt(a * b)) / np.sinh(g / 4) - 1))
        print('the quarter and the half: sinh(ln(a_/a)/4) and sinh(ln(a_/a)/2), relative error %.0e' % w); ok &= w < 1e-6
    else:
        from scipy.optimize import minimize
        rng = np.random.default_rng(0)
        for S, R in ([(5, 3), (4, 7), (7, 5)], [(5, 7), (8, 5), (3, 2)], [(5, 8), (7, 9)], [(7, 12), (5, 4)])[int(sys.argv[2])]:
            best = 9
            for _ in range(12):
                x = rng.normal(size=4 * S * R)
                for p in (2, 8, 40, 200): x = minimize(f, x, args=(S, R, p), jac=True, method='L-BFGS-B', options=dict(maxiter=1500, ftol=1e-15, gtol=1e-12)).x
                n = 2 * S * R; z = (x[:n] + 1j * x[n:]).reshape(2, S, R); best = min(best, max(e(z.transpose(1, 0, 2).reshape(S, -1)), e(z.transpose(2, 0, 1).reshape(R, -1))))
            g = bound(S, R) - 1e-6 <= best < bound(S, R) + 2e-3; ok &= g; print('2 x %d x %d   smallest found %.6f   formula %.6f   %s' % (S, R, best, bound(S, R), 'ok' if g else 'CHECK'), flush=True)
        for S, R in ([(5, 3), (4, 7)], [(5, 4), (7, 5), (3, 5)], [(5, 7), (5, 8)], [(7, 9), (4, 5)])[int(sys.argv[2])]:
            u, v = neighbors(R / S); D = np.log(v / u); best = 9
            for _ in range(10):
                x = rng.normal(size=4 * S * R)
                for k in (2, 6, 20, 60, 200): x = minimize(f2, x, args=(S, R, k), jac=True, method='L-BFGS-B', options=dict(maxiter=1200, ftol=1e-15, gtol=1e-11)).x
                n = 2 * S * R; best = min(best, sum(spreads((x[:n] + 1j * x[n:]).reshape(2, S, R))))
            h = D - 1e-9 <= best < D + 1e-3; ok &= h; print('2 x %d x %d   smallest sum of the two spreads found %.6f   ln(a_/a) %.6f   %s' % (S, R, best, D, 'ok' if h else 'CHECK'), flush=True)
    print('all ok' if ok else 'BAD'); sys.exit(not ok)
