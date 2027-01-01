# Perfect knots of four things: take any part of it that is the smaller half, and it has nothing of its own.
# a x b x c x d; one pure state; every split S | rest with dim S <= dim rest must have rho_S = 1/dim S. 12-30
import sys, itertools, time, numpy as np
from math import prod
def splits(D):
    n = len(D); out = []; seen = set()
    for r in range(1, n // 2 + 1):
        for S in itertools.combinations(range(n), r):
            R = tuple(i for i in range(n) if i not in S); a, b = prod(D[i] for i in S), prod(D[i] for i in R)
            if a > b: S, R, a, b = R, S, b, a
            if (S, R) in seen or (R, S) in seen: continue
            seen.add((S, R)); out.append((S, R, a, b))
    return out
def shadow(D):                 # Rains' shadow inequalities with the purities a perfect knot would have; the smallest value (negative = impossible)
    n = len(D); P = {}; N = prod(D)
    for r in range(n + 1):
        for S in itertools.combinations(range(n), r): s = prod(D[i] for i in S); P[S] = 1 / min(s, N // s)
    return min(sum((-1) ** len(set(S) & set(T)) * p for S, p in P.items()) for r in range(n + 1) for T in itertools.combinations(range(n), r))
def project(psi, D, sp):       # put one split right: the nearest state whose smaller half is evenly mixed
    S, R, a, b = sp; M = np.transpose(psi, S + R).reshape(a, b); w, U = np.linalg.eigh(M @ M.conj().T); w = np.maximum(w, 1e-14); M = (U * (1 / np.sqrt(w))) @ U.conj().T @ M / np.sqrt(a)
    return np.transpose(M.reshape([D[i] for i in S + R]), np.argsort(S + R))
def miss(psi, D, sps):
    m = 0
    for S, R, a, b in sps: M = np.transpose(psi, S + R).reshape(a, b); r = M @ M.conj().T; m += float((np.abs(r - np.eye(a) / a) ** 2).sum()) * a
    return m
def hunt(D, tries, sweeps, rng, tol=1e-20):
    sps = splits(D); best = 9; hit = 0; keep = None
    for t in range(tries):
        psi = rng.normal(size=D) + 1j * rng.normal(size=D); psi /= np.linalg.norm(psi); last = 9
        for k in range(sweeps):
            for i in rng.permutation(len(sps)): psi = project(psi, D, sps[i])
            if k % 25 == 24:
                m = miss(psi, D, sps)
                if m < tol: hit += 1; keep = psi; break
                if k > 200 and m > last * 0.9995: break
                last = m
        m = miss(psi, D, sps)
        if m < best: best = m; keep = psi if keep is None or m < tol else keep
        if hit >= 2: break
    return best, hit, t + 1, keep
if __name__ == '__main__':
    lo, hi, part, parts = map(int, sys.argv[1:5]); rng = np.random.default_rng(100 + part); L = [D for D in itertools.combinations_with_replacement(range(2, hi + 1), 4) if D[3] >= lo and D[3] < D[0] * D[1] * D[2]]; L.sort(key=prod)
    for D in L[part::parts]:
        s = shadow(D); t0 = time.time()
        if s < -1e-9: print(*D, 'shadow %.4f' % s, 'IMPOSSIBLE', flush=True); continue
        b, h, t, psi = hunt(D, 24, 3000, rng); print(*D, 'shadow %.4f' % s, 'FOUND' if h else 'none', 'miss %.2e' % b, 'hits %d of %d' % (h, t), '%.1fs' % (time.time() - t0), flush=True)
