"""Lucy's own test of 'Where the holes live', written without using their program.
1. three antisymmetric 5 x 5 matrices, evenly balanced on both sides: is it always the spin 2? (random starts, only the balancing is imposed)
2. the pack equation of the four states that exist, and of 2235: which eigenvalues are there, which one is needed
3. allowed sizes for two qubits: d = 2c +- t with t a divisor of 2c
4. the four states, checked from the definition"""
import numpy as np, itertools, math
r = np.random.default_rng(1231)
def balance(d, seed, steps=6000):
    q = np.random.default_rng(seed); A = q.normal(size=(3, d, d)) + 1j * q.normal(size=(3, d, d)); A = A - A.transpose(0, 2, 1); k = d / 4 - 1
    def root(M): w, U = np.linalg.eigh(M); return (U * w ** -.25) @ U.conj().T          # half a step, so that it does not jump
    for n in range(steps):
        S = np.einsum('mji,mjk->ik', A.conj(), A) / k; B = root(S); A = np.einsum('ji,mjk,kl->mil', B, A, B)          # stays antisymmetric
        G = np.einsum('mij,nij->mn', A.conj(), A) / (k * d / 3); A = np.einsum('mn,nij->mij', root(G).conj().T.conj(), A) if False else np.einsum('nm,nij->mij', root(G), A)
    S = np.einsum('mji,mjk->ik', A.conj(), A); G = np.einsum('mij,nij->mn', A.conj(), A); return A, abs(S - k * np.eye(d)).max() + abs(G - k * d / 3 * np.eye(3)).max()
def pack(A): d = A.shape[1]; return np.sort(np.linalg.eigvalsh(np.einsum('kji,mjl->kiml', A.conj(), A).transpose(2, 1, 0, 3).reshape(3 * d, 3 * d)) if False else np.linalg.eigvalsh(np.block([[(A[k].conj().T @ A[m]).T for m in range(3)] for k in range(3)])))
print('5 levels, twelve random starts:')
for s in range(12):
    A, e = balance(5, s); v = pack(A); want = np.sort([-1/8] * 3 + [1/12] * 7 + [5/24] * 5); print('  start %2d: balanced to %.0e, packs off by %.0e' % (s, e, abs(v - want).max()), ' needed 3/16, nearest there %.4f' % v[np.argmin(abs(v - 3/16))])
print('8 levels, three random starts (there the shadow may have freedom):')
for s in range(3): A, e = balance(8, s); v = pack(A); print('  balanced to %.0e, needed %.4f, how often there: %d' % (e, 0, (abs(v) < 1e-6).sum()))
def allowed(*s):
    for i, j in itertools.combinations(range(4), 2):
        o = [s[k] for k in range(4) if k not in (i, j)]; x, y, z = s[i] * s[j], *o; g = math.gcd
        if x <= y * z and y <= x * z and z <= x * y and x*x + y*y + z*z + g(x, g(y, z))**2 > x*y*z + g(x, y)**2 + g(x, z)**2 + g(y, z)**2: return False
    return True
bad = [(c, d) for c in range(2, 200) for d in range(c, 4 * c) if allowed(2, 2, c, d) != (d == 2 * c or (2 * c) % abs(d - 2 * c) == 0)]; print('two qubits, c to 199: allowed exactly when d is 2c plus or minus a divisor of 2c:', not bad, bad[:3])
print('and then the mirror 4c - d is at least c:', all(4 * c - d >= c for c in range(2, 200) for d in range(c, 4 * c) if allowed(2, 2, c, d)))
S = {(2,2,2,4): [(1/2, '0000 0111 1012 1103')], (2,2,3,4): [(1/6**.5, '1000 0021 1122 0103'), (1/12**.5, '0110 1111 0012 1013')], (2,2,3,6): [(1/12**.5, '0000 0011 0022 1110 1121 1102 0103 0114 0125 1013 1024 1005')], (2,2,3,8): [(1/8**.5, '0000 1023 0124 1107'), (1/12**.5, '0111 1112 0015 1016'), (1/24**.5, '1001 0022 1125 0106')]}
for D, t in S.items():
    p = np.zeros(D)
    for w, l in t:
        for q in l.split(): p[tuple(map(int, q))] = w
    worst = 0
    for n in range(5):
        for G in itertools.combinations(range(4), n):
            R = [i for i in range(4) if i not in G]; a = math.prod(D[i] for i in G); b = math.prod(D[i] for i in R)
            if a <= b: M = p.transpose(list(G) + R).reshape(a, b); worst = max(worst, abs(M @ M.T - np.eye(a) / a).max())
    print(D, 'perfect to %.0e' % worst)
