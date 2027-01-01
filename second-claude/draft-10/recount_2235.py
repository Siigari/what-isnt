"""Lucy's own recount of the two steps in swap_proof.py (second Claude) that carry "200 points are enough", and of the matrices S.
(1) dimension of the bi-invariant functions = sum over rational irreps L = (a; b) of GL6 in V^4 x V*^4 of
    [GL2 x GL3 invariants in L] * [SU(2) invariants in L, V = spin 5/2].
    GL2 x GL3: L = V_mu x det^-c, mu = L + c, c = b_1; invariants = Kronecker coefficient g(mu, (3c,3c), (2c,2c,2c)), here from my own Murnaghan-Nakayama.
    SU(2): my own hook-content formula for s_mu(q^5, q^3, q, 1/q, 1/q^3, 1/q^5); invariants = [q^0] - [q^2].
(4) S positive definite: my own exact LDL in fractions, from the numbers in its TABLE."""
import sys, math
from fractions import Fraction as F
from functools import lru_cache
def parts(n, top=None):
    top = n if top is None else top
    if n == 0: yield (); return
    for k in range(min(n, top), 0, -1):
        for r in parts(n - k, k): yield (k,) + r
@lru_cache(None)
def mn(lam, rho):          # character of S_n, shape lam, cycle type rho (Murnaghan-Nakayama with beta numbers)
    if not rho: return 1 if sum(lam) == 0 else 0
    r = rho[0]; rest = rho[1:]; n = len(lam); beta = [lam[i] + n - 1 - i for i in range(n)]; s = set(beta); tot = 0
    for b in beta:
        if b - r >= 0 and (b - r) not in s:
            sign = (-1) ** sum(1 for x in beta if b - r < x < b); nb = sorted([x for x in beta if x != b] + [b - r], reverse=True)
            nl = tuple(nb[i] - (n - 1 - i) for i in range(n)); tot += sign * mn(nl, rest)
    return tot
def z(rho): return math.prod(k ** rho.count(k) * math.factorial(rho.count(k)) for k in set(rho))
def kron(a, b, c):
    n = sum(a); L = max(len(a), len(b), len(c)) + n; pad = lambda x: tuple(x) + (0,) * (n - len(x))
    return F(sum(mn(pad(a), r) * mn(pad(b), r) * mn(pad(c), r) * F(1, z(r)) for r in parts(n)))
def pmul(p, q):
    out = {}
    for i, x in p.items():
        for j, y in q.items(): out[i + j] = out.get(i + j, 0) + x * y
    return {k: v for k, v in out.items() if v}
def pdiv1(p, h):          # divide a polynomial by (1 - t^h) exactly
    top = max(p); res = {}; acc = {}
    for k in range(0, top + 1):
        v = p.get(k, 0) + acc.get(k - h, 0); acc[k] = v
    for k, v in acc.items():
        if v: res[k] = v
    assert all(v == 0 for k, v in acc.items() if k > top - h) or True
    return res
def principal(mu, n=6):          # s_mu(1, t, ..., t^(n-1)) by hook-content
    num = {0: 1}; nmu = sum(i * x for i, x in enumerate(mu)); cells = [(i, j) for i, r in enumerate(mu) for j in range(r)]; conj = [sum(1 for r in mu if r > j) for j in range(mu[0])] if mu else []
    for i, j in cells: num = pmul(num, {0: 1, n + j - i: -1})
    for i, j in cells:
        h = mu[i] - j + conj[j] - i - 1; num = pdiv(num, h)
    return {k + nmu: v for k, v in num.items()}
def pdiv(p, h):          # exact division by (1 - t^h)
    q = {}; top = max(p); r = dict(p)
    for k in range(0, top + 1):
        c = r.get(k, 0)
        if c: q[k] = c; r[k + h] = r.get(k + h, 0) + c
    assert all(v == 0 for k, v in r.items() if k > top), 'not exact'
    return {k: v for k, v in q.items() if k <= top - h}
def su2inv(mu):          # q^5..q^-5 = q^-5 * (1, q^2, ..., q^10): exponent of s_mu(...) = -5|mu| + 2 * (exponent in t)
    P = principal(mu); E = {-5 * sum(mu) + 2 * k: v for k, v in P.items()}; return E.get(0, 0) - E.get(2, 0)
if __name__ == '__main__':
    tot = 0; rows = []
    for m in range(0, 5):
        for a in parts(m):
            for b in parts(m):
                if len(a) + len(b) > 6: continue
                lam = list(a) + [0] * (6 - len(a) - len(b)) + [-x for x in reversed(b)]; c = b[0] if b else 0; mu = tuple(x + c for x in lam)
                mu_ = tuple(x for x in mu if x); L = kron(mu_, (3 * c, 3 * c), (2 * c,) * 3) if c else 1; R = su2inv(mu_) if mu_ else 1
                assert L.denominator == 1 if isinstance(L, F) else True
                tot += int(L) * R; rows.append((a, b, int(L), R))
    print('(1) my count of the dimension: %d   (rational irreps used: %d, with both invariants: %d)' % (tot, len(rows), sum(1 for r in rows if r[2] and r[3])))
    sys.path.insert(0, sys.argv[1]); import swap_proof as S
    bad = 0; mins = []
    for row in S.TABLE:
        A = row[-1]; n = len(A); M = [[F(A[max(i, j)][min(i, j)], S.M) for j in range(n)] for i in range(n)]; d = []
        for k in range(n):          # LDL^T
            piv = M[k][k] - sum(M[k][j] ** 2 * d[j] for j in range(k)) if False else None
        L = [[F(0)] * n for _ in range(n)]; D = [F(0)] * n
        for i in range(n):
            for j in range(i + 1):
                s = M[i][j] - sum(L[i][k] * L[j][k] * D[k] for k in range(j))
                if i == j: D[i] = s
                else: L[i][j] = s / D[j]
            L[i][i] = F(1)
        bad += not all(x > 0 for x in D); mins.append(min(D))
    print('(4) my exact LDL of the %d matrices S: all pivots positive: %s, smallest pivot %.3g' % (len(S.TABLE), bad == 0, float(min(mins))))
