"""2 x 2 x 3 x 5 has no absolutely maximally entangled state (and so 2 x 2 x 3 x 7 hasn't either). Exact proof. Floating point only selects 116 independent equations and finds the two vectors; every step of the proof is then done in fractions. 2026-12-30
Setting. In such a state the first qubit turns B x C (qubit x qutrit, 6 levels) into one spin j = 5/2, and the three J_i vanish when traced over B and when traced over C.
Take three copies of the 6 levels. For a permutation p of S3 let p_B move only the B's, and let Y(p) be p_B averaged over all common rotations. Y(p) commutes with rotations, so on
total spin J it is a small matrix in the basis |(12)K, 3; J>. Facts used, true for every split B x C:
 F1  p_V Y(q) p_V^-1 = Y(p q p^-1), Y(p)^+ = Y(p^-1); Y(swap 12) is diagonal: u_K, the same for all J.
 F2  B has two levels: sum over S3 of sign(p) Y(p) = 0.
 F3  tracing out copy 3 of p_B s_C gives a permutation of two copies, times 2 if p fixes copy 3, times 3 if s does. (s_C = s_V s_B^-1)
 F4  the same trace with J_i put in on copy 3 is 0 if p or s fixes copy 3, because then J_i gets traced over B or over C alone.
 F5  the matrix [Y(g^-1 h)], g and h in S3, has no negative eigenvalue, for every J.
F1-F4 are linear. They leave one free number t. F5 then asks t >= a and t <= b with a > b."""
import sys, itertools
from fractions import Fraction as Q
from math import factorial as fac
import numpy as np, sympy as sp
from sympy.polys.matrices import DomainMatrix
j2, dB, dC = map(int, sys.argv[1:4]) if len(sys.argv) > 3 else (5, 2, 3)              # twice the spin, levels of B, levels of C
def D2(a, b, c): return Q(fac((a + b - c) // 2) * fac((a - b + c) // 2) * fac((-a + b + c) // 2), fac((a + b + c) // 2 + 1))   # triangle coefficient, squared; arguments are twice the spins
def tri(a, b, c): return abs(a - b) <= c <= a + b and (a + b + c) % 2 == 0
def core(a, b, c, d, e, f):                                                              # 6j symbol {a b c; d e f} without its four square roots
    if not (tri(a, b, c) and tri(a, e, f) and tri(d, b, f) and tri(d, e, c)): return Q(0)
    lo = max(a + b + c, a + e + f, d + b + f, d + e + c) // 2; hi = min(a + b + d + e, b + c + e + f, a + c + d + f) // 2
    return sum(Q((-1) ** t * fac(t + 1), fac(t - (a + b + c) // 2) * fac(t - (a + e + f) // 2) * fac(t - (d + b + f) // 2) * fac(t - (d + e + c) // 2) * fac((a + b + d + e) // 2 - t) * fac((b + c + e + f) // 2 - t) * fac((a + c + d + f) // 2 - t)) for t in range(lo, hi + 1))
Ks = list(range(0, 2 * j2 + 1, 2)); Js = {J: [K for K in Ks if tri(K, j2, J)] for J in range(j2 % 2, 3 * j2 + 1, 2)}; S3 = list(itertools.permutations(range(3))); mul = lambda p, q: tuple(p[q[i]] for i in range(3)); inv = lambda p: tuple(sorted(range(3), key=lambda i: p[i])); e, a, b = (0, 1, 2), (1, 0, 2), (0, 2, 1); c = mul(a, b)
f2 = {J: [(K + 1) * D2(j2, j2, K) * D2(K, j2, J) for K in L] for J, L in Js.items()}       # squared lengths of the basis vectors that make everything a fraction
mat = lambda n, f: [[f(i, k) for k in range(n)] for i in range(n)]
def mm(A, B): n = len(A); return mat(n, lambda i, k: sum((A[i][l] * B[l][k] for l in range(n)), Q(0)))
PV = {}
for J, L in Js.items():
    n = len(L); s12 = mat(n, lambda i, k: Q((-1) ** ((2 * j2 - L[i]) // 2)) if i == k else Q(0)); s23 = mat(n, lambda i, k: (-1) ** ((2 * j2 + L[i] + L[k]) // 2) * core(j2, j2, L[i], j2, J, L[k]) * f2[J][k]); one = mat(n, lambda i, k: Q(i == k))
    assert mm(s23, s23) == one and mm(mm(s12, s23), s12) == mm(mm(s23, s12), s23); PV[J] = {e: one, a: s12, b: s23, c: mm(s12, s23), inv(c): mm(s23, s12), mul(mul(a, b), a): mm(mm(s12, s23), s12)}
# unknowns: u_K, then the entries of Z_J = Y(c). A quantity is a list of polynomials {unknown: factor}, -1 = constant
num = {}; 
for K in Ks: num['u', K] = len(num)
for J, L in Js.items():
    for i in range(len(L)):
        for k in range(len(L)): num[J, i, k] = len(num)
def ad(p, q, w=Q(1)):
    r = dict(p)
    for k, v in q.items(): r[k] = r.get(k, Q(0)) + w * v
    return {k: v for k, v in r.items() if v}
def lm(A, M): n = len(A); R = mat(n, lambda i, k: {}); [R[i].__setitem__(k, ad(R[i][k], M[l][k], A[i][l])) for i in range(n) for k in range(n) for l in range(n) if A[i][l]]; return R
def rm(M, A): n = len(A); R = mat(n, lambda i, k: {}); [R[i].__setitem__(k, ad(R[i][k], M[i][l], A[l][k])) for i in range(n) for k in range(n) for l in range(n) if A[l][k]]; return R
Y = {}
for J, L in Js.items():
    n = len(L); P = PV[J]; Ya = mat(n, lambda i, k: {num['u', L[i]]: Q(1)} if i == k else {}); Z = mat(n, lambda i, k: {num[J, i, k]: Q(1)}); ZT = mat(n, lambda i, k: {num[J, k, i]: f2[J][k] / f2[J][i]}); con = lambda p, M: rm(lm(P[p], M), P[inv(p)])
    Y[J] = {e: mat(n, lambda i, k: {-1: Q(1)} if i == k else {}), a: Ya, b: con(c, Ya), mul(mul(a, b), a): con(b, Ya), c: Z, inv(c): ZT}
eqs = []; put = lambda p: eqs.append(p) if p else None
def same(A, B, w=Q(1)): [put(ad(x, y, -w)) for r, s in zip(A, B) for x, y in zip(r, s)]
for J in Js:
    P = PV[J]; con = lambda p, M: rm(lm(P[p], M), P[inv(p)]); same(con(c, Y[J][c]), Y[J][c]); same(con(a, Y[J][c]), Y[J][inv(c)])                                      # F1
    if dB == 2: n = len(Js[J]); [put({k: v for k, v in __import__('functools').reduce(lambda s, p: ad(s, Y[J][p][i][k], Q(1 if p in (e, c, inv(c)) else -1)), S3, {}).items()}) for i in range(n) for k in range(n)]   # F2
X = {(p, s): {J: lm(PV[J][s], Y[J][mul(inv(s), p)]) for J in Js} for p in S3 for s in S3}; red = lambda p: tuple(p[i] if p[i] != 2 else p[2] for i in range(2))
for (p, s), M in X.items():
    w = (dB if p[2] == 2 else 1) * (dC if s[2] == 2 else 1); same2 = red(p) == red(s); flip = red(s) != (0, 1)
    for K in Ks:                                                                       # F3: weight of the two-copy operator on K
        t = {}
        for J, L in Js.items():
            if K in L: i = L.index(K); t = ad(t, M[J][i][i], Q(J + 1))
        sg = Q((-1) ** ((2 * j2 - K) // 2)) if flip else Q(1); put(ad(t, {-1: Q(1)} if same2 else {num['u', K]: Q(1)}, -w * sg * (K + 1)))
    if p[2] == 2 or s[2] == 2:                                                         # F4: J_i on copy 3 is a vector, so K and K' differ by at most 1
        for K in Ks:
            for H in Ks:
                if not tri(K, H, 2): continue
                t = {}
                for J, L in Js.items():
                    if K in L and H in L: t = ad(t, M[J][L.index(H)][L.index(K)], (-1) ** ((J - j2 % 2) // 2) * (J + 1) * core(K, H, 2, j2, j2, J) * D2(H, j2, J))
                put(t)
n = len(num); rows = {tuple(sorted(q.items())) for q in eqs}; A = [[dict(r).get(k, Q(0)) for k in range(n)] + [-dict(r).get(-1, Q(0))] for r in rows]; A = [[v / max(map(abs, r)) for v in r] for r in A]
Af = np.array([[float(v) for v in r] for r in A]); Af /= np.linalg.norm(Af, axis=1)[:, None]; import scipy.linalg as sl; _, R, piv = sl.qr(Af.T, pivoting=True, mode='economic'); dg = np.abs(np.diag(R)); rk = int((dg > 1e-9 * dg[0]).sum()); pick = piv[:rk]
M = DomainMatrix([[sp.QQ(v.numerator, v.denominator) for v in A[i]] for i in pick], (rk, n + 1), sp.QQ); Rr, pv = M.rref(); print('rules', len(rows), 'independent', rk, 'unknowns', n)
if n in pv: print('CONTRADICTION already in the linear rules'); sys.exit()
Rd = Rr.to_Matrix() if n < 0 else Rr.to_list(); free = [k for k in range(n) if k not in pv]; q = lambda v: Q(int(v.numerator), int(v.denominator)); sol = {}                 # unknown = constant + sum over free ones
for r, k in enumerate(pv): sol[k] = {-1: q(Rd[r][n]), **{g: -q(Rd[r][g]) for g in free if Rd[r][g]}}
for g in free: sol[g] = {g: Q(1)}
def ev(p): r = {}; [r := ad(r, sol[k] if k >= 0 else {-1: Q(1)}, v) for k, v in p.items()]; return r
assert all(not ev(dict(r)) for r in rows); print('all rules hold exactly; free numbers left:', len(free))
if len(free) == 1:
    g = free[0]; name = {v: k for k, v in num.items()}[g]; print('the free number t is', name); from scipy.optimize import minimize_scalar
    for J, L in Js.items():
        m = len(L); full = {p: [[ev(x) for x in r] for r in Y[J][p]] for p in S3}; idx = [(p, i) for p in S3 for i in range(m)]; B = [[{k: v * f2[J][x[1]] for k, v in full[mul(inv(x[0]), y[0])][x[1]][y[1]].items()} for y in idx] for x in idx]; sc = np.array([float(f2[J][x[1]]) ** -.5 for x in idx]); C0 = np.array([[float(z.get(-1, 0)) for z in r] for r in B]) * np.outer(sc, sc); G0 = np.array([[float(z.get(g, 0)) for z in r] for r in B]) * np.outer(sc, sc)
        r = minimize_scalar(lambda t: -np.linalg.eigvalsh(C0 + t * G0)[0], bracket=(-5, 5), tol=1e-12); w, v = np.linalg.eigh(C0 + r.x * G0)
        if w[0] > -1e-7: continue
        lowv = v[:, w < w[0] + 1e-5]; h, k = np.linalg.eigh(lowv.T @ G0 @ lowv); up, dn = lowv @ k[:, -1], lowv @ k[:, 0]
        def exact(vec): z = [Q(round(x * s * 400 / np.abs(vec * sc).max())) for x, s in zip(vec, sc)]; r = {}; [r := ad(r, B[i][l], z[i] * z[l]) for i in range(len(z)) for l in range(len(z)) if z[i] and z[l]]; return z, r.get(-1, Q(0)), r.get(g, Q(0))
        z1, c1, g1 = exact(up); z2, c2, g2 = exact(dn); assert g1 > 0 > g2; lo, hi = -c1 / g1, -c2 / g2; print(f'total spin {J}/2: t has to be at least {float(lo):.6f} and at most {float(hi):.6f}'); print('exact: ', lo, '>', hi, lo > hi); print('PROVEN: impossible' if lo > hi else 'nothing decided')
        import json; json.dump(dict(spin=j2, B=dB, C=dC, J2=J, basis=[[list(p), L[i]] for p, i in idx], up=[int(x) for x in z1], down=[int(x) for x in z2], atleast=str(lo), atmost=str(hi), t=str(name)), open('proof_%d%d%d.json' % (j2, dB, dC), 'w'), indent=1)
