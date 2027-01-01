"""Checks of draft 5, written from its text and not from its programs.

    python checks.py c          Section 6: the numbers omega of Theorem 3 (c) as printed, 8 <= b <= 20 and b <= c <= 26, in fractions
    python checks.py qubits     Section 8: k copies of a spin on two qubits by hand, partial traces, and the states
    python checks.py gap        Theorem 5: blind search against (i) and (ii), and the states of (iii)
    python checks.py three      the numbers for 3 x 5 x 13
"""
import sys
from fractions import Fraction as F
from math import floor, log, sqrt

import numpy as np


# ---- Section 6
def omega(b, c, d):
    lam = F(2*d, c)
    if d % 2 == 0:
        x = [j*lam/4 for j in range(-1, c)]; fl = [floor(v) for v in x]; q = (lam/4).denominator
        Phi = [F(2*(q-1), q)-4*(x[j+1]-fl[j+1]) for j in range(c)]; m = [4*(fl[j+1]-fl[j]) for j in range(c)]
        return [[lam/b-Phi[j-1]/(b-1)]+[(m[j]-lam/b)/(b-1)]*(b-2)+[lam/b+Phi[j]/(b-1)] for j in range(c)]
    if lam.denominator == 1 and lam % 4 == 2: return [[lam/b]*b for _ in range(c)]
    h = 4*floor(lam/4)+2; phi = h-lam; assert abs(phi) < 2
    x = [(j*lam-phi/2)/4 for j in range(c)]; N, tie = [], []
    for j in range(c):
        n = floor(x[j]); r = x[j]-n; N.append(n+(r > F(1, 2))); tie.append(r == F(1, 2))
    for j in range(c):                                              # ties come in pairs j, c-1-j: round one of them up
        if tie[j] and c-1-j < j: N[j] += 1
    Phi = [4*(N[j]-x[j]) for j in range(c)]; C = -sum(Phi)/c
    if C: assert c % 2 and tie[(c-1)//2] and abs(C) == F(2, c)
    Phi = [v+C for v in Phi]; p = [None]*c; mid = lambda r, lo, hi: C/(b-2) if lo <= r <= hi else 0
    p[0] = [F(0)]+[phi*r/(b*(b-1))+mid(r, 1, b-2) for r in range(1, b)]+[F(0)]
    p[c-1] = [F(0)]+[-phi*(b-r)/(b*(b-1))+mid(r, 2, b-1) for r in range(1, b)]+[F(0)]
    s = sum(Phi[1:c-1]); y = [F(0)]+[-(p[0][r]+p[c-1][r]+s/(b-1))/(c-2) for r in range(1, b)]+[F(0)]; assert max(map(abs, y)) < F(3, b*(c-2))
    for j in range(1, c-1): p[j] = [F(0)]+[Phi[j]/(b-1)+y[r] for r in range(1, b)]+[F(0)]
    return [[lam/b+p[j][r]-p[j-1][r+1] for r in range(b)] for j in range(c)]


def section6():
    n = bad = 0
    for b in range(8, 21):
        for c in range(b, 27):
            for d in range(2*c, (b-4)*c//2+1):
                T = omega(b, c, d); n += 1; S = [sum(t) for t in T]
                ok = (all(0 <= v <= 1 for t in T for v in t) and all(sum(T[j][r] for j in range(c)) == F(2*d, b) for r in range(b))
                      and all(sum(T[(s-r) % c][r] for r in range(b)) == F(2*d, c) for s in range(c))
                      and all(s.denominator == 1 and s % 2 == 0 and s >= 4 and (s % 4 == 0 or len(set(t)) == 1) for s, t in zip(S, T)))
                bad += not ok
    print("Theorem 3 (c) as printed in draft 5:", n, "sizes, wrong:", bad); return not bad


# ---- Sections 8 and 10
SG = [np.array(m, complex) for m in ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])]


def spin(n):
    m = (n-1)/2-np.arange(n); up = np.diag([sqrt((n-1)/2*((n-1)/2+1)-m[i+1]*(m[i+1]+1)) for i in range(n-1)], 1).astype(complex)
    return [(up+up.conj().T)/2, (up-up.conj().T)/2j, np.diag(m).astype(complex)]


def two_qubits(n, k):
    c = k*n//2; J = [np.zeros((2*c, 2*c), complex) for _ in range(3)]; S = spin(n)
    def put(cells, ops):
        i = [r*c+s for r, s in cells]
        for a in range(3): J[a][np.ix_(i, i)] += ops[a]
    if n % 2:
        for t in range(k//2): put([(i % 2, t*n+i) for i in range(n)], S); put([((i+1) % 2, t*n+n-1-i) for i in range(n)], S)
    else:
        for t in range(k):
            u = 2*np.pi*(t+1)/k; w, x, y, z = np.eye(4)[t] if k == 4 else np.array([np.cos(u), np.sin(u), np.cos(2*u), np.sin(2*u)])/sqrt(2)
            O = np.array([[1-2*(y*y+z*z), 2*(x*y-z*w), 2*(x*z+y*w)], [2*(x*y+z*w), 1-2*(x*x+z*z), 2*(y*z-x*w)], [2*(x*z-y*w), 2*(y*z+x*w), 1-2*(x*x+y*y)]])
            put([(i % 2, t*n//2+min(i, n-1-i)) for i in range(n)], [sum(O[a, d]*S[d] for d in range(3)) for a in range(3)])
    return J, c


def ame(n, k):
    J, c = two_qubits(n, k); l, U = np.linalg.eigh(((n-1)/2*np.eye(4*c)-sum(np.kron(s, M) for s, M in zip(SG, J)))/n); V = U[:, l > .5]
    assert V.shape[1] == k*(n-1); return (V/sqrt(V.shape[1])).reshape(2, 2, c, -1)


def dev(x, keep):
    o = [i for i in range(x.ndim) if i not in keep]; m = x.transpose(list(keep)+o).reshape(int(np.prod([x.shape[i] for i in keep])), -1); r = m @ m.conj().T
    return sqrt(max(len(r)*np.vdot(r, r).real-1, 0))


PARTS = ((0,), (1,), (2,), (3,), (0, 1), (0, 2), (1, 2))


def section8():
    tr = st = 0; n_states = 0
    for n in range(2, 14):
        for k in ([2, 4] if n % 2 else range(4, 11)):
            J, c = two_qubits(n, k); assert abs(J[0]@J[1]-J[1]@J[0]-1j*J[2]).max() < 1e-9
            for M in J: m = M.reshape(2, c, 2, c); tr = max(tr, abs(np.einsum("abcb->ac", m)).max(), abs(np.einsum("abad->bd", m)).max())
            if c <= 24: x = ame(n, k); n_states += 1; st = max(st, *(dev(x, p) for p in PARTS))
    print("Section 8: partial traces of J at most %.0e; %d states, largest e of all seven parts %.0e" % (tr, n_states, st)); return tr < 1e-12 and st < 1e-6


def bounds(S, R):
    r = R/S; L = sorted({1-1/n for n in range(1, 300)} | {1.} | {1+1/n for n in range(1, 300)}); a, a2 = max(x for x in L if x <= r+1e-12), min(x for x in L if x >= r-1e-12)
    return sqrt(max((r-a)*(a2-r), 0))/(r+sqrt(a*a2)), log(a2/a)


def split(v, dims):
    N = int(np.prod(dims)); return (v[:N]+1j*v[N:]).reshape(dims)


def smooth(v, dims, kind, k, p, perfect=None, mu=0.):
    """smooth maximum (or sum, p = 1) over the last parties of e^2 (kind e) or of the spread (kind s); one party can be forced to be perfect"""
    x = split(v, dims); f, g = [], []; first = 1 if kind != "3" else 0
    for ax in range(first, 3):
        y = np.moveaxis(x, ax, 0); s = dims[ax]; M = y.reshape(s, -1); l, U = np.linalg.eigh(M @ M.conj().T); l = np.maximum(l, 1e-200)
        if kind == "e" or ax == perfect: T = l.sum(); q = (l*l).sum(); w = mu if ax == perfect else 1; f.append(w*max(s*q/T**2-1, 1e-14)); G = 4*w*s*(l/T**2-q/T**3)
        else: L = np.log(l); P = np.exp(k*(L-L.max())); Z = np.exp(-k*(L-L.min())); f.append((np.log(P.mean())+np.log(Z.mean()))/k+L.max()-L.min()); G = 2*(P/P.sum()-Z/Z.sum())/l
        g.append(np.moveaxis(((U*G) @ U.conj().T @ M).reshape(y.shape), 0, ax))
    idx = [i for i in range(len(f)) if i+first != perfect]; m = max(f[i] for i in idx); t = m*sum((f[i]/m)**p for i in idx)**(1/p); G = sum((f[i]/t)**(p-1)*g[i] for i in idx)
    if perfect is not None: t += f[perfect-first]; G = G+g[perfect-first]
    return t, np.concatenate([G.real.ravel(), G.imag.ravel()])


def values(v, dims):
    x = split(v, dims); out = []
    for ax in range(3): M = np.moveaxis(x, ax, 0).reshape(dims[ax], -1); l = np.linalg.eigvalsh(M @ M.conj().T); l = l/l.sum(); out.append((sqrt(max(len(l)*(l*l).sum()-1, 0)), l[-1]/l[0]))
    return out


def descend(v, dims, steps):
    from scipy.optimize import minimize
    for a in steps: v = minimize(smooth, v, (dims, *a), jac=True, method="L-BFGS-B", options=dict(maxiter=3000, maxfun=5000, ftol=1e-16, gtol=1e-12)).x; v = v/np.linalg.norm(v)
    return v


def gap():
    rng = np.random.default_rng(7); ok = True
    for S, R in [(3, 5), (5, 3), (5, 7), (5, 8), (7, 5), (7, 9), (7, 10), (8, 13), (9, 5), (9, 14), (10, 13), (12, 7)]:
        e, s = bounds(S, R); dims = (2, S, R); a = b = 9.
        for _ in range(10):
            z = values(descend(rng.normal(size=4*S*R), dims, [("e", 0, p) for p in (2, 8, 40, 200)]), dims); a = min(a, max(z[1][0], z[2][0]))
            z = values(descend(rng.normal(size=4*S*R), dims, [("s", k, 1) for k in (2, 8, 30, 120)]), dims); b = min(b, log(z[1][1])+log(z[2][1]))
        print("%d x %d: smallest max(e_B, e_C) found %.6f, bound %.6f; smallest sum of the spreads found %.5f, bound %.5f" % (S, R, a, e, b, s)); ok &= .99999*e <= a < 1.001*e and .9999*s <= b < 1.001*s
    for n in (2, 3, 4):
        x1, x2 = ame(n, 4), ame(n+1, 4); q1, q2 = 1-1/n, 1-1/(n+1); t = n/(2*n+1); p = t*sqrt(q1)/(t*sqrt(q1)+(1-t)*sqrt(q2)); c, d = x1.shape[2:]
        x = np.zeros((2, 2, c+x2.shape[2], d+x2.shape[3]), complex); x[:, :, :c, :d] = sqrt(p)*x1; x[:, :, c:, d:] = sqrt(1-p)*x2
        w = max(dev(x, q) for q in PARTS); f = 1/((2*n-1)*sqrt(n*(n+1))+(2*n+1)*sqrt(n*(n-1))); print("2x2x%dx%d: largest e of all parts %.8f, formula %.8f" % (*x.shape[2:], w, f)); ok &= abs(w-f) < 1e-9
    return ok


def three():
    rng = np.random.default_rng(3); dims = (3, 5, 13); want = {None: 1.01386, 0: 1.0198, 1: 1.0205, 2: 1.0225}; ok = True
    for q in want:
        best = 9.
        for _ in range(6): v = values(descend(rng.normal(size=390), dims, [("3", k, p, q, mu) for k, p, mu in ((10, 2, 10), (100, 6, 1e2), (1000, 30, 1e3), (6000, 100, 1e4), (20000, 300, 1e5))]), dims); best = min(best, max(v[i][1] for i in range(3) if i != q))
        print("3 x 5 x 13, perfect part: %s, smallest value of the largest ratio found %.5f, paper %s" % ({None: "none", 0: "A", 1: "B", 2: "C"}[q], best, want[q])); ok &= abs(best-want[q]) < 3e-4
    return ok


if __name__ == "__main__":
    ok = {"c": section6, "qubits": section8, "gap": gap, "three": three}[sys.argv[1]](); print("all ok" if ok else "BAD"); sys.exit(not ok)
