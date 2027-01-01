"""Even splittings of a spin, proven to exist with whole numbers only, however many equations there are.  numpy and scipy.  Written without the programs of the archive.

    python whole_numbers.py rows                     the 20 small pieces of "three rows" and 4 x 4 that have no tidy design (15 seconds)
    python whole_numbers.py rows 3,4,1 3,8,3 ...     b,c,k:  k copies of one spin on C^b x C^c  (N = bc/k levels), general complex V
    python whole_numbers.py qubits 5 40              2 x 2 x m x (2m-1) for m = 5 ... 40, V commutes with time reversal (45 minutes on two cores)

Unknown: V, from k copies of the spin to C^b x C^c.  Equations: V V+ = 1 and Tr_B V A V+ = Tr_C V A V+ = 0 for A = J_x, J_y, J_z divided by j (operator norm 1).
Contraction: F(y0 + h) = F0 + J h + Q(h), |Q(h)| <= co |h|^2.  With f >= |F0|, e >= |J B - 1|, w >= |B| and r = 2f:
    f + e r + co w^2 r^2 <= r   and   e + 2 co w^2 r < 1     give an exact zero within w r of y0.
co: the off-diagonal and diagonal entries of a matrix X are together no longer than its Frobenius norm, |H A H+| <= |H|^2, |Tr_C X| <= sqrt(c) |X|.
Why this is whole-number arithmetic: y0 is a multiple of 2^-44, B and the matrix J' that stands for J are multiples of 2^-30 (|J - J'| is bounded by the rounding, |J' B - 1| is exact).
J' B is computed with J' = 2^15 J1 + J0 and B = 2^15 B1 + B0.  All four products have whole entries far below 2^53, so the ordinary matrix product of floating point numbers makes no error at all.
F0 is computed with Python integers, the square roots in J_x, J_y as integers / 2^60.  Norms are rounded up by the factor 1.000001, which is far more than the sum of 10^8 squares can lose."""
import sys
import time
from math import isqrt, sqrt
import numpy as np
from scipy.linalg import blas, cho_factor, cho_solve

SMALL = [f"3,{n},1" for n in (3, 4, 5, 6, 7, 8, 10, 12, 14)]+[f"3,{N},3" for N in (4, 8, 10)]+["3,3,3", "3,4,4", "3,5,5", "3,4,2", "3,6,3", "4,4,1", "4,4,2", "4,4,4"]
UP = 1.000001
Q0, QJ, QA = 44, 30, 60


def spin_ints(N, k):
    """J_x, J_y, J_z over j as integers / 2^QA (error below 2^-QA in every entry); level l, copy u -> l k + u"""
    n = N*k; one = 1 << QA; out = []
    root = [isqrt(((l+1)*(N-1-l) << (2*QA))//((N-1)**2)) for l in range(N-1)]
    X = np.zeros((n, n), object); Yi = np.zeros((n, n), object); Z = np.zeros((n, n), object)
    X[:] = 0; Yi[:] = 0; Z[:] = 0
    for l in range(N):
        for u in range(k):
            a = l*k+u; Z[a, a] = (N-1-2*l)*one//(N-1)
            if l+1 < N: b = a+k; X[a, b] = X[b, a] = root[l]; Yi[a, b] = -root[l]; Yi[b, a] = root[l]
    zero = Z*0
    return [(X, zero), (zero, Yi), (Z, zero)]


class Problem:
    """equations are sums of entries: real or imaginary part of sum over (P, Q) of (V A V+)[P, Q]"""
    def __init__(s, b, c, k, real):
        s.b, s.c, s.k, s.real, s.n = b, c, k, real, b*c
        s.N = s.n//k; assert s.N*k == s.n and s.N >= 2
        E, A, P, Q, part, cst = [], [], [], [], [], []
        def eq(a, pairs, im, const=0.):
            for p, q in pairs: E.append(len(cst)); A.append(a); P.append(p); Q.append(q); part.append(im)
            cst.append(const)
        if real:                                                     # b = 2; V V+ = [[P, Q], [-conj Q, conj P]], V A V+ = [[P, Q], [conj Q, -conj P]]
            assert b == 2 and s.N % 2 == 0
            for x in range(c):
                eq(0, [(x, x)], 0, 1.)
                for y in range(x+1, c):
                    eq(0, [(x, y)], 0); eq(0, [(x, y)], 1); eq(0, [(x, c+y)], 0); eq(0, [(x, c+y)], 1)
            for a in (1, 2, 3):
                for x in range(c):
                    for y in range(x+1, c): eq(a, [(x, y)], 1)
                eq(a, [(x, x) for x in range(c)], 0)
                for im in (0, 1): eq(a, [(x, c+x) for x in range(c)], im)
            s.co = 2*sqrt(.5+3*(.25+c/2))*UP                          # |V(h)|^2 = 2 |h|^2
            s.free = np.array([l*k+u for l in range(s.N//2) for u in range(k)]); s.mirror = np.array([(s.N-1-l)*k+u for l in range(s.N//2) for u in range(k)])
            s.sg = np.array([(-1.)**l for l in range(s.N//2) for u in range(k)]); s.m = 2*s.n*c
        else:
            for x in range(s.n):
                eq(0, [(x, x)], 0, 1.)
                for y in range(x+1, s.n): eq(0, [(x, y)], 0); eq(0, [(x, y)], 1)
            for a in (1, 2, 3):
                for d, cell in ((b, lambda i, t: i*c+t), (c, lambda i, t: t*c+i)):
                    T = range(s.n//d)
                    for i in range(d):
                        if i < d-1: eq(a, [(cell(i, t), cell(i, t)) for t in T], 0)    # the last diagonal entry follows, because Tr V A V+ = 0
                        for l in range(i+1, d):
                            for im in (0, 1): eq(a, [(cell(i, t), cell(l, t)) for t in T], im)
            s.co = sqrt(1+3*(b+c))*UP; s.m = 2*s.n*s.n
        s.E, s.A, s.P, s.Q, s.part, s.cst = map(np.array, (E, A, P, Q, part, cst)); s.M = len(cst)
        s.ints = spin_ints(s.N, k); s.Af = [np.eye(s.n, dtype=complex)]+[(re.astype(float)+1j*im.astype(float))/2.**QA for re, im in s.ints]

    def V(s, y):
        n = s.n
        if not s.real: return (y[:n*n]+1j*y[n*n:]).reshape(n, n)
        c = s.c; w = (y[:n*c]+1j*y[n*c:]).reshape(n, c); V = np.zeros((n, n), complex); V[:, s.free] = w
        V[:, s.mirror] = np.concatenate([-w[c:].conj(), w[:c].conj()])*s.sg; return V

    def F(s, y):
        V = s.V(y); U = np.array([V @ A for A in s.Af]); X = np.array([u @ V.conj().T for u in U]); t = X[s.A, s.P, s.Q]
        f = np.zeros(s.M); np.add.at(f, s.E, np.where(s.part, t.imag, t.real)); return f-s.cst, U

    def J(s, U, block=256):
        """derivative; every entry is one entry of V A or a sum or difference of two"""
        n = s.n; out = np.empty((s.M, s.m)); start = np.searchsorted(s.E, np.arange(s.M+1))
        for lo in range(0, s.M, block):
            hi = min(s.M, lo+block); z = slice(start[lo], start[hi]); e, a, p, q, im = s.E[z]-lo, s.A[z], s.P[z], s.Q[z], s.part[z].astype(bool)
            X = np.zeros((hi-lo, n, n)); Y = np.zeros((hi-lo, n, n)); up, uq = U[a, p], U[a, q]
            X[e, p] += np.where(im[:, None], -uq.imag, uq.real); Y[e, p] += np.where(im[:, None], uq.real, uq.imag)
            X[e, q] += np.where(im[:, None], up.imag, up.real); Y[e, q] += np.where(im[:, None], -up.real, up.imag)
            if s.real:
                c, f, g, t = s.c, s.free, s.mirror, s.sg
                Xf = np.concatenate([X[:, :c][:, :, f]+t*X[:, c:][:, :, g], X[:, c:][:, :, f]-t*X[:, :c][:, :, g]], 1)
                Yf = np.concatenate([Y[:, :c][:, :, f]-t*Y[:, c:][:, :, g], Y[:, c:][:, :, f]+t*Y[:, :c][:, :, g]], 1); X, Y = Xf, Yf
            out[lo:hi, :s.m//2] = X.reshape(hi-lo, -1); out[lo:hi, s.m//2:] = Y.reshape(hi-lo, -1)
        return out

    def solve(s, seed, steps=150, y=None):
        if y is None: y = np.random.default_rng(seed).normal(size=s.m); y *= sqrt((s.c if s.real else s.n)/(y @ y))
        f, U = s.F(y); q = f @ f; J = s.J(U); lam = .1
        for _ in range(steps):
            G = blas.dsyrk(1., J.T, trans=1, lower=1); G[np.diag_indices(s.M)] += lam
            try: st = J.T @ cho_solve(cho_factor(G, lower=True, overwrite_a=True, check_finite=False), f, check_finite=False)
            except np.linalg.LinAlgError: lam *= 6; continue
            f2, U2 = s.F(y-st); q2 = f2 @ f2
            if q2 < q: y, f, q, lam = y-st, f2, q2, max(lam*.15, 1e-13); J = s.J(U2)
            else: lam *= 6
            if q < 1e-24 or lam > 1e6: break
        return y, q

    def prove(s, y):
        """whole numbers from here on"""
        n = s.n; yi = np.rint(y*2.**Q0); y0 = yi/2.**Q0                   # exact: |yi| < 2^53
        V = s.V(y0); re = np.array([[int(t) for t in r] for r in np.rint(V.real*2.**Q0)], object); im = np.array([[int(t) for t in r] for r in np.rint(V.imag*2.**Q0)], object)
        assert (V.real*2.**Q0 == np.rint(V.real*2.**Q0)).all()
        ident = np.zeros((n, n), object); ident[:] = 0; ident[np.diag_indices(n)] = 1 << QA; tot = [0]*s.M
        X = []
        for a, b in [(ident, ident*0)]+s.ints:                            # V A V+, scaled by 2^(2 Q0 + QA)
            ur, ui = re.dot(a)-im.dot(b), re.dot(b)+im.dot(a); X.append((ur.dot(re.T)+ui.dot(im.T), ui.dot(re.T)-ur.dot(im.T)))
        for e, a, p, q, part in zip(s.E, s.A, s.P, s.Q, s.part): tot[e] += X[a][part][p, q]
        sc = 1 << (2*Q0+QA); f2 = sum((t-int(c)*sc)**2 for t, c in zip(tot, s.cst))
        f = (isqrt(f2)+1)/sc*UP + 3*sqrt(s.b+s.c)*2*n*2.**-QA*2           # second term: the square roots are cut after 60 binary digits
        U = np.array([V @ A for A in s.Af]); one = 2.**QJ; U = np.rint(U.real*one)/one+1j*np.rint(U.imag*one)/one    # each part off by at most 2^-31 and a little
        J = s.J(U); dJ = 2*(2.**-QJ/2+1e-13)*sqrt(s.M*s.m)*UP
        G = blas.dsyrk(1., J.T, trans=1, lower=1)
        try: B = cho_solve(cho_factor(G, lower=True, overwrite_a=True), J).T
        except np.linalg.LinAlgError: return None, "the equations are dependent at this solution"
        del G
        if np.linalg.norm(B) > 1e4: return None, "the equations are almost dependent at this solution"
        Bi = np.rint(B*one); del B; w = float(np.linalg.norm(Bi))/one*UP; h = 2.**15
        B1 = np.rint(Bi/h); B0 = Bi-h*B1; del Bi; e2 = 0.; top = 0
        for lo in range(0, s.M, 512):
            Ji = J[lo:lo+512]*one; assert (Ji == np.rint(Ji)).all(); J1 = np.rint(Ji/h); J0 = Ji-h*J1
            assert max(abs(J1).max(), abs(J0).max())*max(abs(B1).max(), abs(B0).max())*s.m*4 < 2.**53, "would not be exact"
            a = (J1 @ B1).astype(np.int64); i = np.arange(len(a)); a[i, lo+i] -= 1 << (2*QJ-30); b = (J1 @ B0+J0 @ B1).astype(np.int64); c = (J0 @ B0).astype(np.int64)
            assert int(abs(a).max()) < 1 << 32 and int(abs(b).max()) < 1 << 46; T = (a << 30)+(b << 15)+c; top = max(top, int(abs(T).max())); e2 += float((T.astype(float)**2).sum())
        e = sqrt(e2)/4.**QJ*UP+dJ*w; r = 2*f; ct = e+2*s.co*w*w*r
        return f+e*r+s.co*w*w*r*r <= r and ct < 1, dict(f=f, e=e, w=w, ct=ct)


def run(name, b, c, k, real, start=None, seeds=60):
    t0 = time.time(); S = Problem(b, c, k, real)
    for seed in range(seeds):
        y, q = S.solve(seed, y=start) if seed == 0 and start is not None else S.solve(seed)
        if q > 1e-22: continue
        t1 = time.time(); ok, d = S.prove(y)
        if ok is None: print(f"   {name}, start {seed}: {d}", flush=True); continue
        break
    else: print(name, "no start worked, best", q, flush=True); return False
    print(f"{name}: {'PROVEN' if ok else 'not decided'}  equations {S.M}, unknowns {S.m}, start {seed}, |F0| <= {d['f']:.0e}, |JB-1| <= {d['e']:.0e}, |B| <= {d['w']:.0f}, contraction <= {d['ct']:.1e}  [{t1-t0:.0f} + {time.time()-t1:.0f} s]", flush=True)
    return ok


if __name__ == "__main__":
    what, args = sys.argv[1], sys.argv[2:]; bad = 0
    if what == "rows":
        for a in args or SMALL: b, c, k = map(int, a.split(",")); bad += not run(f"{b} x {c}, {k} x spin with {b*c//k} levels", b, c, k, False)
    elif what == "qubits":
        for m in range(int(args[0]), int(args[-1])+1): bad += not run(f"2 x 2 x {m} x {2*m-1}", 2, m, 1, True)
    sys.exit(bad)
