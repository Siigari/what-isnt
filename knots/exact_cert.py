"""Existence, proven with integers only. For a system D and a rational state x0 (entries k/2^q) close to a perfect knot:
F(x) = all coordinates of (reduced state - identity/dim) for the parts that have to be evenly mixed, in the matrix-unit coordinates of an independent set of conditions.
F(x0 + h) = F0 + J h + Q(h), |Q(h)| <= c |h|^2. Take a rational N x M matrix B close to a right inverse of J and look for y with F(x0 + B y) = 0.
T(y) = y - F(x0 + B y) = -F0 - (J B - 1) y - Q(B y) maps the ball |y| <= r into itself and contracts, if with  e >= |J B - 1|,  b >= |B|,  f >= |F0| (all Frobenius norms)
    f + e r + c b^2 r^2 <= r   and   e + 2 c b^2 r < 1.
Then an exact state exists. Every number that enters is an integer divided by a power of two; F0 and J B - 1 are computed exactly, the final comparison is done with fractions.
Independent set: E_S = operators s1 x s2 on each part S. Conditions on overlapping parts repeat each other, so each repeated one is used once: products of the traceless matrix units and diagonal differences."""
import sys, itertools, numpy as np
from fractions import Fraction as Q
from math import prod, isqrt
from lm import Knot
from symm import sets
def basis(n):                               # traceless Hermitian integer matrices: x-type, y-type, diagonal differences. (coefficient lists: row, column, re, im)
    B = []
    for i in range(n):
        for j in range(i + 1, n): B.append([(i, j, 1, 0), (j, i, 1, 0)]); B.append([(i, j, 0, -1), (j, i, 0, 1)])
    for k in range(n - 1): B.append([(k, k, 1, 0), (k + 1, k + 1, -1, 0)])
    return B
def rows(z_re, z_im, D):                    # for every independent operator O: the integer vectors Re(O z), Im(O z)
    ops = sorted({T for S in sets(D) for r in range(1, len(S) + 1) for T in itertools.combinations(sorted(S), r)}); out_r, out_i = [], []
    for T in ops:
        for combo in itertools.product(*[basis(D[t]) for t in T]):
            R = np.zeros(D, np.int64); I = np.zeros(D, np.int64)
            for terms in itertools.product(*combo):
                re, im = 1, 0; src = [slice(None)] * 4; dst = [slice(None)] * 4
                for t, (i, j, a, b) in zip(T, terms): re, im = re * a - im * b, re * b + im * a; dst[t] = i; src[t] = j
                x, y = z_re[tuple(src)], z_im[tuple(src)]; R[tuple(dst)] += re * x - im * y; I[tuple(dst)] += re * y + im * x
            out_r.append(R.ravel()); out_i.append(I.ravel())
    return np.array(out_r), np.array(out_i)
def exact_product(A, B):                    # integer matrix product without overflow: split B into high and low 15-bit halves, use int64 blocks that cannot overflow
    hi = B >> 15; lo = B - (hi << 15); ma, mh = int(np.abs(A).max()), int(max(np.abs(hi).max(), np.abs(lo).max())); assert ma * mh * A.shape[1] < 2 ** 62, 'would overflow'
    return (A @ hi), (A @ lo)               # value = first * 2^15 + second
def certify(D, qx=24, qb=30):
    z = np.load('z-%s.npy' % '-'.join(map(str, D))); z = z / np.linalg.norm(z); z, _ = Knot(D).solve(z, steps=8, tol=1e-32); X = 1 << qx; zr = np.rint(z.real * X).astype(np.int64); zi = np.rint(z.imag * X).astype(np.int64); n2 = int((zr ** 2 + zi ** 2).sum())
    Rr, Ri = rows(zr, zi, D); v = np.concatenate([zr.ravel(), zi.ravel()]); OZ = np.concatenate([Rr, Ri], 1)     # O z, scaled by 2^qx
    # conditions: <z|O|z> = 0 for all O in the set, and <z|z> = 1. derivative of <z|O|z> is 2 Re<h|O z>
    F0 = (OZ * v[None]).sum(1); F0n = n2 - X * X; J = np.vstack([2 * OZ, 2 * v[None]]); f_int = [int(t) for t in F0] + [int(F0n)]     # F scaled by 2^(2 qx), J by 2^qx
    Jf = J / X; G = Jf @ Jf.T; Bf = Jf.T @ np.linalg.inv(G); Bq = 1 << qb; B = np.rint(Bf * Bq).astype(np.int64); hi, lo = exact_product(J, B); M = J.shape[0]     # J B scaled by 2^(qx+qb)
    one = 1 << (qx + qb); err2 = 0
    H = hi.astype(object); L = lo.astype(object)
    for i in range(M):
        r = H[i] * (1 << 15) + L[i]; r[i] -= one; err2 += int((r * r).sum())
    b2 = int(sum(int(t) for t in (np.abs(B).astype(object) ** 2).sum(1))); f2 = sum(t * t for t in f_int)
    up = lambda num, den: Q(isqrt(num * (1 << 80) // den) + 1, 1 << 40)                                              # rational upper bound for the square root of num/den
    e, b, f = up(err2, one * one), up(b2, Bq * Bq), up(f2, X ** 4)
    # |Q(h)|: the k-th coordinate is <h|O_k|h>, and |Q(h)|^2 <= sum_k |O_k|^2 |h|^4 with the operator norms |O_k| = 1
    c2 = 1; ops = sorted({T for S in sets(D) for r in range(1, len(S) + 1) for T in itertools.combinations(sorted(S), r)})
    for T in ops: c2 += prod(D[t] ** 2 - 1 for t in T)                                                               # each O_k is a product of matrices of operator norm 1, so |<h|O_k|h>| <= |h|^2
    c = up(c2, 1); r = 2 * f; ok = f + e * r + c * b * b * r * r <= r and e + 2 * c * b * b * r < 1; return ok, M, J.shape[1], float(f), float(e), float(b), float(e + 2 * c * b * b * r)
if __name__ == '__main__':
    for a in sys.argv[1:]:
        D = tuple(int(x) for x in a); ok, M, N, f, e, b, k = certify(D); print(a, 'PROVEN' if ok else 'not decided', 'conditions', M, 'unknowns', N, '|F0| <= %.1e' % f, '|JB-1| <= %.1e' % e, '|B| <= %.0f' % b, 'contraction %.1e' % k, flush=True)
