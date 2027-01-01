"""2 x 2 x 3 x 5: every splitting of the spin 5/2 on C^2 x C^3 has D >= 3/10, and 3/10 is reached.   An exact proof with five copies.

     python five_copies.py [five_copies.json]          needs numpy; whole numbers and fractions only, about a minute

D(U) = sum_i |Tr_B J_i|^2 + |Tr_C J_i|^2 with J_i -> U J_i U^*, for a unitary U: spin 5/2 -> B x C = C^2 x C^3.   (An AME state on 2 x 2 x 3 x 5 would be a U with D(U) = 0.)

THE IDENTITY      D(U)  =  3/10  +  sum over J of  tr S_J w_J(U),        J = 3/2, 5/2, ..., 15/2,        S_J: positive definite matrices of rational numbers,

    w_J(U)[a, b] = sum over x and r of  <x| h^5 |y_a,r> <x| k^5 |y_b,r> / (|x|^2 binom(2J, r)),        h = U diag(binom(5, j))^(-1/2),  k = the complex conjugate of h.
So w_J(U) is positive semidefinite, tr S_J w_J(U) >= 0 and D(U) >= 3/10.  Here
    x     are the 2 x 3 vectors (singlet)(singlet)(e_i) in (C^2)^5 times (antisymmetric triple)(antisymmetric pair) in (C^3)^5, the C^3 part mixed by a few permutations (`places`),
    y_a   are combinations of products of (z_i - z_j)^e(i, j), i < j <= 5, of degree at most 5 in every z:  vectors of highest weight J in (spin 5/2)^5; z^j has length^2 1/binom(5, j),
    y_a,r = (J-)^r y_a / r!   with  J- z^j = (5 - j) z^(j + 1).
(The y_a were chosen such that <x| h^5 |y_a,r> = 0 at the splitting with the symmetry of a cube, where D = 3/10.  The proof does not use this.)

WHY FINITELY MANY POINTS ARE ENOUGH.   Both sides make sense for every invertible g in place of U: h = g diag(1/binom), k = g^(-T).  They are matrix elements of V^5 x V*^5 that do not
change under GL(2) x GL(3) on one side and under the spin group on the other, and they are even: g -> g^(-T) diag(binom), for unitary g the complex conjugation, changes nothing.
    (1) By Peter and Weyl there are exactly 1124 independent functions of this kind, even and odd ones together (characters of permutation groups, `count`).
    (2) At 593 points g with whole-number h and k the values of some even functions have rank 593, and those of some odd functions rank 531, modulo a prime, so also over the rational numbers.
        593 + 531 = 1124.  So there are exactly 593 independent even functions, and an even function that is zero at the 593 points is zero.
    (3) The identity holds at the 593 points, exactly.  So it holds everywhere.
The file has whole numbers M close to S (times 2^40, with powers of 2 for the lengths of the y_a).  S = M + a correction in as many entries as there are independent equations; the correction is
the exact solution of these equations.  All this is checked here.  The file was found with ordinary numbers; nothing depends on how.
"""
import itertools, json, math, sys, time
from fractions import Fraction as F
from functools import lru_cache
import numpy as np

n = 5; BIN = [1, 5, 10, 10, 5, 1]; TEN = [10, 2, 1, 1, 2, 10]; PAIRS = list(itertools.combinations(range(n), 2)); T0 = time.time()          # TEN = 10/binom(5, j)


def say(*a): print('%4.0f s ' % (time.time()-T0), *a, flush=True)


# ------------------------------------------------------------------------------------------ (1) how many functions there are
@lru_cache(None)
def parts(k, top=None):
    top = k if top is None else top; return ((),) if k == 0 else tuple((i,)+p for i in range(min(k, top), 0, -1) for p in parts(k-i, i))


def flip(p): return tuple(sum(x > i for x in p) for i in range(p[0])) if p else ()
def zee(mu): return math.prod(k**mu.count(k)*math.factorial(mu.count(k)) for k in set(mu))


@lru_cache(None)
def chi(l, mu):
    """characters of the permutation groups (Murnaghan and Nakayama)"""
    if not mu: return 1
    m = len(l); beta = [l[i]+m-1-i for i in range(m)]; s = 0
    for i, b in enumerate(beta):
        c = b-mu[0]
        if c >= 0 and c not in beta: new = sorted(beta[:i]+[c]+beta[i+1:], reverse=True); s += (-1)**sum(c < x < b for x in beta)*chi(tuple(x for x in (new[j]-m+1+j for j in range(m)) if x), mu[1:])
    return s


def whole(x): assert F(x).denominator == 1; return int(x)
@lru_cache(None)
def kron(a, b, c): return whole(sum(F(chi(a, u)*chi(b, u)*chi(c, u), zee(u)) for u in parts(sum(a))))
@lru_cache(None)
def skew(a, k, r): return whole(sum(F(chi(k, u)*chi(r, v)*chi(a, tuple(sorted(u+v, reverse=True))), zee(u)*zee(v)) for u in parts(sum(k)) for v in parts(sum(r))))


@lru_cache(None)
def spins(a):
    """{2J: how often the spin J occurs in the part a of (spin 5/2)^|a|}"""
    k = sum(a); w = {}
    for mu in parts(k):
        p = {0: F(chi(a, mu), zee(mu))}
        for r in mu:
            q = {}
            for e, c in p.items():
                for m in range(-5, 6, 2): q[e+r*m] = q.get(e+r*m, 0)+c
            p = q
        for e, c in p.items(): w[e] = w.get(e, 0)+c
    return {j: whole(w.get(j, 0)-w.get(j+2, 0)) for j in range(5*k+1) if w.get(j, 0) != w.get(j+2, 0)}


def same_L(a, b): return sum(kron(a, l, m)*kron(b, l, m) for l in parts(sum(a)) if len(l) <= 2 for m in parts(sum(a)) if len(m) <= 3)          # U(2) x U(3)
def same_R(a, b): return sum(c*spins(b).get(j, 0) for j, c in spins(a).items())          # spin group


def fixed(a, b, same):
    """vectors in the irreducible part [a; b] of V^k x V*^k (at most 6 rows together) that the group leaves alone; Koike: [a; b] = sum (-1)^|c| (a/c) x (b/c')*"""
    k = sum(a); return sum((-1)**j*skew(a, c, r)*skew(b, flip(c), t)*same(r, t) for j in range(k+1) for c in parts(j) for r in parts(k-j) if skew(a, c, r) for t in parts(k-j) if skew(b, flip(c), t))


def count(): return sum(fixed(a, b, same_L)*fixed(a, b, same_R) for k in range(n+1) for a in parts(k) for b in parts(k) if len(a)+len(b) <= 6)


# ------------------------------------------------------------------------------------------ the vectors x
def move(v, a, b, d):
    """sum over the five factors of |a><b| on (Z^d)^5"""
    t = v.reshape((d,)*n); o = np.zeros_like(t)
    for f in range(n): i = [slice(None)]*n; j = [slice(None)]*n; i[f] = a; j[f] = b; o[tuple(i)] += t[tuple(j)]
    return o.ravel()


def orthogonal(vs):
    out = []
    for v in vs:
        w = [F(int(x)) for x in v]
        for u in out:
            c = sum(a*b for a, b in zip(w, u) if b)/sum(b*b for b in u)
            if c: w = [a-c*b for a, b in zip(w, u)]
        if any(w): l = math.lcm(*[a.denominator for a in w]); w = [int(a*l) for a in w]; g = math.gcd(*w); out.append([a//g for a in w])
    return [np.array(o, dtype=np.int64) for o in out]


def irreducible(top, d):
    """orthogonal whole-number basis of the space that the lowering operators make from the vector top, and the squares of the lengths"""
    digits = np.array(np.unravel_index(np.arange(d**n), (d,)*n)); weight = lambda v: tuple(int((digits[:, np.nonzero(v)[0][0]] == a).sum()) for a in range(d)); level = {weight(top): [top]}; rows = []
    while level:
        new = {}
        for w in sorted(level, reverse=True):
            vs = orthogonal(level[w]); rows += vs
            for v in vs:
                for a in range(d-1):
                    u = move(v, a+1, a, d)
                    if u.any(): new.setdefault(weight(u), []).append(u)
        level = new
    X = np.array(rows); L = (X*X).sum(1); l = math.lcm(*map(int, L)); assert (X@X.T == np.diag(L)).all()          # orthogonal
    for a in range(d):
        for b in range(d): Y = np.array([move(v, a, b, d) for v in X]); assert (Y*l == ((Y@X.T)*(l//L))@X).all()          # gl(d) maps the space into itself
    return X, [int(x) for x in L]


def left(places):
    """for C = '221' (triple, pair) and C = '32' (pair, pair, one):  the vectors x as columns, and |x|^2"""
    A = np.array([0, 1, -1, 0]); e = np.array([1, 0]); E = np.array([1, 0, 0]); P = np.array([0, 1, 0, -1, 0, 0, 0, 0, 0]); T = np.zeros((3, 3, 3), int)
    for p, s in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1), ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)): T[p] = s
    B, nb = irreducible(np.kron(np.kron(A, A), e), 2); out = {}
    for m, v in (('221', np.kron(T.ravel(), P)), ('32', np.kron(np.kron(P, P), E))):
        C, nc = irreducible(sum(c*v[np.arange(3**n).reshape((3,)*n).transpose(p).ravel()] for c, p in places[m]), 3)
        x = np.einsum('wi,qj->wqij', B, C).reshape((len(B)*len(C),)+(2,)*n+(3,)*n).transpose((0,)+tuple(v for f in range(n) for v in (1+f, 1+n+f))).reshape(-1, 6**n); out[m] = (x.T, [s*t for s in nb for t in nc])
    assert out['221'][0].shape[1] == 6 and out['32'][0].shape[1] == 30; return out


# ------------------------------------------------------------------------------------------ the vectors y
def product(e):
    """coefficients of the product of (z_i - z_j)^e(i, j)"""
    c = {(0,)*n: 1}
    for (i, j), x in zip(PAIRS, e):
        new = {}
        for k, v in c.items():
            for s in range(x+1): q = list(k); q[i] += x-s; q[j] += s; new[tuple(q)] = new.get(tuple(q), 0)+v*(-1)**s*math.comb(x, s)
        c = new
    a = np.zeros((6,)*n, dtype=np.int64)
    for k, v in c.items(): a[k] = v
    return a.ravel()


def shift(v, up):
    """J+ z^j = j z^(j-1)  or  J- z^j = (5-j) z^(j+1), added over the five factors; v: columns of whole numbers"""
    assert abs(v).max(initial=0) < 2**55; t = v.reshape((6,)*n+(-1,)); o = np.zeros_like(t)
    for f in range(n):
        for j in range(6):
            i, c = (j-1, j) if up else (j+1, 5-j)
            if c: a = [slice(None)]*n; b = [slice(None)]*n; a[f] = i; b[f] = j; o[tuple(a)] += c*t[tuple(b)]
    return o.reshape(v.shape)


# ------------------------------------------------------------------------------------------ points
def points(number, limit=20):
    """whole-number matrices h, k with k^T h = diag(10/binom(5, j)), so h is 10 times the h of the text; a small random generator of its own, so that every machine makes the same ones"""
    state = [2235]

    def draw(m): state[0] = (state[0]*6364136223846793005+1442695040888963407) % 2**64; return (state[0] >> 33) % m
    out = []; div = [[x for x in range(1, e+1) if e % x == 0] for e in TEN]
    while len(out) < number:
        P = np.eye(6, dtype=np.int64); Q = np.eye(6, dtype=np.int64)
        for _ in range(11): i = draw(6); j = (i+1+draw(5)) % 6; c = 1-2*draw(2); P[i] += c*P[j]; Q[:, j] -= c*Q[:, i]
        E = [d[draw(len(d))] for d in div]; h = P*np.array(E); k = Q.T*np.array([s//e for s, e in zip(TEN, E)])
        if max(abs(h).sum(1).max(), abs(k).sum(1).max()) <= limit and np.count_nonzero(P) >= 14: assert (k.T@h == np.diag(TEN)).all(); out.append((h, k))
    return out


def D(h, k):
    """D at g = h diag(binom)/10, g^-1 = k^T:  sum_i tr (Tr_B A_i)^2 + tr (Tr_C A_i)^2 with A_i = g J_i g^-1, in the basis f_j = binom(5, j) z^j: J- f_j = (j+1) f_(j+1), J+ f_j = (6-j) f_(j-1)"""
    Z = np.diag([5-2*j for j in range(6)]); M = np.diag([j+1 for j in range(5)], -1); U = np.diag([5-j for j in range(5)], 1); A = [(h@np.diag(BIN)@J@k.T).reshape(2, 3, 2, 3) for J in (Z, U, M)]; t = 0
    for f in ('iaib->ab', 'aibi->ab'): z, u, m = [np.einsum(f, X) for X in A]; t += int(np.trace(z@z))+4*int(np.trace(u@m))          # 4 (Jz^2 + J+ J-) under the traces
    return F(t, 400)


# ------------------------------------------------------------------------------------------ the matrices w, modulo primes; ordinary numbers, but all of them whole and below 2^53
def primes(number, top=2**21):
    out = []; q = top
    while len(out) < number:
        q -= 1
        if q % 2 and all(q % d for d in range(3, int(q**.5)+1, 2)): out.append(q)
    return out


def small(x, p): return x-p*np.round(x/p)
def residues(M, p): return small((np.asarray(M) % p).astype(float), p)


class Family:
    def __init__(s, x, blocks, ps):
        """x = (X, |x|^2);  blocks: list of (2J, polynomials as columns)"""
        s.X, s.len = x; s.ps = ps; s.sizes = [Y.shape[1] for _, Y in blocks]; wt = np.array(np.unravel_index(np.arange(6**n), (6,)*n)).sum(0); s.idx = [np.nonzero(wt == t)[0] for t in range(5*n+1)]; s.L = []; pile = {}; s.x1 = int(abs(s.X).sum(0).max()); s.top = 0
        for q, (J, Y) in enumerate(blocks):
            t0 = (5*n-J)//2; assert 5*n-J == 2*t0 and not shift(Y, True).any() and not Y[wt != t0].any(); s.L.append(math.lcm(*s.len)*math.lcm(*[math.comb(J, r) for r in range(J+1)]))          # highest weight J
            for r in range(J+1): y = Y[s.idx[t0+r]]; pile.setdefault(t0+r, []).append((q, y, math.comb(J, r))); s.top = max(s.top, int(abs(y).max())); Y = shift(Y, False); assert not (Y % (r+1)).any(); Y = Y//(r+1)
        s.Y = {}
        for t, L in pile.items():
            o = np.cumsum([0]+[y.shape[1] for _, y, _ in L]); M = np.concatenate([y for _, y, _ in L], 1); s.Y[t] = ([residues(M, p) for p in ps], [(q, slice(o[i], o[i+1]), b) for i, (q, _, b) in enumerate(L)])
        s.inv = [residues([pow(x, -1, p) for x in s.len], p)[:, None] for p in ps]

    def push(s, h):
        """X^T h^5, exactly: no number that appears is as large as 2^53"""
        assert s.x1*int(abs(h).sum(1).max())**n < 2**53; y = s.X.astype(float); t = h.T.astype(float)
        for f in range(n): y = np.matmul(t, y.reshape(6**f, 6, -1)).reshape(6**n, -1)
        return y

    def values(s, a, b, i):
        """L w modulo the prime number i (L: common denominator of a block), from a = push(h), b = push(k)"""
        p = s.ps[i]; a, b = small(a, p), small(b, p); W = [np.zeros((z, z)) for z in s.sizes]
        for t, (Y, where) in s.Y.items():
            u = small(small(a[s.idx[t]].T@Y[i], p)*s.inv[i], p); v = small(b[s.idx[t]].T@Y[i], p)
            for q, c, bi in where: f = pow(bi, -1, p)*(s.L[q] % p) % p; W[q] = small(W[q]+small(u[:, c].T@v[:, c], p)*(f if 2*f < p else f-p), p)
        return W

    def bound(s, h, k): return 2*max(s.L)*len(s.len)*(5*n+1)*(s.x1*s.top)**2*(int(abs(h).sum(1).max())*int(abs(k).sum(1).max()))**n          # for all numbers in `flat`


def order(m): return [(i, i) for i in range(m)]+[(i, j) for i in range(m) for j in range(i+1, m)]


def flat(W, sign=1):
    """w[a, a] and w[a, b] + w[b, a] for a < b  (sign 1), or w[a, b] - w[b, a]  (sign -1)"""
    out = []
    for w in W: iu = np.triu_indices(len(w), 1); out += ([np.diag(w)] if sign == 1 else [])+[w[iu]+sign*w.T[iu]]
    return np.concatenate(out)


# ------------------------------------------------------------------------------------------ exact linear equations
def independent(M, p):
    """indices of rows of M that are independent modulo p"""
    A = (np.asarray(M).T % p).astype(np.int64); r = 0; out = []
    for c in range(A.shape[1]):
        nz = np.nonzero(A[r:, c])[0]
        if len(nz): i = r+nz[0]; A[[r, i]] = A[[i, r]]; A[r] = A[r]*pow(int(A[r, c]), -1, p) % p; A[r+1:] = (A[r+1:]-A[r+1:, c].copy()[:, None]*A[r]) % p; r += 1; out.append(c)
        if r == len(A): break
    return out


def solve(M, rhs):
    """whole numbers x and d > 0 with M x = d rhs: digits to the base p, then one common denominator; checked at the end"""
    N = len(M); p = 67108859; A = np.concatenate([(M % p).astype(np.int64), np.eye(N, dtype=np.int64)], 1)
    for c in range(N): i = c+np.nonzero(A[c:, c])[0][0]; A[[c, i]] = A[[i, c]]; A[c] = A[c]*pow(int(A[c, c]), -1, p) % p; f = A[:, c].copy(); f[c] = 0; A = (A-f[:, None]*A[c]) % p
    inv = A[:, N:]; sign = np.where(M < 0, -1, 1).astype(np.int64); Q = abs(M); limbs = []
    while Q.any(): limbs.append((Q % 2**26).astype(np.int64)*sign); Q = Q//2**26
    size = sum(math.log2(sum(int(x)**2 for x in row))/2 for row in M)+max(int(abs(x)) for x in rhs).bit_length(); steps = int(2*(size+50)/math.log2(p))+2; r = np.array(rhs, dtype=object); xs = []          # Hadamard
    for _ in range(steps): x = inv@(r % p).astype(np.int64) % p; xs.append(x.astype(object)); r = (r-sum((a@x).astype(object) << (26*j) for j, a in enumerate(limbs)))//p
    pw = p
    while len(xs) > 1: xs = [xs[i]+pw*xs[i+1] if i+1 < len(xs) else xs[i] for i in range(0, len(xs), 2)]; pw = pw*pw
    P = p**steps; x = xs[0] % P; d = 1; B = math.isqrt(P//2)
    for v in x:          # the common denominator, by continued fractions
        b = v*d % P
        if min(b, P-b) <= B: continue
        a, t0, t1 = P, 0, 1
        while b > B: q = a//b; a, b = b, a-q*b; t0, t1 = t1, t0-q*t1
        d *= abs(t1)
    x = x*d % P; x = np.where(2*x > P, x-P, x); assert d > 0 and (M@x == d*np.array(rhs, dtype=object)).all(); return x, d


def positive(S):
    """is this symmetric matrix of fractions positive definite?  elimination with fractions"""
    S = [list(map(F, r)) for r in S]; m = len(S)
    for c in range(m):
        if S[c][c] <= 0: return False
        for r in range(c+1, m):
            f = S[r][c]/S[c][c]
            if f: S[r] = [a-f*b for a, b in zip(S[r], S[c])]
    return True


# ------------------------------------------------------------------------------------------ the splitting with the symmetry of a cube
def cube():
    """its D, with numbers a + b sqrt(-431)"""
    class Q:
        def __init__(s, a, b=0): s.a, s.b = F(a), F(b)
        def __add__(s, o): o = o if isinstance(o, Q) else Q(o); return Q(s.a+o.a, s.b+o.b)
        def __mul__(s, o): o = o if isinstance(o, Q) else Q(o); return Q(s.a*o.a-431*s.b*o.b, s.a*o.b+s.b*o.a)
        __radd__, __rmul__ = __add__, __mul__
    # V = polynomials of degree 5 in x, y;  B = <x, y>;  C = <x^3 y, x y^3, x^4 - y^4>;  P7 projects on <x^5 - 5 x y^4, y^5 - 5 x^4 y>, P8 = 1 - P7;  g^-1 = (P7 + rho P8) times the multiplication B x C -> V
    zero = np.array([[F(0)]*6 for _ in range(6)], dtype=object); one = zero.copy(); mult = zero.copy(); P7 = zero.copy(); inv = zero.copy(); w = [F(1, b) for b in BIN]
    for i in range(6): one[i, i] = F(1)
    for i in range(2):
        for j, c in enumerate(({1: 1}, {3: 1}, {0: 1, 4: -1})):
            for e, v in c.items(): mult[i+e, 3*i+j] += v
    for v in ([1, 0, 0, 0, -5, 0], [0, -5, 0, 0, 0, 1]):
        for r in range(6):
            for c in range(6): P7[r, c] += F(v[r]*v[c])*w[c]/sum(a*a*b for a, b in zip(v, w))
    for r, c, s in ((0, 1, 1), (3, 2, 1), (1, 3, 1), (4, 4, 1), (2, 0, 1), (4, 0, 1), (0, 5, 1), (5, 5, -1)): inv[r, c] = F(s)
    P8 = one-P7; rho = Q(F(-11, 40), F(3, 40)); bar = Q(F(-11, 100), F(-3, 100)); assert (mult@inv == one).all() and (P7@P7 == P7).all() and ((rho*bar).a, (rho*bar).b) == (1, 0)          # |rho|^2 = 5/2 makes g unitary
    gi = (P7*Q(1)+P8*rho)@mult; g = inv@(P7*Q(1)+P8*bar); J = [zero.copy() for _ in range(3)]
    for j in range(6):
        J[0][j, j] = F(5-2*j, 2)
        if j: J[1][j-1, j] = F(j); J[2][j, j-1] = F(6-j)
    A = [(g@X@gi).reshape(2, 3, 2, 3) for X in J]; t = Q(0)
    for f in (lambda X: X[0, :, 0, :]+X[1, :, 1, :], lambda X: X[:, 0, :, 0]+X[:, 1, :, 1]+X[:, 2, :, 2]): z, u, m = [f(X) for X in A]; t = t+sum((z@z).diagonal(), Q(0))+sum((u@m).diagonal(), Q(0))
    assert t.b == 0; return t.a


# ------------------------------------------------------------------------------------------ the proof
def main(path='five_copies.json'):
    if not __debug__: raise SystemExit('The checks are assert statements: please run this without -O.')
    c = json.load(open(path)); total = count(); say('(1) independent functions, from characters:', total); assert total == 1124
    x = left(c['places']); poly = {int(J): np.array([product(e) for e in g]).T for J, g in c['graphs'].items()}; ps = primes(c['primes']); p0 = ps[0]; Y = [(b['2J'], np.array([sum(v*poly[b['2J']][:, i] for i, v in y) for y in b['y']]).T) for b in c['blocks']]
    fam = Family(x['221'], Y, ps); help_ = Family(x['32'], [(b['2J'], poly[b['2J']][:, b['graphs']]) for b in c['helpers']], ps[:1]); say('    matrices S_J of sizes', fam.sizes, 'with', sum(k*(k+1)//2 for k in fam.sizes), 'numbers; coefficients of the polynomials y_a up to', max(int(abs(y).max()) for _, y in Y))
    pts = points(593); g = np.random.default_rng(1); R = {}; low = {1: [], -1: []}; rows = []; mod = math.prod(ps); lift = [(mod//p)*pow(mod//p, -1, p) for p in ps]
    for h, k in pts:
        W = help_.values(help_.push(h), help_.push(k), 0)
        for sign in (1, -1): v = small(flat(W, sign), p0); R.setdefault(sign, g.integers(0, 1024, size=(len(v), 640)).astype(float)); low[sign].append(np.mod(v@R[sign], p0))          # 640 random combinations of the functions
        assert 2*fam.bound(h, k) < mod; a, b = fam.push(h), fam.push(k); v = sum(flat(fam.values(a, b, i)).astype(np.int64).astype(object)*l for i, l in enumerate(lift)) % mod; rows.append(np.where(2*v > mod, v-mod, v))
    r = [len(independent(low[s], p0)) for s in (1, -1)]; say('(2) rank of even functions at the 593 points: %d, of odd ones: %d, together %d' % (*r, sum(r))); assert r == [593, 531]
    # the equations:  sum over j of  w_j I[k, j] (M_j + x_j)  =  den (D - 3/10)  at the point k
    I = np.array(rows, dtype=object); w = []; M = []
    for b, L in zip(c['blocks'], fam.L): e = b['power']; w += [F(2)**(e[i]+e[j]-40)/(L*10**n) for i, j in order(len(e))]; M += [b['M'][j][i] for i, j in order(len(e))]
    den = math.lcm(400, *[v.denominator for v in w]); w = np.array([int(v*den) for v in w], dtype=object); rhs = np.array([int(den*(D(h, k)-F(3, 10))) for h, k in pts], dtype=object)-I@(w*np.array(M, dtype=object))
    piv = c['corrected']; A = I[:, piv]; gg = np.array([math.gcd(*col) for col in A.T.tolist()], dtype=object); A = A//gg; good = independent(A, p0); rest = sorted(set(range(593))-set(good)); assert len(good) == len(piv); z, d = solve(A[good], rhs[good])
    say('(3) %d equations solved exactly; common denominator with about %d digits' % (len(piv), d.bit_length()*.30103)); assert (A[rest]@z == d*rhs[rest]).all(); say('    the other %d equations hold, exactly' % len(rest))
    corr = [F(0)]*len(M)
    for j, v, q in zip(piv, z, gg): corr[j] = F((int(v) << 60)//int(d*w[j]*q), 2**60)          # rounded down, by less than 2^-60
    o = 0; room = F(c['room'])
    for b in c['blocks']:
        m = len(b['power']); S = [[F(0)]*m for _ in range(m)]
        for i, j in order(m): S[i][j] = S[j][i] = M[o]+corr[o]; o += 1
        for i in range(m): S[i][i] -= room*2**40          # much more than the rounding, which changes no eigenvalue by more than m/2^60
        assert room*2**40 > F(m, 2**59) and positive(S)
    say('    every S_J is positive definite: least eigenvalue above %.1e, largest entry %.0f, largest correction %.1e' % (room, max(map(abs, M))/2**40, max(map(abs, corr))/2**40)); t = cube(); assert t == F(3, 10)
    say('    D at the splitting with the symmetry of a cube:', t); say('PROVEN: D >= 3/10 for every splitting of the spin 5/2 on C^2 x C^3, and 3/10 is reached.')


if __name__ == '__main__': main(*sys.argv[1:])
