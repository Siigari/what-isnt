"""2 x 2 x 3 x 5: every splitting of the spin 5/2 on C^2 x C^3 has D >= 3/10, and 3/10 is reached.   The short proof.

      python swap_proof.py          plain Python, no libraries, no other file; whole numbers and fractions only; a few seconds

V = C^6 carries the spin 5/2.  For a unitary U: V -> B x C = C^2 x C^3 (a "splitting") let

      D(U) = sum_i |Tr_B A_i|^2 + |Tr_C A_i|^2,     A_i = U J_i U*,  i = x, y, z.

An AME state on 2 x 2 x 3 x 5 would be a U with D(U) = 0.

ONE OPERATOR.   R = (U x U)* F_B (U x U) on V x V, where F_B exchanges the two factors B.   R* = R.

ITS PARTS.   V x V is the sum of the spins 0, 1, ..., 5.  For spins j <= k and J = k-j, ..., k+j let T_0, ..., T_2J be the operators
from spin k to spin j that the spin group moves among themselves like the vectors of a spin J.  With a sign e let

      G_q = tr W_q R,     W_q = T_q  if j = k  (then e = (-1)^J),     W_q = T_q + e (-1)^q (T_(2J-q))*  if j < k.

Always (W_q)* = e (-1)^q W_(2J-q).  So the complex conjugate of G_q is e (-1)^q G_(2J-q).

THE IDENTITY.   TABLE has 12 pairs (J, e).  For each of them it gives some H_a, short combinations of such G (for J = 0 minus
constants), and a positive definite matrix S of rational numbers.  With

      w(a, b) = sum over q of  conj(H_a,q) H_b,q / binom(2J, q)

we have for every U            D(U) = 3/10 + sum over the 12 pairs of  sum over a, b of  S[a][b] w(a, b).

Each of the 12 sums is a sum of squares, so it is at least 0, and D(U) >= 3/10.

WHY IT IS ENOUGH TO CHECK THE IDENTITY AT 200 POINTS.   With e (-1)^q H_a,2J-q in place of conj(H_a,q) both sides make sense for
every invertible g in place of U, with g^-1 in place of U*.  They are matrix elements of V^4 x V*^4 that do not change under
g -> (a x b) g c with a in GL(2), b in GL(3) and c in the spin group.
      (1) The functions of this kind form a space of dimension 199  (Peter and Weyl; counted with characters of permutation groups).
      (2) At the 200 points used here the values of the products w(a, b), for all possible G, have rank 199.  So a function of this
          kind that is 0 at these points is 0 everywhere.  (The points are matrices g such that g and g^-1 have whole numbers.)
      (3) The identity holds at these points, exactly.
      (4) The matrices S are positive definite.
      (5) The splitting with the symmetry of a cube is unitary and has D = 3/10.

The table was found with ordinary numbers and then made exact.  The proof does not depend on how.
"""
import math, time
from fractions import Fraction as F
from functools import lru_cache

BOUND = F(3, 10)
POINTS = 200
M = 1014536628          # TABLE has the numbers M S[a][b], a >= b
# (J, e,  the G in use as (j, k, factor),  the H_a as combinations of these (None: the H_a are these),  constants to subtract from the G,  M S)
TABLE = [
    (0, +1, [(0, 0, '2'), (1, 1, '5'), (3, 3, '1/2'), (4, 4, '1')], None, ['181/250', '3933/1750', '863/125', '4833/1750'],
     [[63596358], [28777182, 237972224], [-246209004, 1099339416, 8175440160], [-7918386, 60651612, -218081808, 805149184]]),
    (1, -1, [(1, 1, '2'), (3, 3, '1/2'), (4, 4, '1/2')], None, None,
     [[270204522], [119476917, 328764744], [-14008512, -132097329, 195161169]]),
    (2, +1, [(0, 2, '2'), (1, 1, '5'), (1, 3, '1'), (2, 4, '1/10'), (3, 3, '1/5'), (3, 5, '1/20'), (4, 4, '1/10')], None, None,
     [[833069139], [-33642714, 235890312], [11327526, -165221748, 503866872], [665046123, -30006690, -35791080, 686318480],
      [190438920, 68025762, -153944910, 155221550, 942466200], [9962190, -54957924, 179063100, 161585690, -280462350, 389967900],
      [654171420, 36300348, -78345720, 538218960, -164270100, -42417480, 876682500]]),
    (2, -1, [(0, 2, '2'), (1, 3, '1'), (2, 4, '1/10'), (3, 5, '1/20')], None, None,
     [[84577773], [93082716, 432224424], [40465320, -52765020, 234644500], [9209046, 191028600, 109637360, 344553300]]),
    (3, -1, [(1, 3, '1/2'), (2, 4, '1/20'), (3, 3, '1/5'), (4, 4, '1/20'), (5, 5, '1/20')], None, None,
     [[1197643482], [-249802182, 468572412], [-207962937, 124651590, 708521310], [-73428600, -227881500, -195794200, 880453000],
      [430351488, -167569080, -248346945, 276339000, 644036400]]),
    (3, +1, [(1, 3, '1/2'), (2, 4, '1/50'), (3, 5, '1/50')], None, None,
     [[651897234], [-232762473, 2615056150], [165813480, 50713425, 311419500]]),
    (4, +1, [(1, 3, '1'), (2, 2, '1'), (2, 4, '1/50'), (3, 3, '1/5'), (3, 5, '1/100'), (4, 4, '1/20'), (5, 5, '1/50')],
     [[0, 2, 1, -3, 2, 2, 1], [0, 0, -4, -3, -1, -2, 2], [0, 3, -1, 4, 1, 4, 1], [0, -3, -2, 1, -4, 2, 5], [0, 0, 3, 2, 3, -6, 2],
      [-9, 1, 2, 1, -5, 2, -2]], None,
     [[168275934], [-3064503, 77921656], [-24417387, 15545719, 27652860], [57431715, -17666900, -6541211, 28209244],
      [61813086, 9963583, 2017663, 21916261, 44854918], [13020084, 7330792, 929016, 1965268, 9962068, 6460860]]),
    (4, -1, [(0, 4, '1/10'), (1, 3, '1'), (1, 5, '1/50'), (2, 4, '1/50'), (3, 5, '1/100')],
     [[-1, 1, 1, -4, 0], [-2, -7, 2, -3, 0], [7, 3, 3, -1, 0], [0, 2, -7, 0, -7]], None,
     [[46896500], [-3907498, 6916308], [-13280218, 3751594, 14813960], [-2819448, 1180484, 1842340, 9095680]]),
    (5, -1, [(3, 3, '1/2'), (3, 5, '1/100'), (4, 4, '1/10'), (5, 5, '1/50')], None, None,
     [[777868875], [-69313475, 93813125], [-182645414, -84064400, 1126303710], [200316025, 175930125, -243234250, 564536875]]),
    (5, +1, [(1, 5, '1/100'), (2, 4, '1/50'), (3, 5, '1/200')], None, None,
     [[3331309100], [-270200, 1450876000], [1421435400, 329319900, 779247000]]),
    (6, +1, [(1, 5, '1/50'), (2, 4, '1/20'), (3, 3, '2'), (3, 5, '1/200'), (4, 4, '1/10'), (5, 5, '1/20')],
     [[1, -1, -3, 2, 0, 0], [1, -3, 0, -3, 1, 0], [0, -3, 2, 0, -4, -2], [-1, 3, -4, -2, -2, 4], [-4, 1, -4, -3, 0, -2]], None,
     [[36719760], [10546954, 11990176], [29663282, -5745564, 90668072], [12119008, -5278394, 41098134, 20109760],
      [-2689566, 686576, -17896604, -7013314, 7757376]]),
    (6, -1, [(1, 5, '1/50'), (2, 4, '1/20'), (3, 5, '1/200')], [[-1, 1, -2], [-9, 7, 7]], None, [[110796840], [-221760, 887040]]),
]
BIN = [1, 5, 10, 10, 5, 1]          # basis f_0, ..., f_5 of V:  |f_a|^2 = binom(5, a),  J- f_a = (a+1) f_(a+1),  J+ f_a = (6-a) f_(a-1)


# ------------------------------------------------------------------------------ V x V as a sum of spins, and the operators W_q
def times(v, c): return {k: c*x for k, x in v.items() if c*x}


def primitive(c):
    """the same direction in whole numbers without a common factor"""
    l = math.lcm(*[F(x).denominator for x in c]); c = [int(x*l) for x in c]; g = math.gcd(*c); return [x//g for x in c]


def move(v, up):
    """J+ or J- on a vector {(a, b): coefficient of f_a x f_b}"""
    o = {}
    for (a, b), x in v.items():
        for c, d, y in ((a-1, b, 6-a), (a, b-1, 6-b)) if up else ((a+1, b, a+1), (a, b+1, b+1)):
            if 0 <= c <= 5 and 0 <= d <= 5: o[c, d] = o.get((c, d), 0)+x*y
    return times(o, 1)


def coupled():
    """orthogonal basis e[j, r] of V x V:  J- e[j, r] = (r+1) e[j, r+1],  J+ e[j, r] = (2j-r+1) e[j, r-1];   L[j, r] = |e[j, r]|^2"""
    e = {}
    for j in range(6):
        c = [F(1)]          # highest weight:  J+ kills the sum of c_a f_a x f_(5-j-a)
        for a in range(5-j): c.append(-c[-1]*F(1+j+a, 5-a))
        v = {(a, 5-j-a): x for a, x in enumerate(primitive(c))}
        for r in range(2*j+1): e[j, r] = v; v = {k: x//(r+1) for k, x in move(v, False).items()}
    inner = lambda u, v: sum(x*v.get(k, 0)*BIN[k[0]]*BIN[k[1]] for k, x in u.items())
    for (j, r), v in e.items():
        assert move(v, False) == times(e.get((j, r+1), {}), r+1) and move(v, True) == times(e.get((j, r-1), {}), 2*j-r+1)
        assert all(inner(u, v) == 0 for k, u in e.items() if k != (j, r))
    return e, {k: inner(v, v) for k, v in e.items()}


def bracket(W, up):
    """[J+, W] or [J-, W] for W = {((j, r), (k, s)): x}, the sum of  x |e[j, r]> (dual of e[k, s])"""
    o = {}
    for ((j, r), (k, s)), x in W.items():
        for t, u, y in ((r-1, s, 2*j-r+1), (r, s+1, s-2*k)) if up else ((r+1, s, r+1), (r, s-1, -s)):
            if 0 <= t <= 2*j and 0 <= u <= 2*k: o[(j, t), (k, u)] = o.get(((j, t), (k, u)), 0)+x*y
    return times(o, 1)


def adjoint(W, L): return {(b, a): F(x)*L[a]/L[b] for (a, b), x in W.items()}


def family(j, k, J, e, L):
    """W_0, ..., W_2J, with all rules checked"""
    t = [F(1)]; s = J+k-j          # T_0 = sum of t_r |e[j, r]> (dual of e[k, s+r]) has weight J and commutes with J+;   T_q = [J-, T_(q-1)]/q
    while s+len(t) <= 2*k: r = len(t)-1; t.append(t[-1]*F(2*k-s-r, 2*j-r))
    T = [{((j, r), (k, s+r)): x for r, x in enumerate(primitive(t))}]
    for q in range(1, 2*J+1): T.append(times(bracket(T[-1], False), F(1, q)))
    W = T if j == k else [{**T[q], **times(adjoint(T[2*J-q], L), e*(-1)**q)} for q in range(2*J+1)]
    for q in range(2*J+1):
        assert bracket(W[q], False) == times(W[q+1] if q < 2*J else {}, q+1)          # moved like the vectors of a spin J
        assert bracket(W[q], True) == times(W[q-1] if q else {}, 2*J-q+1)
        assert adjoint(W[q], L) == times(W[2*J-q], e*(-1)**q)
    return W


# ------------------------------------------------------------------------------ values at a point g, h = g^-1
# 6 x 6 matrices as lists of rows; the basis vector number 3 b + c of B x C is b x c
def mul(A, B): return [[sum(x*y for x, y in zip(a, b)) for b in zip(*B)] for a in A]
def is_one(A): return A == [[int(a == b) for b in range(6)] for a in range(6)]


def swap(g, h, e):
    """the numbers <e[k, s] | R e[j, r]> for R = (g x g)^-1 F_B (g x g) = sum over x, y of  X_xy x X_yx,   X_xy = g^-1 (|x><y| x 1) g"""
    X = [[mul([row[3*x:3*x+3] for row in h], g[3*y:3*y+3]) for y in range(2)] for x in range(2)]; o = {}
    for (j, r), v in e.items():
        w = [[0]*6 for _ in range(6)]          # R e[j, r]
        for x, y in ((0, 0), (0, 1), (1, 0), (1, 1)):
            for (c, d), z in v.items():
                p = [row[c]*z for row in X[x][y]]; q = [row[d] for row in X[y][x]]
                for a in range(6):
                    for b in range(6): w[a][b] += p[a]*q[b]
        for (k, s), u in e.items():
            if (j-k) % 2 == 0: o[(j, r), (k, s)] = sum(z*BIN[a]*BIN[b]*w[a][b] for (a, b), z in u.items())
    return o


def matrix(f): return [[f(a, b) for b in range(6)] for a in range(6)]


SPIN = [matrix(lambda a, b: F(5-2*a, 2)*(a == b)), matrix(lambda a, b: (6-b)*(a == b-1)), matrix(lambda a, b: (b+1)*(a == b+1))]          # Jz, J+, J-


def D(g, h):
    """sum_i tr (Tr_B A_i)^2 + tr (Tr_C A_i)^2,   A_i = g J_i g^-1;     tr X^2 + tr Y^2 = tr (X+iY)(X-iY)"""
    A = [mul(mul(g, J), h) for J in SPIN]; t = 0
    over_B = lambda X: [[X[c][d]+X[3+c][3+d] for d in range(3)] for c in range(3)]
    over_C = lambda X: [[sum(X[3*a+c][3*b+c] for c in range(3)) for b in range(2)] for a in range(2)]
    for trace in (over_B, over_C): z, plus, minus = map(trace, A); t += sum(P[i][i] for P in (mul(z, z), mul(plus, minus)) for i in range(len(z)))
    return t


def points(number):
    """whole-number matrices g with whole-number g^-1, from a small random generator of its own, so that every machine makes the same ones"""
    state = [2235]; out = []

    def draw(m): state[0] = (state[0]*6364136223846793005+1442695040888963407) % 2**64; return (state[0] >> 33) % m
    while len(out) < number:
        g = matrix(lambda a, b: int(a == b)); h = matrix(lambda a, b: int(a == b))
        for _ in range(8):
            i = draw(6); j = (i+1+draw(5)) % 6; c = 1-2*draw(2); g[i] = [x+c*y for x, y in zip(g[i], g[j])]
            for row in h: row[j] -= c*row[i]
        if sum(x != 0 for row in g for x in row) >= 12: assert is_one(mul(g, h)); out.append((g, h))
    return out


# ------------------------------------------------------------------------------ (1) how many functions there are
@lru_cache(None)
def parts(n, top=None):
    top = n if top is None else top; return ((),) if n == 0 else tuple((i,)+p for i in range(min(n, top), 0, -1) for p in parts(n-i, i))


def flip(p): return tuple(sum(x > i for x in p) for i in range(p[0])) if p else ()
def size(mu): return math.prod(k**mu.count(k)*math.factorial(mu.count(k)) for k in set(mu))          # n!/size permutations have the type mu
def whole(x): assert F(x).denominator == 1; return int(x)


@lru_cache(None)
def chi(l, mu):
    """characters of the permutation groups (Murnaghan and Nakayama)"""
    if not mu: return 1
    m = len(l); beta = [l[i]+m-1-i for i in range(m)]; s = 0
    for i, b in enumerate(beta):
        c = b-mu[0]
        if c >= 0 and c not in beta:
            new = sorted(beta[:i]+[c]+beta[i+1:], reverse=True); new = tuple(x for x in (new[i]-m+1+i for i in range(m)) if x)
            s += (-1)**sum(c < x < b for x in beta)*chi(new, mu[1:])
    return s


@lru_cache(None)
def kronecker(a, b, c): return whole(sum(F(chi(a, u)*chi(b, u)*chi(c, u), size(u)) for u in parts(sum(a))))


@lru_cache(None)
def littlewood(a, b, c):
    both = lambda u, v: tuple(sorted(u+v, reverse=True))
    return whole(sum(F(chi(b, u)*chi(c, v)*chi(a, both(u, v)), size(u)*size(v)) for u in parts(sum(b)) for v in parts(sum(c))))


@lru_cache(None)
def spins(a):
    """{2J: how often the spin J occurs in the part a of V^|a|}"""
    n = sum(a); w = {}
    for mu in parts(n):
        p = {0: F(chi(a, mu), size(mu))}
        for r in mu:
            q = {}
            for x, c in p.items():
                for m in range(-5, 6, 2): q[x+r*m] = q.get(x+r*m, 0)+c
            p = q
        for x, c in p.items(): w[x] = w.get(x, 0)+c
    return {j: whole(w.get(j, 0)-w.get(j+2, 0)) for j in range(5*n+1) if w.get(j, 0) != w.get(j+2, 0)}


def left(a, b):
    """dimension of the space of maps from part a to part b that commute with GL(2) x GL(3)"""
    return sum(kronecker(a, l, m)*kronecker(b, l, m) for l in parts(sum(a)) if len(l) <= 2 for m in parts(sum(a)) if len(m) <= 3)


def right(a, b): return sum(c*spins(b).get(j, 0) for j, c in spins(a).items())          # the same for the spin group


def fixed(a, b, same):
    """dimension of what a group leaves alone in the irreducible part [a; b] of V^n x V*^n.
    Koike: [a; b] = sum over c of (-1)^|c| (a/c) x (b/c')*   if a and b have at most 6 rows together"""
    n = sum(a); return sum((-1)**i*littlewood(a, c, r)*littlewood(b, flip(c), s)*same(r, s)
                           for i in range(n+1) for c in parts(i) for r in parts(n-i) for s in parts(n-i))


def dimension(n): return sum(fixed(a, b, left)*fixed(a, b, right) for m in range(n+1) for a in parts(m) for b in parts(m) if len(a)+len(b) <= 6)


# ------------------------------------------------------------------------------ (2) rank modulo a prime number, (4) positive definite
def rank(rows, p):
    done = []
    for v in rows:
        for c, u in done:
            if v[c]: f = v[c]; v = [(x-f*y) % p for x, y in zip(v, u)]
        c = next((i for i, x in enumerate(v) if x), None)
        if c is not None: f = pow(v[c], -1, p); done.append((c, [x*f % p for x in v]))
    return len(done)


def positive(S):
    S = [list(map(F, r)) for r in S]
    for c in range(len(S)):
        if S[c][c] <= 0: return False
        for r in range(c+1, len(S)): f = S[r][c]/S[c][c]; S[r] = [x-f*y for x, y in zip(S[r], S[c])]
    return True


# ------------------------------------------------------------------------------ (5) the splitting with the symmetry of a cube
class Q:
    """numbers a + b sqrt(-431)"""
    def __init__(s, a, b=0): s.a, s.b = F(a), F(b)
    def __add__(s, o): o = o if isinstance(o, Q) else Q(o); return Q(s.a+o.a, s.b+o.b)
    def __mul__(s, o): o = o if isinstance(o, Q) else Q(o); return Q(s.a*o.a-431*s.b*o.b, s.a*o.b+s.b*o.a)
    def __eq__(s, o): o = o if isinstance(o, Q) else Q(o); return (s.a, s.b) == (o.a, o.b)
    def bar(s): return Q(s.a, -s.b)
    __radd__, __rmul__ = __add__, __mul__


def cube():
    """V = polynomials of degree 5 in x, y with f_a = binom(5, a) x^(5-a) y^a;    B = <x, y>;    C = <x^3 y, x y^3, x^4 - y^4>.
    The rotations of a cube split V into  P = <x^5 - 5 x y^4, y^5 - 5 x^4 y>  and the rest.
    g^-1 (b x c) = the product b c, with its part outside of P multiplied by rho"""
    rho = Q(F(-11, 40), F(3, 40)); product = matrix(lambda a, b: 0); proj = matrix(lambda a, b: F(0))
    for b in range(2):
        for c, poly in enumerate(({1: 1}, {3: 1}, {0: 1, 4: -1})):
            for a, x in poly.items(): product[b+a][3*b+c] = F(x, BIN[b+a])
    for v in ({0: 1, 4: -5}, {5: 1, 1: -5}):
        f = {a: F(x, BIN[a]) for a, x in v.items()}; n = sum(x*x*BIN[a] for a, x in f.items())
        for a in f:
            for b in f: proj[a][b] += f[a]*f[b]*BIN[b]/n
    assert mul(proj, proj) == proj; h = mul(matrix(lambda a, b: Q(proj[a][b])+rho*((a == b)-proj[a][b])), product)
    gram = matrix(lambda u, v: sum((h[a][u].bar()*h[a][v]*BIN[a] for a in range(6)), Q(0)))          # inner products of the vectors g^-1 (b x c)
    assert gram == matrix(lambda u, v: gram[0][0]*(1, 1, 8)[u % 3]*(u == v))          # so g is unitary, with |x^4 - y^4|^2 = 8 |x^3 y|^2 = 8 |x y^3|^2 in C
    g = matrix(lambda u, a: h[a][u].bar()*(BIN[a]/gram[u][u].a)); assert is_one(mul(g, h)); return D(g, h)


# ------------------------------------------------------------------------------ the proof
def main():
    if not __debug__: raise SystemExit('The checks are assert statements: please run this without -O.')
    t0 = time.time(); say = lambda *a: print('%4.0f s ' % (time.time()-t0), *a, flush=True)
    n = dimension(4); say('(1) dimension of the space of functions, from characters:', n)
    e, L = coupled(); G = {}; p = 2**61-1; columns = []; right_side = []; pts = points(POINTS)
    for j in range(6):
        for k in range(j, 6, 2):          # R commutes with the exchange of the two V, so spins j, k with j - k odd give nothing
            for J in range(k-j, k+j+1):
                for s in (1, -1) if j < k else ((-1)**J,):
                    W = [{a: F(x)/L[a[1]] for a, x in w.items()} for w in family(j, k, J, s, L)]; den = math.lcm(*[x.denominator for w in W for x in w.values()])
                    G[j, k, J, s] = (den, [[(a, int(x*den)) for a, x in w.items()] for w in W])          # whole numbers
    for g, h in pts:
        r = swap(g, h, e); v = {key: [sum(x*r[a] for a, x in w) for w in W] for key, (_, W) in G.items()}; col = []; total = BOUND
        for J in range(11):
            keys = [key for key in v if key[2] == J]; b = [math.comb(2*J, q) for q in range(2*J+1)]; l = math.lcm(*b)
            col += [sum((-1)**q*l//b[q]*v[x][2*J-q]*v[y][q] for q in range(2*J+1)) % p for i, x in enumerate(keys) for y in keys[i:]]
        for J, s, use, comb, const, S in TABLE:
            H = [[F(f)*(F(x, G[j, k, J, s][0])-(F(const[i]) if const else 0)) for x in v[j, k, J, s]] for i, (j, k, f) in enumerate(use)]
            if comb: H = [[sum(c*H[i][q] for i, c in enumerate(row) if c) for q in range(2*J+1)] for row in comb]
            for a in range(len(S)):
                for b in range(a+1):
                    w = s*sum((-1)**q*H[a][2*J-q]*H[b][q]/math.comb(2*J, q) for q in range(2*J+1)); total += F(S[a][b], M)*w*(1 if a == b else 2)
        columns.append(col); right_side.append(total)
    k = rank(list(map(list, zip(*columns))), p); assert k == n
    say('(2) %d families of operators W, all their rules hold; rank of the products at the %d points: %d' % (len(G), len(pts), k))
    assert all(D(g, h) == t for (g, h), t in zip(pts, right_side)); say('(3) the identity holds at these points, exactly')
    for J, s, use, comb, const, S in TABLE:
        m = len(S); assert m == len(comb or use) and [len(r) for r in S] == list(range(1, m+1))
        assert positive([[S[max(a, b)][min(a, b)] for b in range(m)] for a in range(m)])
    say('(4) the matrices S, of sizes %s, are positive definite  (%d numbers)' % (' '.join(str(len(t[5])) for t in TABLE), sum(len(r) for t in TABLE for r in t[5])))
    d = cube(); assert d == BOUND; say('(5) the splitting with the symmetry of a cube is unitary and has D =', d.a)
    say('PROVEN: D >= %s for every splitting of the spin 5/2 on C^2 x C^3, and %s is reached.' % (BOUND, BOUND))


if __name__ == '__main__': main()
