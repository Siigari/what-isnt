"""edge.py -- the strip next to the edge 2d = bc, in whole numbers and fractions only.

E = bc - 2d is the rank of the empty part Q, a projector on B x C with uniform marginals, and x = bE - c.
For every allowed size that Steps 1 and 2 of the paper leave (b odd: E <= c-b+1, b even: E <= 2(c-b)+2) and c <= b^2
the program says which construction of the note settles it and checks the inequality that the construction needs.
Where the inequality fails, it cuts the full cells into rook sets one by one and checks the result with a function of its own.

    python edge.py              12 <= b <= 30, every c from b to b^2
    python edge.py 40           the same up to b = 40 (some minutes)
    python edge.py wide 120     only 0 < x < b (one value of E for every b, c), up to b = 120
    python edge.py far 40       diagonals for c > b^2, up to c = 3 b^2, E >= c/(b-1)
    python edge.py paper        the count of the paper: 12 <= b <= 40, c <= 100
    python edge.py formulas 24  the short formulas for the degrees against the block sizes counted one by one
    python edge.py lemma 14     the numbers of the diagonal lemma, in fractions
    python edge.py one 25 65 3  one size (b c E) in detail
"""
import sys, itertools, random, time
from collections import Counter
from fractions import Fraction
from math import gcd


# ---------------------------------------------------------------- the rule of Bryan, Reichstein and Van Raamsdonk
def allowed(x, y, z):
    return x*y*z-x*x-y*y-z*z+gcd(x, y)**2+gcd(y, z)**2+gcd(x, z)**2-gcd(gcd(x, y), z)**2 >= 0


def up(a, b): return -(-a//b)


# ---------------------------------------------------------------- the diagonal lemma
def sums(N, q):
    """sums over the diagonals j = 0, ..., q-1:  floor(jN/q) - floor((j-1)N/q)"""
    return [j*N//q-(j-1)*N//q for j in range(q)]


def diagonal_numbers(p, q, N):
    """y[j][i] = number in the cell (i, j+i) of the p x q array, p <= q <= N <= (p-1)q"""
    t = Fraction(N, q); s = t.denominator; m = sums(N, q); F = [j*t-j*N//q-Fraction(s-1, 2*s) for j in range(q)]
    if p == 2: return [[t/2, t/2] for _ in range(q)]
    return [[t/p+F[j-1]/(p-1)]+[(m[j]-t/p)/(p-1)]*(p-2)+[t/p-F[j]/(p-1)] for j in range(q)]


# ---------------------------------------------------------------- block data: sizes bb of the blocks of B, cc of the blocks of C,
# ---------------------------------------------------------------- gam[k][e] = the block of C in which the part of q_e on the block k of B lies
def blocks_S(b, E, x):
    """X on the diagonals of the b x E array, rows simple"""
    p, q = min(b, E), max(b, E)
    return [1]*b, [p-m for m in sums(x, q)], [[(e-r) % q if b <= E else (r-e) % q for e in range(E)] for r in range(b)]


def blocks_F(b, E, x):
    """B on the diagonals of the E x x array"""
    q = max(E, x); bb = sums(b, q); cc = [-1]*x; gam = [[None]*E for _ in range(q)]
    for m in range(x):
        for e in range(E): j = (m-e) % q if E <= x else (e-m) % q; gam[j][e] = m; cc[m] += bb[j]
    for j in range(q):
        for e in range(E):
            if gam[j][e] is None: gam[j][e] = len(cc); cc.append(bb[j])
    return bb, cc, gam


def blocks_T(b, E, x):
    """E = 3, h = 3x-b: X on the diagonals of the 3 x h array, B = (E x X) minus H"""
    h = 3*x-b; xi = sums(x, h); bb = [sum(xi[(n-e) % h] for e in range(3))-1 for n in range(h)]
    return bb, [sum(bb[(j+e) % h] for e in range(3))-xi[j] for j in range(h)], [[(n-e) % h for e in range(3)] for n in range(h)]


def blocks_simple(b, E, x):
    """all levels simple: x = 0, x = 1, h = 0, and the spin 1/2 chains (x = 2 or E = 2)"""
    h = E*x-b
    if x == 0: sets = []
    elif x == 1: sets = [[(r, r) for r in range(b)]]                                       # b = E
    elif h == 0: sets = [[(e*x+m, e) for e in range(E)] for m in range(x)]                 # B = E x X
    else:
        n = x if E == 2 else E; dl = b-n; N = n//dl; assert N*dl == n and 2 in (E, x)      # sizes N dl and (N+1) dl
        low = [(i+(N+1)*s, i+N*s) for s in range(dl) for i in range(N)]
        sets = [low, [(r+1, e) for r, e in low]] if x == 2 else [[(r, 0), (r+1, 1)] for r, _ in low]
    gam = [[None]*E for _ in range(b)]; cc = []
    for S in sets:
        for r, e in S: assert gam[r][e] is None; gam[r][e] = len(cc)
        cc.append(len(S)-1)
    for r in range(b):
        for e in range(E):
            if gam[r][e] is None: gam[r][e] = len(cc); cc.append(1)
    return [1]*b, cc, gam


# E x x arrays: a letter with a number is a cell of that vector of H, the number is its weight in units of 1/L.
TABLES = {}


def table_cells(E, x, L, text):
    """{(e, m): (letter, weight)}; checks that H is a projector with uniform marginals and that every letter is a rook set"""
    rows = [r.split() for r in text.strip().split('\n')]; assert len(rows) == E and all(len(r) == x for r in rows)
    T = {(e, m): (rows[e][m][0], Fraction(int(rows[e][m][1:]), L)) for e in range(E) for m in range(x) if rows[e][m] != '.'}
    names = sorted({k for k, _ in T.values()}); h = len(names)
    for k in names:
        S = [z for z in T if T[z][0] == k]; assert sum(T[z][1] for z in S) == 1
        assert len({e for e, _ in S}) == len({m for _, m in S}) == len(S)
    assert all(sum(T[e, m][1] for m in range(x) if (e, m) in T) == Fraction(h, E) for e in range(E))
    assert all(sum(T[e, m][1] for e in range(E) if (e, m) in T) == Fraction(h, x) for m in range(x))
    return T, h


def blocks_table(b, E, x):
    """H from the table, one block of B for every letter with two or more cells, all other cells simple"""
    T, h = table_cells(E, x, *TABLES[E, x, E*x-b]); assert h == E*x-b
    size = Counter(k for k, _ in T.values()); num = {}; bb = []; blk = {}
    for k in sorted(size):
        if size[k] > 1: num[k] = len(bb); bb.append(size[k]-1)
    for e in range(E):
        for m in range(x):
            if (e, m) not in T: blk[e, m] = len(bb); bb.append(1)
            elif size[T[e, m][0]] > 1: blk[e, m] = num[T[e, m][0]]
    gam = [[None]*E for _ in bb]; cc = []
    for m in range(x):
        S = [(blk[e, m], e) for e in range(E) if (e, m) in blk]; assert len({k for k, _ in S}) == len(S) >= 2
        for k, e in S: assert gam[k][e] is None; gam[k][e] = len(cc)
        cc.append(sum(bb[k] for k, _ in S)-1)
    for k in range(len(bb)):
        for e in range(E):
            if gam[k][e] is None: gam[k][e] = len(cc); cc.append(bb[k])
    return bb, cc, gam


# ---------------------------------------------------------------- Lemma C (filling)
def merged_pairs(K):
    """least mu with K-1-mu in {4, 8, 10, 12, ...} and 2 mu <= K"""
    for mu in range(K//2+1):
        s = K-1-mu
        if s >= 4 and s % 2 == 0 and s != 6: return mu
    return None


def enough(M, K, E, D):
    """M full cells, K blocks of B, D the largest degree: the inequality of Lemma C"""
    mu = merged_pairs(K); return mu is not None and M-3*mu*E >= (6 if mu else 5)*D+1


def degrees(b, c, E, data):
    """checks the block data and returns M, K, D"""
    bb, cc, gam = data; K = len(bb); assert sum(bb) == b and sum(cc) == c and min(bb) > 0 and min(cc) > 0
    assert all(len(set(g)) == E for g in gam) and all(len({gam[k][e] for k in range(K)}) == K for e in range(E))
    p = Counter(g for row in gam for g in row)
    return b*c-K*E, K, max([n*c-E for n in bb]+[b*n-p[g] for g, n in enumerate(cc)])


def short(name, b, E, x):
    """the same three numbers from the short formulas of the note (T: an upper bound for D)"""
    c = b*E-x
    if name == 'S':
        p, q = min(b, E), max(b, E); return b*c-b*E, b, max(c-E, b*(p-x//q)-p)
    if name == 'F':
        q = max(E, x); return b*c-q*E, q, max(up(b, q)*c-E, b*(up(E*b, x)-1)-E if E <= x else max(b*(b-1)-E, b*up(b, E)-1))
    if name == 'T':
        h = 3*x-b; return b*c-3*h, h, max((up(3*x, h)-1)*c-3, b*(up(3*x, h)+up(5*x, h)-3)-3)


# ---------------------------------------------------------------- Lemma F (aligned rows, any Q)
def equal_parts(E, m): return [E//m+(i < E % m) for i in range(m)]


def thin(b, E, x):
    """aligned rows: looks for a division of the E levels into m parts and even numbers nu_j of rows; returns it or None"""
    h = E*x-b; c = b*E-x
    for m in range(2, min(E, 5)+1):
        Es = equal_parts(E, m); room = [x*e-h for e in Es]
        if min(room) < 1: continue
        for nu in itertools.product(*[sorted({r-r % 2-2*i for i in range(3) if r-r % 2-2*i >= 0}) for r in room]):
            if thin_check(b, c, E, x, Es, nu): return Es, list(nu)
    return None


def thin_check(b, c, E, x, Es, nu):
    h = E*x-b; m = len(Es); assert sum(Es) == E and all(0 <= v <= x*e-h and v % 2 == 0 for v, e in zip(nu, Es))
    n = [sum(nu)-v for v in nu]; b0 = b-sum(nu)
    if min(n) < 4 or 6 in n or b0 < 0 or b0 == 1: return False
    g = sum(k*e for k, e in zip(n, Es)); c3 = c-g                                          # honest columns, the others
    groups = [(2, Es[l]) for l in range(m) for _ in range(nu[l]//2)]                       # (rows, levels e that reach them)
    R0 = [2]*((b0-3)//2)+[3] if b0 % 2 else [2]*(b0//2); groups += [(s, E) for s in R0]
    D = -E; L = 0
    for s, k in groups:
        v = min(s*k, c3)
        while 0 < c3-v < 4 or (s == 3 and (c3-v) % 2): v += 1                              # the rectangle s x (c3-v) must be a code or empty
        if s*v < k: return False
        D += s*v; L += s*v-k
    top0 = max(0, len(R0)-1)*E; top = [(nu[l]//2-(not R0))*Es[l] for l in range(m)]
    assert min(top) >= 0 and L+top0+sum(top) == D
    use = 3*(L-1)//(b-5)+1; worst = use                                                    # the rows of R0
    for j in range(m):
        if nu[j]: worst = max(worst, use+up(3*top0, b-b0)+sum(up(3*top[l], n[l]) for l in range(m) if l != j)+E-Es[j])
    return worst+2 <= g and g*(b-1)-3*D >= 5*max(g, b-1)+1


# ---------------------------------------------------------------- explicit rook sets where the inequality of Lemma C fails
def equal_classes(edges, k):
    """proper colouring of the edges of a bipartite multigraph with k >= largest degree colours, all classes equally large"""
    at = [{}, {}]; col = [None]*len(edges)

    def put(i, c):
        for s in (0, 1): at[s][edges[i][s], c] = i
        col[i] = c

    def flip(node, side, a, c):
        """swap the colours a, c on the path that starts at this node with the colour a"""
        path = []; now = a
        while (node, now) in at[side]: i = at[side][node, now]; path.append(i); side ^= 1; node = edges[i][side]; now = a+c-now
        for i in path:
            for s in (0, 1): del at[s][edges[i][s], col[i]]
        for i in path: put(i, a+c-col[i])
        return len(path)

    for i, (u, v) in enumerate(edges):
        a = next(c for c in range(k) if (u, c) not in at[0])
        if (v, a) in at[1]: flip(v, 1, a, next(c for c in range(k) if (v, c) not in at[1]))
        put(i, a)
    size = Counter(col); s = len(edges)//k; assert s*k == len(edges)
    big = [c for c in range(k) if size[c] > s]; small = [c for c in range(k) if size[c] < s]
    while big:
        a, c = big[-1], small[-1]
        for i in [i for (n, z), i in at[0].items() if z == a]:                             # a path with one edge more of the colour a
            ends = [(edges[i][t], t) for t in (0, 1) if (edges[i][t], c) not in at[t]]; done = False
            for node, side in ends:
                q, n, sd, now = 0, node, side, a
                while (n, now) in at[sd]: j = at[sd][n, now]; q += 1; sd ^= 1; n = edges[j][sd]; now = a+c-now
                if q % 2: flip(node, side, a, c); done = True; break
            if done: break
        else: raise AssertionError('no path')
        size[a] -= 1; size[c] += 1
        if size[a] == s: big.pop()
        if size[c] == s: small.pop()
    out = [[] for _ in range(k)]
    for i, c in enumerate(col): out[c].append(edges[i])
    return out


def rook_sets(b, c, E, data, tries=400, mu=None):
    """for every e the merged pairs of blocks, for every merged pair three partner cells, and the rest in fours and one six"""
    bb, cc, gam = data; K = len(bb); mu = merged_pairs(K) if mu is None else mu
    if mu is None: return None
    full = {}
    for k in range(K):
        for g in range(len(cc)): full[k, g] = bb[k]*cc[g]
        for e in range(E): full[k, gam[k][e]] -= 1
    for trial in range(tries):
        rng = random.Random(trial); left = dict(full); dk = [0]*K; dg = [0]*len(cc); pairs = []; ok = True
        for (k, g), n in left.items(): dk[k] += n; dg[g] += n

        def take(n, badk, badg):
            """a rook set of n full cells, first from the blocks with the most cells"""
            S = []; bk, bg = set(badk), set(badg)
            for _ in range(n):
                z = max(((dk[k]+dg[g]+rng.random(), k, g) for (k, g), v in left.items() if v and k not in bk and g not in bg), default=None)
                if z is None: return None
                _, k, g = z; S.append((k, g)); bk.add(k); bg.add(g); left[k, g] -= 1; dk[k] -= 1; dg[g] -= 1
            return S
        for e in range(E):
            order = rng.sample(range(K), 2*mu)
            for i in range(mu):
                two = order[2*i:2*i+2]; S = take(3, two, [gam[k][e] for k in two]); ok = ok and S is not None; pairs.append((e, two, S))
        N = sum(left.values())
        if not ok or N % 2: continue
        six = []
        if N % 4: six = take(6, [], []); N -= 6
        if six is None or N < 0 or max(dk+dg) > N//4: continue
        fours = equal_classes([z for z, v in left.items() for _ in range(v)], N//4) if N else []
        return pairs, six, fours
    return None


def check_rook_sets(b, c, E, data, found):
    """an independent look: every full cell is used exactly once, and no two members of a set share a block of B or of C"""
    bb, cc, gam = data; pairs, six, fours = found; K = len(bb); used = Counter(); by_e = Counter(); seen = set()
    for e, (k1, k2), S in pairs:
        assert k1 != k2 and len(S) == 3 and len({k1, k2, *(k for k, _ in S)}) == 5 and len({gam[k1][e], gam[k2][e], *(g for _, g in S)}) == 5
        assert (e, k1) not in seen and (e, k2) not in seen; seen |= {(e, k1), (e, k2)}; by_e[e] += 1; used.update(S)
    for e in range(E): s = K-1-by_e[e]; assert s % 2 == 0 and s >= 4 and s != 6             # the sum of the weights of L_e is 2f
    assert len(six) in (0, 6)
    for S in fours+([six] if six else []): assert len(S) in (4, 6) and len({k for k, _ in S}) == len({g for _, g in S}) == len(S); used.update(S)
    want = Counter({(k, g): bb[k]*cc[g] for k in range(K) for g in range(len(cc))}); want.subtract((k, gam[k][e]) for k in range(K) for e in range(E))
    assert all(used[z] == want[z] for z in set(used) | set(want)) and sum(used.values())+K*E == b*c
    return True


# ---------------------------------------------------------------- which construction
def settle(b, c, E, detail=False):
    """returns (name, how); how is 'inequality', 'rook sets' or None"""
    x = b*E-c; h = E*x-b
    if b % 2 == 0 and b*E//2-c >= max(b, E//2) and E//2 <= c:                              # two dimensions of Q in every rook set
        N = E//2; M, K, D = short('S', b, N, b*N-c)                                         # the sum of the weights of L_e is b-2
        if detail: M, K, D = degrees(b, c, N, blocks_S(b, N, b*N-c)); print('doubled: N = %d, full cells M = %d, largest degree %d' % (N, M, D))
        return 'S2', 'inequality' if M >= 5*D+1 else None
    if (E, x, h) in TABLES: name, data = 'table', blocks_table
    elif x >= max(b, E): name, data = 'S', blocks_S
    elif x == 0 or x == 1 or h == 0 or (2 in (E, x) and h < max(E, x)): name, data = 'simple', blocks_simple
    elif E > b: return 'far', None
    elif h >= max(E, x): name, data = 'F', blocks_F
    elif E == 3 and 5*x >= 2*b: name, data = 'T', blocks_T
    else:
        t = thin(b, E, x)
        if detail and t: print('levels e in parts of', t[0], ' rows N_j:', t[1])
        return 'thin', 'inequality' if t else None
    if name in 'SFT' and not detail: M, K, D = short(name, b, E, x)
    else: M, K, D = degrees(b, c, E, data(b, E, x))
    if detail: d = data(b, E, x); print('blocks of B:', d[0], '\nblocks of C:', d[1], '\nfull cells M = %d, blocks K = %d, merged pairs %s, largest degree %d' % (M, K, merged_pairs(K), D))
    if enough(M, K, E, D): return name, 'inequality'
    d = data(b, E, x); found = rook_sets(b, c, E, d)
    if found is None: return name, None
    check_rook_sets(b, c, E, d, found)
    if detail: print('pairs (e, blocks, partners):', found[0], '\nsix:', found[1], '\nfours:', len(found[2]))
    return name, 'rook sets'


def strip(b, c):
    """what Steps 1 and 2 of the paper leave: E <= c-b+1 (b odd) or 2(c-b)+2 (b even), allowed, bc-E even;
    for c close to b, where that is less than 3c/b (6c/b), the strip itself"""
    top = max(c-b+1, (3*c-1)//b) if b % 2 else max(2*(c-b)+2, (6*c-1)//b)
    return [E for E in range(up(c, b), top+1) if (b*c-E) % 2 == 0 and allowed(b, c, E)]


def report(sizes):
    t0 = time.time(); count = Counter(); special = []; left = []
    for b, c, E in sizes:
        name, how = settle(b, c, E); count[name, how] += 1
        if how == 'rook sets': special.append((name, b, E, b*E-c))
        if how is None: left.append((b, c, E))
    print(sum(count.values()), 'allowed sizes'); names = {'S': 'diagonals (S)', 'S2': 'diagonals, doubled', 'F': 'fat rows (F)', 'T': 'E = 3 (T)', 'simple': 'all levels simple', 'thin': 'aligned rows, any Q', 'table': 'table'}
    for (n, how), v in sorted(count.items(), key=str): print('  %-22s %-11s %8d' % (names.get(n, n), how, v))
    for n in 'SFT':
        l = [z[1:] for z in special if z[0] == n]
        if l: print('  rook sets one by one, %s: %d sizes, largest b %d; (b, E, x) = %s' % (n, len(l), max(z[0] for z in l), str(l[:12])[1:-1]+(' ...' if len(l) > 12 else '')))
    print('left open:', left if left else 'nothing', '  [%.0f s]' % (time.time()-t0)); return left


TABLES.update({
    # (E, x, h): (L, text), used for b = E x - h
    (4, 4, 1): (4, """
        a1 . . .
        . a1 . .
        . . a1 .
        . . . a1"""),
    (4, 4, 2): (4, """
        a1 b1 . .
        . a1 b1 .
        . . a1 b1
        b1 . . a1"""),
    (4, 4, 3): (4, """
        a1 b1 c1 .
        . a1 b1 c1
        c1 . a1 b1
        b1 c1 . a1"""),
    (4, 4, 4): (1, """
        a1 . . .
        . b1 . .
        . . c1 .
        . . . d1"""),
    (6, 3, 4): (3, """
        a1 b1 .
        b1 a1 .
        . c1 d1
        . d1 c1
        c1 . a1
        d1 . b1"""),
    (3, 6, 3): (2, """
        a1 . . . . c1
        . a1 b1 . . .
        . . . b1 c1 ."""),
    (3, 6, 5): (6, """
        d2 c3 b4 a1 . .
        . . e1 d4 . a5
        c3 b2 . . e5 ."""),
    (3, 10, 5): (6, """
        a3 b3 . . . c2 . d1 e1 .
        . . c3 d3 . a1 b1 . . e2
        . . . . e3 . a2 b2 d2 c1"""),
    (4, 5, 4): (5, """
        . . d3 b2 .
        b3 . . d2 .
        . . a1 . c4
        c1 a4 . . ."""),
    (4, 5, 6): (10, """
        d3 f1 b5 c6 .
        . . . a6 f9
        b5 d7 . . e3
        c4 a4 e7 . ."""),
    (4, 5, 8): (5, """
        c3 d3 e2 f1 a1
        g2 a4 d2 c2 .
        . . f4 h2 b4
        e3 b1 . g3 h3"""),
    (5, 4, 3): (20, """
        c6 a6 . .
        . . . a12
        b7 . c5 .
        . c9 . b3
        a2 . b10 ."""),
    (8, 3, 6): (4, """
        d1 f1 b1
        c3 . .
        . . f3
        e1 c1 a1
        . . e3
        . a3 .
        . d3 .
        b3 . ."""),
    (4, 6, 5): (12, """
        c6 . d2 . a7 .
        . . . d10 . a5
        e4 b10 . . c1 .
        . . e8 . b2 c5"""),
    (6, 4, 5): (12, """
        c6 . e4 .
        . . b10 .
        d2 . . e8
        . d10 . .
        a7 . c1 b2
        . a5 . c5"""),
    (7, 4, 5): (28, """
        . . d20 .
        a5 . c15 .
        b9 d8 . a3
        c13 b7 . .
        e8 . . b12
        . . . e20
        . a20 . ."""),
    (10, 3, 8): (15, """
        a7 . b5
        . b7 a5
        . a3 c9
        b3 . f9
        d6 c6 .
        . d9 e3
        e12 . .
        . f6 g6
        . g9 h3
        h12 . ."""),
    (5, 6, 5): (6, """
        . . d4 . a2 .
        . . c1 b5 . .
        c5 e1 . . . .
        . . . . b1 e5
        . a4 . . d2 ."""),
})


if __name__ == '__main__':
    a = sys.argv[1:]; mode = a[0] if a and not a[0].isdigit() else ''; n = [int(v) for v in a if v.isdigit()]
    if mode == '':
        top = n[0] if n else 30; print('next to the edge, 12 <= b <= %d, b <= c <= b^2' % top)
        report((b, c, E) for b in range(12, top+1) for c in range(b, b*b+1) for E in strip(b, c))
    elif mode == 'wide':
        top = n[0] if n else 120; print('0 < x < b, 12 <= b <= %d, c <= b^2' % top)
        report((b, b*E-x, E) for b in range(12, top+1) for E in range(1, b+1) for x in range(1, b) if b <= b*E-x and (b*(b*E-x)-E) % 2 == 0 and allowed(b, E, x))
    elif mode == 'far':
        top = n[0] if n else 40; print('diagonals beyond c = b^2: 12 <= b <= %d, b^2 < c <= 3 b^2, E >= c/(b-1)' % top)
        report((b, c, E) for b in range(12, top+1) for c in range(b*b+1, 3*b*b+1) for E in strip(b, c) if E*(b-1) >= c)
    elif mode == 'paper':
        print('strip of Theorem 3 (c) in draft 10, 12 <= b <= 40, b <= c <= 100, d >= 2c, E < 3c/b (b odd), 6c/b (b even)')
        report((b, c, E) for b in range(12, 41) for c in range(b, 101) for E in strip(b, c) if E*b < (3 if b % 2 else 6)*c and b*c-E >= 4*c)
    elif mode == 'formulas':
        top = n[0] if n else 24; k = Counter()
        for b in range(12, top+1):
            for c in range(b, b*b+1):
                for E in strip(b, c):
                    x = b*E-c; h = E*x-b
                    name = 'S' if x >= max(b, E) and E <= c else 'F' if 0 < x < b and h >= max(E, x) and min(E, x) > 1 else 'T' if E == 3 and 5*x >= 2*b and 0 < h < x else None
                    if name:
                        u, v = short(name, b, E, x), degrees(b, c, E, {'S': blocks_S, 'F': blocks_F, 'T': blocks_T}[name](b, E, x)); k[name, 'equal' if u == v else 'bound'] += 1
                        assert u[:2] == v[:2] and (u[2] == v[2] or (name == 'T' and u[2] >= v[2])), (name, b, c, E, u, v)
        print('short formulas against counted blocks, 12 <= b <= %d:' % top, dict(k))
    elif mode == 'lemma':
        top = n[0] if n else 14; k = 0
        for q in range(2, top+1):
            for p in range(2, q+1):
                for N in range(q, (p-1)*q+1):
                    y = diagonal_numbers(p, q, N); m = sums(N, q); k += 1
                    assert all(0 < v < 1 for r in y for v in r) and [sum(r) for r in y] == m and all(1 <= v <= p-1 for v in m)
                    assert all(sum(y[j][i] for j in range(q)) == Fraction(N, p) for i in range(p)) and all(sum(y[(z-i) % q][i] for i in range(p)) == Fraction(N, q) for z in range(q))
        print('diagonal lemma: all', k, 'triples with 2 <= p <= q <= %d are right' % top)
    elif mode == 'one':
        b, c, E = n; assert allowed(b, c, E) and (b*c-E) % 2 == 0; print('2 x %d x %d x %d, x = %d:' % (b, c, (b*c-E)//2, b*E-c)); print(settle(b, c, E, True))
