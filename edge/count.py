"""Lucy's own check of "The sliver" (the second Claude's note no. 11), written from the text of the note only, without its programs.  12-31
python count.py sizes LO HI F      every b from LO to HI, b^2 < c <= F b^2, 0 < x < E, even, allowed: Section 3 or 4, every step of the count with exact numbers
python count.py any LO HI TOP      Section 4 alone: every b, E = b+1 ... TOP, every x <= E/6, allowed or not
python count.py chains Q           Lemma G: every 3 <= p <= q <= Q, q <= N <= ceil(p/2) q
Whole numbers only."""
import sys
from math import gcd
from collections import Counter
good = lambda n: n == 4 or (n >= 8 and n % 2 == 0)
up = lambda a, b: -(-a // b)
def rule(a, b, c): return a*b*c - a*a - b*b - c*c + gcd(a, b)**2 + gcd(a, c)**2 + gcd(b, c)**2 - gcd(gcd(a, b), c)**2 >= 0
# ---------- Lemma D's numbers times P = 2 p (p-1) q, and the chains of Lemma G
def column(p, q, N, j):                          # first, middle, last number on the diagonal j = 1 ... q, and their sum m, all times P
    g = gcd(N, q); F2 = lambda i: 2*(i*N % q) - (q - g)                     # 2 q F_i
    m = j*N//q - (j-1)*N//q; P = 2*p*(p-1)*q
    return 2*(p-1)*N + p*F2(j-1), 2*p*q*m - 2*N, 2*(p-1)*N - p*F2(j), m, P
def chain(p, a, u, z, m, P):                     # the pairs of Lemma G, chosen as in its proof; every condition is checked.  Returns the list of k_i
    assert p >= 3 and 0 < a < P and 0 < u < P and 0 < z < P and a + (p-2)*u + z == m*P, 'numbers'
    assert 2*m <= p or (2*m == p + 1 and u + z >= P), 'assumption'
    s = lambda k: 0 if k == 0 else a + (k-1)*u if k <= p - 1 else m*P
    w = lambda k: a if k == 0 else z if k == p - 1 else u
    ks = []
    for i in range(1, m):
        if 2*u <= P: k = min(p - 1, 1 + (i*P - a)//u); assert s(k) <= i*P < s(k+1), 'largest'
        else: k = 2*i - 1
        assert 1 <= k <= p - 2 and s(k) <= i*P <= s(k+2) and (not ks or k >= ks[-1] + 2), ('k', p, m, i, k)
        y, y2 = i*P - s(k), s(k+2) - i*P; assert y + y2 == w(k) + w(k+1) and y*y2 <= w(k)*w(k+1), 'two by two'
        ks.append(k)
    return ks
def sec3(b, c, E, x):                            # E < 6x: chains
    p, q = min(b, x), max(b, x); assert x >= 3 and q <= E <= (p-1)*q; g = gcd(E, q); per = q//g; m = []; pairs = [0]*4
    for j in range(1, per + 1):
        a, u, z, mj, P = column(p, q, E, j); ks = chain(p, a, u, z, mj, P); m.append(mj)
        for i in range(mj):                      # the chain vector i of this diagonal has one or two shared pairs, or none
            s = (i > 0) + (i < mj - 1); M = s
            while not good(b - 1 - M): M += 1
            assert M <= 3 and (b - 1 - M) % 2 == 0 and 2*M <= b; pairs[M] += g
    m = m*g; assert sum(m) == E and sum(pairs) == E; second = sum(k*v for k, v in enumerate(pairs)); cells = b*(c - E); D = c - E
    for xi in range(min(per, x) if x >= b else x):
        js = [(xi - r) % q for r in range(b)] if x >= b else [(r - xi) % q for r in range(b)]; assert len(set(js)) == b
        sig = sum(m[j] for j in js); D = max(D, sum(sig - 1 - m[j] for j in js)); assert sig <= E
    if x < b: D = max(D, (b-1)*max(m))           # blocks of their own
    assert D <= (b-1)*E; left = cells - 3*second; assert left % 2 == 0
    return left >= 6*D + 1 and D >= 5, left/D     # 6D+1 are enough at every step of the partners, and 5D+1 in the end
# ---------- Section 4
def halves(R):                                   # the nodes inside a group: list of sets of rows
    if len(R) == 1: return []
    k = (len(R) + 1)//2; return [R] + halves(R[:k]) + halves(R[k:])
def sec4(b, E, x, show=False):                   # every row is counted, not estimated
    n = E - x; rest = list(range(4, b)); q, r = divmod(b - 4, 4); R = [list(range(4))]; at = 0
    for i in range(4): k = q + (i < r); R.append(rest[at:at+k]); at += k
    assert min(map(len, R)) >= 2 and sum(map(len, R)) == b; U = [0]*b
    def turn(rows, N, per=1):                    # N vectors take three rows each, in turn; returns how often every row is used now
        q, r = divmod(3*N, len(rows)); return {t: q + (i < r) for i, t in enumerate(rows)}
    for r in R[0]: U[r] += 2*E                    # the cells of the dilation
    if 2*E > 3*n: return False, 'dilation'
    for j in range(1, 5):
        for k in range(j + 1, 5):
            l, m = [i for i in range(1, 5) if i not in (j, k)]; T = turn(R[l] + R[m], 2*E)
            for a, o in ((l, m), (m, l)):
                most = min(3, len(R[a]))         # partners of one vector in the rows of the same group
                if max(T[r] for r in R[a]) + most - 1 > len(R[o])*n: return False, 'step 1'
            for r, v in T.items(): U[r] += v
    nodes = [S for g in R for S in halves(g)]; assert len(nodes) == b - 5
    for S in nodes:
        for r, v in turn([r for r in range(b) if r not in S], E).items(): U[r] += v; 
        if max(U[r] for r in range(b) if r not in S) + 2 > (b - len(S) - 1)*n: return False, ('step 2', S)
    f = b % 4; m = (b - 5)*x; assert m >= 4; F = list(range(b - f)); tot = len(F)*3*x + f*(b-2)*x
    for r in F: U[r] += 9*x
    for s in range(b - f, b):
        for r, v in turn([r for r in range(b) if r != s], (b-2)*x).items(): U[r] += v
    if max(U) + 2 > (b-1)*n: return False, 'step 3'
    left = [(b-1)*n - v for v in U]; N = sum(left); assert N == b*(b-1)*n - 8*E - 36*E - 3*(b-5)*E - 3*tot; D = max(max(left), b - 1)
    if show: print(U, N, D)
    return N >= 5*D + 1 and min(left) >= 0, N/D
def sizes(lo, hi, fac):
    N = Counter(); bad = []; small = (9e9,); refused = 0
    for b in range(lo, hi + 1):
        for E in range(b + 1, (fac*b*b)//b + fac*b + 2):
            for x in range(1, E):
                c = b*E - x
                if not b*b < c <= fac*b*b or (b*c - E) % 2: continue
                a = rule(b, c, b*c - E); assert a == rule(b, E, x)
                if E < 6*x:
                    assert a, 'not allowed, but built'; ok, v = sec3(b, c, E, x); N['chains'] += 1
                elif a: ok, v = sec4(b, E, x); N['any X'] += 1
                else: refused += 1; continue
                if not ok: bad.append((b, E, x, v))
                elif v < small[0]: small = (v, 2, b, c, (b*c - E)//2)
    print('b = %d ... %d, c <= %s b^2: %d sizes' % (lo, hi, fac, sum(N.values())), dict(N), '| not allowed', refused, '| open', len(bad), bad[:5], '| fewest cells left over, in units of D:', small, flush=True)
if __name__ == '__main__':
    a = sys.argv[1]; r = list(map(int, sys.argv[2:]))
    if a == 'sizes': sizes(*r)
    if a == 'any':
        n = 0; bad = []; low = (9e9,)
        for b in range(r[0], r[1] + 1):
            for E in range(b + 1, r[2] + 1):
                for x in range(1, E//6 + 1):
                    n += 1; ok, v = sec4(b, E, x)
                    if not ok: bad.append((b, E, x, v))
                    else: low = min(low, (v, b, E, x))
        print('Section 4, b = %d ... %d, E <= %d: %d triples, open %d %s, lowest %s' % (*r, n, len(bad), bad[:8], low), flush=True)
    if a == 'chains':
        n = 0; edge = 0
        for p in range(3, r[0] + 1):
            for q in range(p, r[0] + 1):
                for N in range(q, up(p, 2)*q + 1):
                    n += 1; seen = set()
                    for j in range(1, q//gcd(N, q) + 1): a, u, z, m, P = column(p, q, N, j); chain(p, a, u, z, m, P); edge += 2*m == p + 1
        print('Lemma G, 3 <= p <= q <= %d: %d triples, all right; diagonals with 2m = p + 1: %d' % (r[0], n, edge))
