"""sliver.py -- the counting in the note "The sliver", with whole numbers and fractions only.

b >= 12, c > b^2, E = bc - 2d, x = bE - c with 0 <= x < E.  For every allowed size the program says which part of the
note settles it (part 1, "chains": E < 6x or x = 0;  part 2, "any X": E >= 6x) and checks everything that is counted there
with the exact numbers, not with the estimates of the text.

    python sliver.py                 12 <= b <= 40, b^2 < c <= 3 b^2: all allowed sizes of the sliver
    python sliver.py deep 14         12 <= b <= 14, b^2 < c <= b^3
    python sliver.py chains 30       Lemma G in fractions, for all p <= q <= 30 and q <= N <= ceil(p/2) q
    python sliver.py rows 120        part 2 alone, 12 <= b <= 120, E from b+1 to b+40 and some large E, all x <= E/6
    python sliver.py one 12 155 14   one size (b c E) in detail
"""
import sys, time
from collections import Counter
from fractions import Fraction
from math import gcd


# ---------------------------------------------------------------- the rule of Bryan, Reichstein and Van Raamsdonk
def allowed(x, y, z):
    return x*y*z-x*x-y*y-z*z+gcd(x, y)**2+gcd(y, z)**2+gcd(x, z)**2-gcd(gcd(x, y), z)**2 >= 0


def good(n): return n >= 4 and n % 2 == 0 and n != 6


# ---------------------------------------------------------------- Lemma D (diagonals) and Lemma G (chains)
def sums(N, q):
    """m_j = floor(jN/q) - floor((j-1)N/q)"""
    return [j*N//q-(j-1)*N//q for j in range(q)]


def diagonal_numbers(p, q, N, only=None):
    """y[j][i] = number in the cell (i, j+i) of the p x q array, 3 <= p <= q <= N <= (p-1)q"""
    t = Fraction(N, q); s = t.denominator; m = sums(N, q); F = [j*t-j*N//q-Fraction(s-1, 2*s) for j in range(q)]
    return [[t/p+F[j-1]/(p-1)]+[(m[j]-t/p)/(p-1)]*(p-2)+[t/p-F[j]/(p-1)] for j in (range(q) if only is None else only)]


def cut(w, m):
    """the places k_1 < ... < k_(m-1) of the shared pairs (k, k+1); w = (w_0, u, ..., u, w_(p-1)) with the sum m"""
    p = len(w); u = w[1]; s = [sum(w[:k]) for k in range(p+1)]
    return [max(k for k in range(p) if s[k] <= i) for i in range(1, m)] if 2*u <= 1 else [2*i-1 for i in range(1, m)]


def check_chain(w, m):
    """all conditions in the proof of Lemma G, for this list of numbers"""
    p = len(w); assert sum(w) == m and all(0 < v < 1 for v in w) and len(set(w[1:-1])) == 1; s = [sum(w[:k]) for k in range(p+1)]; K = cut(w, m)
    assert len(K) == m-1 and all(1 <= k <= p-2 for k in K) and all(l >= k+2 for k, l in zip(K, K[1:]))
    for i, k in enumerate(K, 1):
        y1, y2 = i-s[k], s[k+2]-i; assert y1 >= 0 and y2 >= 0 and y1+y2 == w[k]+w[k+1] and y1*y2 <= w[k]*w[k+1]
    return K


# ---------------------------------------------------------------- part 1
def merges(b, s):
    """M_e: how many merged pairs L_e gets, if s of them are shared pairs"""
    return next(M for M in range(s, 4) if good(b-1-M))


def part1(b, E, x, chains=True):
    c = b*E-x; assert 0 <= x < E and (x == 0 or E < 6*x)
    if x == 0: number = E*merges(b, 0); D = max(c-E, b-1); m = []
    else:
        p, q = min(b, x), max(b, x); assert 3 <= p <= q <= E <= (p-1)*q; m = sums(E, q); assert max(m) <= (p+1)//2 and min(m) >= 1
        if chains:
            for w, k in zip(diagonal_numbers(p, q, E, range(Fraction(E, q).denominator)), m): check_chain(w, k)
        number = 0                                                                         # merged pairs in all L_e together
        for k in m: number += merges(b, 0) if k == 1 else 2*merges(b, 1)+(k-2)*merges(b, 2)
        if b <= x: cols = [b*(sum(m[(xi-r) % x] for r in range(b))-1)-sum(m[(xi-r) % x] for r in range(b)) for xi in range(x)]
        else: cols = [b*(E-1)-E]+[(b-1)*k for k in m]
        D = max(c-E, *cols)
    M = b*(c-E); left = M-3*number; assert left % 2 == (b*c-E) % 2
    return dict(part=1, D=D, M=M, merged=number, left=left, ok=D >= 5 and D <= (b-1)*E and left >= 5*D+1 and (number == 0 or left+3 >= 6*D+1))


# ---------------------------------------------------------------- part 2
def groups(b):
    """H = four rows, the other rows in four groups as equal as possible"""
    out = [list(range(4))]; r = 4
    for i in range(4): g = (b-4)//4+(i < (b-4) % 4); out.append(list(range(r, r+g))); r += g
    return out


def nodes(b):
    """the inner nodes (S', S'') of the trees, larger ones first; H itself is one of the largest among the small b"""
    out = []

    def split(S):
        if len(S) > 1: h = (len(S)+1)//2; out.append((S[:h], S[h:])); split(S[:h]); split(S[h:])
    for S in groups(b): split(S)
    H = out[0]; return [H]+sorted(out[1:], key=lambda z: -len(z[0]+z[1]))


def in_turn(rows, k): n = len(rows); return [rows[(3*k+a) % n] for a in range(3)]         # the three rows for the k-th vector


def uses(n, k):
    """how often each of n rows is used by k vectors that take three rows each, in turn"""
    return [3*k//n+(i < 3*k % n) for i in range(n)]


def part2(b, E, x):
    """every step of the choice of partners, with the exact number of used cells in every row"""
    c = b*E-x; n = E-x; assert x >= 1 and E >= 6*x; G = groups(b); H = G[0]; used = [0]*b; ok = 2*E <= 3*n
    for r in H: used[r] = 2*E                                                              # dilation
    for l in range(1, 5):                                                                  # top
        for m in range(l+1, 5):
            w = G[l]+G[m]
            for r, u in zip(w, uses(len(w), 2*E)):
                mine, other = (G[l], G[m]) if r in G[l] else (G[m], G[l]); ok &= u+min(3, len(mine))-1 <= len(other)*n; used[r] += u
    for S1, S2 in nodes(b):                                                                # nodes
        S = S1+S2; out = [r for r in range(b) if r not in S]
        for r, u in zip(out, uses(len(out), E)): used[r] += u; ok &= used[r]+2 <= (b-1-len(S))*n
    four = b//4*4
    for r in range(b): used[r] += 9*x if r < four else 0                                    # J: rows in fours, 3x vectors of every row are left
    for r in range(four, b):
        for i, u in zip([(r+1+a) % b for a in range(b-1)], uses(b-1, (b-2)*x)): used[i] += u
    ok &= max(used)+2 <= (b-1)*n and (b-5)*x >= 4
    left = [(b-1)*n-u for u in used]; N = sum(left); D = max(left+[b-1]); J = 3*x*four+(b-2)*x*(b-four)
    assert N == b*(b-1)*n-(3*b+29)*E-3*J and N % 2 == (b*c-E) % 2
    return dict(part=2, used=used, free=(b-1)*n, left=N, D=D, ok=bool(ok) and D >= 5 and N >= 5*D+1)


def settle(b, c, E, chains=True):
    x = b*E-c; assert b >= 12 and c > b*b and 0 <= x < E and allowed(b, c, E) and (b*c-E) % 2 == 0
    return part1(b, E, x, chains) if x == 0 or E < 6*x else part2(b, E, x)


# ---------------------------------------------------------------- reports
def sliver(b, cmax):
    """all allowed (c, E) with b^2 < c <= cmax, bc - E even and 0 <= bE - c < E"""
    for c in range(b*b+1, cmax+1):
        for E in range(-(-c//b), -(-c//(b-1))):
            if (b*c-E) % 2 == 0 and allowed(b, c, E): yield c, E


def report(bs, cmax):
    total = Counter(); worst = {1: 9e9, 2: 9e9}; seen = set(); t0 = time.time()
    for b in bs:
        for c, E in sliver(b, cmax(b)):
            x = b*E-c; key = (b, E, x); out = settle(b, c, E); assert out['ok'], (b, c, E, out)
            total['x = 0' if x == 0 else 'part %d' % out['part']] += 1; worst[out['part']] = min(worst[out['part']], out['left']/out['D'])
        print('b = %d  %s  [%.0f s]' % (b, dict(total), time.time()-t0), flush=True)
    print('allowed sizes with 0 <= x < E: %d, with 0 < x < E: %d.  left open: nothing' % (sum(total.values()), sum(total.values())-total['x = 0']))
    print('smallest (full cells at the end)/(largest degree): part 1 %.2f, part 2 %.2f; needed: more than 5' % (worst[1], worst[2]))


def main(a):
    if not a or a[0].isdigit(): B = int(a[0]) if a else 40; report(range(12, B+1), lambda b: 3*b*b)
    elif a[0] == 'deep': report(range(12, int(a[1])+1), lambda b: b**3)
    elif a[0] == 'chains':
        B = int(a[1]); k = 0
        for q in range(3, B+1):
            for p in range(3, q+1):
                for N in range(q, min((p+1)//2, p-1)*q+1):
                    t = Fraction(N, q); m = sums(N, q)
                    for w, v in zip(diagonal_numbers(p, q, N, range(t.denominator)), m): check_chain(w, v)
                    k += 1
        print('Lemma G holds for all %d triples (p, q, N) with 3 <= p <= q <= %d' % (k, B))
    elif a[0] == 'rows':
        B = int(a[1]); k = 0; worst = (9e9,)
        for b in range(12, B+1):
            for E in list(range(b+1, b+41))+[10*b+7, 100*b+1, 1000*b+3, 10**6+b]:
                for x in (range(1, E//6+1) if E < 200 else sorted({1, 2, E//12, E//7, E//6-1, E//6})):
                    out = part2(b, E, x); assert out['ok'], (b, E, x, out); k += 1; worst = min(worst, (out['left']/out['D'], b, E, x))
        print('part 2: %d triples (b, E, x) up to b = %d, all inequalities hold; smallest left/D = %.2f at (b, E, x) = %s, needed: more than 5' % (k, B, worst[0], worst[1:]))
    elif a[0] == 'one':
        b, c, E = map(int, a[1:4]); x = b*E-c; print('2 x %d x %d x %s   E = %d   x = %d' % (b, c, (b*c-E)//2 if (b*c-E) % 2 == 0 else '(%d/2)' % (b*c-E), E, x))
        inside = b >= 12 and c > b*b and 0 <= x < E and (b*c-E) % 2 == 0 and allowed(b, c, E); print(settle(b, c, E) if inside else 'this is not an allowed size of the sliver')
    else: print(__doc__)


if __name__ == '__main__': main(sys.argv[1:])
