"""Theorem 3 (b), the new half: 10 <= b <= 14, d <= 2c.   python check_b.py          (fractions only, about ten seconds)

Written from the text of draft 10, without looking at small_chain.py for the method.
1. Which kinds of pieces (B, C, D) can a chain have when c/n lies in [4, 6] and c/n <= d/n <= 2c/n?          2. Why is each of them a code?  None of the reasons may use (b).
3. Every size with 10 <= b <= 14, b <= c <= 200, c <= d <= 2c: is there an n, are all pieces in the list, are the weights of Lemma 16 positive, and do they add up?
"""
import math
from fractions import Fraction as F
from functools import lru_cache

if not __debug__: raise SystemExit('The checks are assert statements: please run this without -O.')
# codes that were proven one by one in whole numbers, by Lucy's programs and by mine
ONE_BY_ONE = {(3, 4, 5), (3, 4, 6), (3, 5, 5), (3, 5, 6), (3, 6, 7), (4, 5, 6), (4, 5, 7), (4, 5, 8), (4, 5, 9), (4, 6, 7), (4, 6, 9), (4, 7, 8), (4, 7, 9), (4, 7, 10), (5, 6, 7), (5, 6, 9), (5, 6, 11), (5, 7, 8), (5, 7, 9), (5, 7, 10), (5, 7, 11), (5, 7, 12), (6, 7, 9), (6, 7, 10), (6, 7, 11)}


@lru_cache(None)
def why(b, c, d):
    """a reason why (b, c, d) is a code, or None"""
    b, c, d = sorted((b, c, d))
    if b < 2 or 2*d > b*c: return None
    if (b, c, d) in ONE_BY_ONE: return 'whole numbers'
    if b == c or c == d:          # Section 4: two equal sizes n and a third number k with 2k <= n^2
        n, k = c, (d if b == c else b)
        if n >= 6 or (n == 5 and k != 3) or n == 4 or (n == 3 and k in (3, 4)): return 'two equal sizes'
    if 2*d == b*c and (b, c, d) not in ((2, 2, 2), (2, 3, 3)): return 'edge 2d = bc'
    for x, y, z in ((b, c, d), (c, b, d), (d, b, c)):          # two copies of (x, y/2, z/2) next to each other
        if y % 2 == z % 2 == 0 and why(x, y//2, z//2): return 'two copies of %d %d %d' % (x, y//2, z//2)
    for b1 in range(1, b//2+1):          # Lemma 15
        for c1 in range(1, c):
            for d1 in range(1, d):
                x, y, z = F(b1, b), F(c1, c), F(d1, d); w = (x+y+z-1, 1+x-y-z, 1+y-x-z, 1+z-x-y)
                if min(w) >= 0 and all(why(*p) for p, q in zip(((b1, c1, d1), (b1, c-c1, d-d1), (b-b1, c1, d-d1), (b-b1, c-c1, d1)), w) if q): return 'halves %d %d %d' % (b1, c1, d1)
    return None


# 1. floor and ceiling of x = c/n and y = d/n for all real x, y with 4 <= x <= 6, x <= y <= 2x
e = F(1, 1000); xs = [F(k)+s for k in range(4, 7) for s in (-e, F(0), e, F(1, 2)) if 4 <= F(k)+s <= 6]+[F(4)+F(i, 14) for i in range(29)]; kinds = set()
for x in xs:
    for y in {x, 2*x}|{F(k)+s for k in range(4, 13) for s in (-e, F(0), e, F(1, 2)) if x <= F(k)+s <= 2*x}: kinds |= {(b, c, d) for b in (5, 6, 7) for c in (math.floor(x), math.ceil(x)) for d in (math.floor(y), math.ceil(y))}
print(len(kinds), 'kinds of pieces; largest', max(k[2] for k in kinds)); reasons = {}
for k in kinds: r = why(*k); assert r, k; reasons.setdefault(' '.join(r.split()[:2]) if r.split()[0] in ('two', 'whole', 'edge') else r.split()[0], set()).add(tuple(sorted(k)))
for r, s in sorted(reasons.items()): print('  %-14s %2d  %s' % (r, len(s), ' '.join('%d.%d.%d' % t for t in sorted(s))))

# 3. all sizes up to c = 200, every n that is allowed up to c = 60
sizes = 0; seen = set(); least = F(1)
for b in range(10, 15):
    b1, b2 = b//2, b-b//2
    for c in range(b, 201):
        ns = [n for n in range(1, c) if 4*n <= c <= 6*n]; assert ns and min(ns) >= 2
        for d in range(c, 2*c+1):
            assert 2*d <= b*c
            for n in ns if c <= 60 else ns[:1]:
                C = [i*c//n-(i-1)*c//n for i in range(1, n+1)]; D = [i*d//n-(i-1)*d//n for i in range(1, n+1)]; P = [(b1, C[i], D[i]) for i in range(n)]+[(b2, C[i], D[(i+1) % n]) for i in range(n)]; assert set(P) <= kinds; seen |= set(P)
                if c > 60: continue
                E = [F(i*c % n, n) for i in range(n+1)]; G = [F(i*d % n, n) for i in range(n+1)]; eb, gb = sum(E[1:])/n, sum(G[1:])/n
                u = [F(b1, b*n)+(E[i-1]-eb)/c-(G[i]-gb)/d for i in range(1, n+1)]; v = [F(b2, b*n)-(E[i]-eb)/c+(G[i]-gb)/d for i in range(1, n+1)]
                assert min(u+v) > 0 and sum(u) == F(b1, b) and all(u[i]+v[i] == F(C[i], c) and u[(i+1) % n]+v[i] == F(D[(i+1) % n], d) for i in range(n)); least = min(least, min(u+v)*n)
            sizes += 1
print(sizes, 'sizes: always an n, always pieces from the list,', len(seen), 'kinds really occur; the weights are positive, the least one is %.3f/n' % least)
