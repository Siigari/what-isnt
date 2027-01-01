"""Does everything together cover b >= 12?  For every b, c <= TOP and c <= d < bc/2: the test for the one grouping B, C, AD, the test for all groupings, and which part of the proof takes the size.  Lucy, 12-31.
python cover.py LO HI TOP"""
import sys
from math import gcd
from collections import Counter
from count import rule
def allowed(b, c, d):                            # every way of making three groups out of 2, b, c, d, none larger than the product of the other two
    for g in ((2*b, c, d), (2*c, b, d), (2*d, b, c), (b*c, 2, d), (b*d, 2, c), (c*d, 2, b)):
        x, y, z = sorted(g)
        if z <= x*y and not rule(x, y, z): return False
    return True
def part(b, c, d):
    E = b*c - 2*d; x = b*E - c
    if d <= 2*c: return '(b)'
    if 2*d <= (b - 4)*c: return '(c) first part'
    if b % 2 and E >= c: return 'step 1'
    if b % 2 == 0 and E >= 2*c: return 'step 1'
    if b % 2 and E >= c - b + 1: return 'step 2'
    if b % 2 == 0 and E >= 2*(c - b) + 4: return 'step 2'
    if x >= max(b, E): return 'Theorem I'
    if x < 0: return 'impossible'
    return 'Theorem II' if c <= b*b else 'Theorem III'
N = Counter(); lo, hi, top = map(int, sys.argv[1:])
for b in range(lo, hi + 1):
    for c in range(b, top + 1):
        for d in range(c, (b*c - 1)//2 + 1):
            one, al, p = rule(b, c, 2*d), allowed(b, c, d), part(b, c, d); assert one == al, (b, c, d); N[p, al] += 1
            if p not in ('Theorem II', 'Theorem III'): assert al == (p != 'impossible'), (b, c, d, p)
print('b = %d ... %d, c <= %d:' % (lo, hi, top), dict(N))
