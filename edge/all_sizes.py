"""Theorem 3 (c) for b >= 12, size by size: every b from LO to HI, c <= TOP and c <= d < bc/2. Which part of the proof settles it, and do the inequalities of that part hold?  Whole numbers only.  Lucy, 12-31.
python all_sizes.py LO HI TOP"""
import sys; sys.path.insert(0, '.')
from collections import Counter
from functools import lru_cache
import edge2; from edge2 import enough, steps, simple, fat, three, aligned, choice, wider, case, ymin, good
from count import rule, sec3, sec4
FOUR = {(12, 13, 4), (12, 14, 4), (12, 15, 4), (14, 15, 4)}          # Step 3, cut one by one (cut.py list)
TABLES = {(12, 4, 4), (12, 4, 5), (13, 3, 6), (13, 4, 4), (14, 4, 4), (14, 4, 5), (14, 6, 3), (15, 3, 6), (15, 4, 4), (16, 4, 5), (17, 5, 4), (18, 8, 3), (19, 4, 6), (19, 6, 4), (22, 10, 3), (23, 7, 4), (25, 3, 10), (25, 5, 6)}          # Step 4 (tables.py)
def diag(b, c, N): p, q = min(b, N), max(b, N); return [(p - m, p) for m in steps(b*N - c, q)]
def step3(b, c, E):
    N = E//2
    if b % 2 == 0 and b*N - c >= max(b, N):
        p, q = min(b, N), max(b, N); C = diag(b, c, N); M = b*(c - N); D = max(c - N, max(b*a - p for a, _ in C)); y = min(ymin(p, q, b*N - c)); return good(b - 2) and M >= 5*D + 1 and D >= 5 and 2*N*(y[1] - y[0]) <= c*y[1]
    return enough(b, c, E, [1]*b, diag(b, c, E))[0] or (b, c, E) in FOUR
def step4(b, E, x):
    c = b*E - x; k = case(b, E, x)
    if k == 'a': return enough(b, c, E, [1]*b, simple(b, E, x))[0]
    if k == 'd': return aligned(b, E, x, *choice(b, E, x))[0] or wider(b, E, x) is not None or (b, E, x) in TABLES
    return (enough(b, c, E, *(fat(b, E, x) if k == 'b' else three(b, x)))[0] or (b, E, x) in CUT) or (b, E, x) in TABLES
def part(b, c, d):
    E = b*c - 2*d; x = b*E - c
    if d <= 2*c: return '(b)'
    if 2*d <= (b - 4)*c: return '(c), first part'
    if E >= (c if b % 2 else 2*c): return 'Step 1'
    if E >= (c - b + 1 if b % 2 else 2*(c - b) + 4): return 'Step 2'
    if x < 0: return 'nothing'
    if x >= max(b, E): return 'Step 3' if step3(b, c, E) else 'OPEN'
    if not rule(b, c, 2*d): return 'nothing'
    if c <= b*b: return 'Step 4' if step4(b, E, x) else 'OPEN'
    if x == 0: return 'Step 5' if (b - 6)*(c - E) >= 3*E + 1 else 'OPEN'
    return 'Step 5' if (sec3(b, c, E, x) if E < 6*x else sec4(b, E, x))[0] else 'OPEN'
if __name__ == '__main__':
    lo, hi, top = map(int, sys.argv[1:4]); N = Counter()
    CUT = {(b, E, x) for k, b, E, x in edge2.last(12, 30)[1] if k in 'bc'} if lo <= 30 else set()          # Step 4, cut one by one (cut.py list)
    for b in range(lo, hi + 1):
        for c in range(b, top + 1):
            for d in range(c, (b*c - 1)//2 + 1): p = part(b, c, d); N[p] += 1; assert (p != 'nothing') == rule(b, c, 2*d), (b, c, d, p)
    print('b = %d ... %d, c <= %d:' % (lo, hi, top), dict(N), '| allowed: %d, open: %d' % (sum(v for k, v in N.items() if k != 'nothing'), N['OPEN']))
