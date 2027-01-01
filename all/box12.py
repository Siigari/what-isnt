"""Every 2 x b x c x d with 2 <= b <= c <= d <= 12: does an AME state exist, and why. Prints the counts, writes box12.txt."""
import sys, re, glob, itertools, numpy as np; M = 12; sys.argv = ['x', str(M)]
from glue import base, level; from holes import allowed; from collections import Counter
whole = {tuple(map(int, m.groups())) for f in glob.glob('seeds/log-*.txt') for m in re.finditer(r'^2 (\d+) (\d+) (\d+) PROVEN', open(f).read(), re.M)} | {(4, 5, 9), (3, 7, 9), (4, 6, 11), (3, 6, 9)}
per = lambda t: set(itertools.permutations(t)); S = np.zeros((M + 1,) * 3, np.bool_); L = {}; how = {}
for b in range(2, M + 1):
    for c in range(b, M + 1):
        for d in range(c, min(M, b * c // 2) + 1):
            t = (b, c, d)
            if base(b, c, d) or t in whole: how[t] = 'formula (two equal sizes)' if (b == c or c == d) and t not in ((3, 3, 4), (3, 5, 5)) else 'explicit state' if t == (3, 3, 4) else 'whole numbers'; [S.__setitem__(q, True) for q in per(t)]
            else: L.setdefault(b + c + d, []).append(t)
for s in sorted(L):
    T = np.array(L[s], np.int64); out = np.zeros(len(T), np.int64); level(S, T, out)
    for t, h in zip(L[s], out):
        if h: how[t] = 'glued'; [S.__setitem__(q, True) for q in per(t)]
HOLE = {(2, 2, 2), (2, 2, 3), (2, 3, 3), (2, 3, 5), (2, 2, 6), (2, 2, 5), (2, 3, 9), (2, 3, 7)}; SPIN = {(3, 3, 3), (3, 3, 9), (3, 4, 3), (3, 4, 4), (3, 4, 6), (3, 4, 12), (3, 5, 3), (3, 5, 5), (3, 5, 15), (4, 4, 4), (4, 4, 8), (4, 4, 16)}
R = {}
for b in range(2, M + 1):
    for c in range(b, M + 1):
        for d in range(c, M + 1):
            t = (b, c, d); n = b * c; r = None
            if t in HOLE: assert allowed(*t); r = 'hole'
            elif not allowed(*t): r = 'not allowed'
            elif d >= 2 * n: r = 'trivial'
            elif d == n: r = 'd = bc'
            elif 2 * d == n: r = '2d = bc'
            elif 2 * d < n: r = how.get(t)
            else:                                                       # a spin with N levels
                N = n // abs(d - n); assert n % abs(d - n) == 0
                if b == 2: r = 'two qubits'
                elif (b, c, N) in SPIN: r = 'spin, whole numbers'
                elif b >= 4: r = 'dominoes'
                elif N == 3: r = 'spin, sum of smaller ones'
            assert r, t; R[t] = r
C = Counter(R.values()); print(len(R), 'systems |', dict(C)); no = C['hole'] + C['not allowed']; print('exist:', len(R) - no, '| do not:', no, '=', C['not allowed'], 'not allowed +', C['hole'], 'holes')
print('explicit or in whole numbers, not used elsewhere:', [t for t, r in R.items() if r in ('whole numbers', 'spin, whole numbers', 'explicit state')])
open('box12.txt', 'w').write('\n'.join('2 x %d x %d x %d  %s' % (*t, r) for t, r in R.items()) + '\n')
