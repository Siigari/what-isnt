"""The finite part of the theorem, integers only. Codes known to start with: the formulas (2 x b x c x c: family.py, the cube 2334), and the ones proven in whole numbers (seeds/log-*.txt with PROVEN, 459 from seed459.py,
and the older ones of the paper). Then everything with 5 <= b <= c <= d <= 2b + 2, b <= 10 has to come out of gluing. Prints how each one is made."""
import re, glob, itertools, numpy as np, sys; from glue import base, level, allowed, hit222, hit3, hit4
P = {tuple(map(int, m.groups())) for f in glob.glob('seeds/log-*.txt') for m in re.finditer(r'^2 (\d+) (\d+) (\d+) PROVEN', open(f).read(), re.M)} | ({(4, 5, 9)} if len(sys.argv) < 2 else set()); M = 24; print('whole-number proofs of small codes:', len(P)); per = lambda t: set(itertools.permutations(t))
S = np.zeros((M + 1,) * 3, np.bool_); L = {}; how = {}
for b in range(2, M + 1):
    for c in range(b, M + 1):
        for d in range(c, min(M, b * c // 2) + 1):
            if base(b, c, d) or (b, c, d) in P: how[b, c, d] = 'formula' if base(b, c, d) and (b == c or c == d) and (b, c, d) != (3, 5, 5) else 'whole numbers'; [S.__setitem__(t, True) for t in per((b, c, d))]
            else: L.setdefault(b + c + d, []).append((b, c, d))
for s in sorted(L):
    T = np.array(L[s], np.int64); out = np.zeros(len(T), np.int64); level(S, T, out)
    for t, h in zip(L[s], out):
        if h: how[t] = 'glued %d' % h; [S.__setitem__(q, True) for q in per(t)]
for lo in (4, 5):
    W = [(b, c, d) for b in range(lo, 2 * lo + 1) for c in range(b, M + 1) for d in range(c, min(M, 2 * b + 2, b * c // 2) + 1)]; bad = [t for t in W if not S[t]]; from collections import Counter
    print('smallest from', lo, 'to', 2 * lo, ', biggest at most 2 x smallest + 2 (and twice the biggest at most the product of the others):', len(W), 'sizes, missing', len(bad), bad[:12], dict(Counter(how.get(t, 'missing').split()[0] for t in W)))
