"""Gluing. A code (b,c,d): a perfect knot of a two-level A with b, c, d where A is even together with each of the three (possible only if 2 max <= product of the other two).
LEMMA. Cut B, C, D into blocks and take codes on some block triples, so that two different triples never share two blocks. Then all cross terms vanish, and sum sqrt(p_i) |code i> is a code if the p_i on the triples of
each block add up to size of block / size of the whole. Two blocks each: triples 111, 122, 212, 221 with p111 = (x+y+z-1)/2, p122 = (1+x-y-z)/2, ... for x = b1/b, y = c1/c, z = d1/d.
Three D blocks: cells 11 and 22 share one, 12 and 21 have their own. Four: every cell its own. Start: everything already proven. Question: which sizes follow?"""
import numpy as np, sys; from numba import njit, prange
M = int(sys.argv[1]) if len(sys.argv) > 1 else 24
def lme(a, b, c):
    while True:
        a, b, c = sorted((a, b, c))
        if c > a * b: return False
        if c == a * b or a == 0: return True
        if a == 1: return b == c
        if 2 * c <= a * b: return a >= 3 or b == c
        c = a * b - c
def allowed(b, c, d): b, c, d = sorted((b, c, d)); return b >= 2 and 2 * d <= b * c and (2 * d == b * c or lme(b, c, b * c - 2 * d)) and lme(2 * c, b, d) and lme(2 * b, c, d) and lme(b, c, d) and (b, c, d) not in ((2, 2, 2), (2, 3, 3))
def base(b, c, d):
    b, c, d = sorted((b, c, d))
    if 2 * d > b * c: return False
    for x, y, z in ((b, c, d), (c, b, d), (d, b, c)):
        if y == z and 2 * x <= y * y and (y >= 4 or (x, y) in ((3, 3), (4, 3))): return True             # 2 x b x c x c, family.py, the cube, 2355
    return (b, c, d) in {(3, 4, 5), (3, 4, 6), (3, 5, 6), (3, 6, 7), (4, 5, 6), (4, 5, 7), (4, 6, 7), (5, 6, 7)}
@njit(cache=True)
def hit222(S, b, c, d):                        # two blocks each. flipping two of the three cuts gives the same pattern, so b1 >= b2 and c1 >= c2 is enough
    N = b * c * d
    for b1 in range((b + 1) // 2, b + 1):
        b2 = b - b1
        for c1 in range((c + 1) // 2, c + 1):
            c2 = c - c1
            for d1 in range(1, d):
                d2 = d - d1; x, y, z = b1 * c * d, c1 * b * d, d1 * b * c; p1, p2, p3, p4 = x + y + z - N, N + x - y - z, N + y - x - z, N + z - x - y
                if p1 < 0 or p2 < 0 or p3 < 0 or p4 < 0: continue
                if (p1 == 0 or S[b1, c1, d1]) and (p2 == 0 or (c2 > 0 and S[b1, c2, d2])) and (p3 == 0 or (b2 > 0 and S[b2, c1, d2])) and (p4 == 0 or (b2 > 0 and c2 > 0 and S[b2, c2, d1])): return True
    return False
@njit(cache=True)
def hit3(S, b, c, d):                          # d in three blocks: ds shared by cells 11 and 22, d2 in 12, d3 in 21
    for b1 in range(2, b - 1):
        for c1 in range(2, c - 1):
            t = (b1 * c - c1 * b) * d
            if t % (b * c): continue
            t //= b * c
            for d2 in range(max(0, t), d - 1):
                d3 = d2 - t; ds = d - d2 - d3
                if ds < 0: break
                p11, p22 = b1 * d - d2 * b, (b - b1) * d - d3 * b
                if p11 < 0 or p22 < 0: continue
                if (p11 == 0 or (ds > 1 and S[b1, c1, ds])) and (p22 == 0 or (ds > 1 and S[b - b1, c - c1, ds])) and (d2 == 0 or (d2 > 1 and S[b1, c - c1, d2])) and (d3 == 0 or (d3 > 1 and S[b - b1, c1, d3])): return True
    return False
@njit(cache=True)
def hit4(S, b, c, d):                          # d in four blocks, every cell its own
    for b1 in range(2, b - 1):
        if (d * b1) % b: continue
        for c1 in range(2, c - 1):
            if (d * c1) % c: continue
            for e in range(0, d + 1):
                e12, e21 = d * b1 // b - e, d * c1 // c - e; e22 = d - e - e12 - e21
                if e12 < 0 or e21 < 0 or e22 < 0: continue
                if (e == 0 or (e > 1 and S[b1, c1, e])) and (e12 == 0 or (e12 > 1 and S[b1, c - c1, e12])) and (e21 == 0 or (e21 > 1 and S[b - b1, c1, e21])) and (e22 == 0 or (e22 > 1 and S[b - b1, c - c1, e22])): return True
    return False
@njit(cache=True, parallel=True)
def level(S, T, out):
    for k in prange(len(T)):
        b, c, d = T[k]
        out[k] = 1 if hit222(S, b, c, d) else 2 if hit3(S, b, c, d) or hit3(S, b, d, c) or hit3(S, c, d, b) else 3 if hit4(S, b, c, d) or hit4(S, b, d, c) or hit4(S, c, d, b) else 0
if __name__ == '__main__':
    import time; t0 = time.time(); lo = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    S = np.zeros((M + 1,) * 3, np.bool_); L = {}
    for b in range(2, M + 1):
        for c in range(b, M + 1):
            for d in range(c, min(M, b * c // 2) + 1):
                if base(b, c, d):
                    for t in ((b, c, d), (b, d, c), (c, b, d), (c, d, b), (d, b, c), (d, c, b)): S[t] = True
                else: L.setdefault(b + c + d, []).append((b, c, d))
    for s_ in sorted(L):
        T = np.array(L[s_], np.int64); out = np.zeros(len(T), np.int64); level(S, T, out)
        for (b, c, d), h in zip(L[s_], out):
            if h:
                for t in ((b, c, d), (b, d, c), (c, b, d), (c, d, b), (d, b, c), (d, c, b)): S[t] = True
    np.save('S%d.npy' % M, S); from collections import Counter
    miss = [t for v in L.values() for t in v if not S[t] and allowed(*t)]; bad = [t for v in L.values() for t in v if S[t] and not allowed(*t)]
    print('sizes up to', M, '| missing', len(miss), '| covered but forbidden (must be 0):', len(bad), bad[:5], '| %.0f s' % (time.time() - t0)); print('missing by smallest size:', dict(sorted(Counter(t[0] for t in miss).items())))
    big = [t for t in miss if t[0] >= 11]; print('smallest size 11 or more:', len(big), sorted(big)[:40]); print('largest distance to the edge bc - 2d among the missing, by smallest size:', {b: max(t[0] * t[1] - 2 * t[2] for t in miss if t[0] == b) for b in sorted({t[0] for t in miss})})
