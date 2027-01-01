"""Close to the edge 2d = bc: E = bc - 2d cells' worth of room is empty, 20 c/b <= E <= 4c, b >= 80  (Theorem 3 (c), second part).
Two or three partners (h = 2, 3) run along diagonals. Their emptiness is an average over sliding intervals, so every row gets E/b and every column E/c, exactly, for all b, c.
E even: E = 2A.  E odd: E = 2A + 3B with B odd.  Everything is a fraction and nothing is searched; the diagonals are chosen one after another.
    python sliding.py check N seed b0 b1     N random sizes with b0 <= b <= b1, all in fractions
    python sliding.py state b c E            builds the state on 2 x b x c x (bc-E)/2 and measures it (small b work, too, if a diagonal is left)
    python sliding.py table                  the 5 x 6 table in the paper: checks it and builds the state on 2 x 5 x 6 x 14"""
import sys, numpy as np; from fractions import Fraction as Q; from math import floor, ceil; from diagonals import horn, I4, miss
def plan(b, c, E):
    """list of families (h, [e_1, ..., e_N]): h partners for each e, h * (sum of e) in total"""
    fam = []; A = E
    if E % 2: B = ceil(Q(2 * c, b)); B += B % 2 == 0; fam.append((3, [1] * B)); A = E - 3 * B
    A //= 2; g = Q(c, A); e0 = ceil(Q(b, 8) / g); N = -(-A // e0); fam.append((2, [e0] * (N - 1) + [A - (N - 1) * e0])); return fam
def q2(z): return z * z / 2 if z > 0 else Q(0)
def paths(b, c, E):
    """sets T = (first column, length, diagonal) with their emptiness; None if a diagonal cannot be chosen"""
    out = []; used = {}; most = 0
    for h, es in plan(b, c, E):
        A = sum(es); g = Q(c, A); M = Q(b, h); x = Q(0); kap = [floor(l * M) for l in range(h)]
        for e in es:
            l = e * g; sets = []
            for lam in range(h):
                X = x + lam * M - kap[lam]; s0 = floor(X); s1 = ceil(X + l + M); n = s1 - s0; n += (e - n) % 4
                Z = lambda y: q2(y - X) - q2(y - X - l) - q2(y - X - M) + q2(y - X - l - M)
                eps = [(Z(Q(s + 1)) - Z(Q(s))) / g / M for s in range(s0, s0 + n)]; sets.append((s0, n, kap[lam], eps))
            bad = set()                                                   # forbidden diagonals for this group
            for s0, n, k, _ in sets:
                for s in range(s0, s0 + n):
                    for r in used.get(s % c, ()): bad.add((r - s - k) % b)
            most = max(most, len(bad)); free = [v for v in range(b) if v not in bad]
            if not free: return None, most
            v = free[0]
            for s0, n, k, eps in sets:
                for s in range(s0, s0 + n): used.setdefault(s % c, set()).add((s + v + k) % b)
                out.append(([((s + v + k) % b, s % c) for s in range(s0, s0 + n)], eps, e))
            x += l
    return out, most
def check(b, c, E, out):
    row = [Q(0)] * b; col = [Q(0)] * c; seen = set(); ok = True; cells = 0
    for T, eps, e in out:
        ok &= len(T) <= b and len(set(r for r, s in T)) == len(T) == len(set(s for r, s in T)) and sum(eps) == e and (len(T) - e) % 4 == 0 and all(0 <= z <= 1 for z in eps); cells += len(T)
        for (r, s), z in zip(T, eps): ok &= (r, s) not in seen; seen.add((r, s)); row[r] += z; col[s] += z
    ok &= all(z == Q(E, b) for z in row) and all(z == Q(E, c) for z in col); left = b * c - cells; d = (b * c - E) // 2; ok &= (left - 2 * d) % 4 == 0 and left - 6 * (d % 2) >= 4 * c
    return ok
def colour(edges, K):                                                    # proper edge colouring with K colours, all classes of equal size (bipartite graph)
    col = {}; at = {}
    def put(e, k): col[e] = k; at[('r', e[0], k)] = e; at[('s', e[1], k)] = e
    def cut(e): k = col.pop(e); del at[('r', e[0], k)]; del at[('s', e[1], k)]
    def flip(e0, i, j):                                                  # swap colours i, j on the component of e0
        comp = {e0}; stack = [e0]
        while stack:
            e = stack.pop()
            for v in (('r', e[0]), ('s', e[1])):
                for k in (i, j):
                    f = at.get((*v, k))
                    if f and f not in comp: comp.add(f); stack.append(f)
        old = [(e, col[e]) for e in comp]
        for e, _ in old: cut(e)
        for e, k in old: put(e, i + j - k)
    for e in edges:
        i = next(k for k in range(K) if ('r', e[0], k) not in at); j = next(k for k in range(K) if ('s', e[1], k) not in at)
        if ('s', e[1], i) in at: flip(at[('s', e[1], i)], i, j)
        put(e, i)
    size = lambda: np.bincount(list(col.values()), minlength=K); m = len(edges) // K; assert m * K == len(edges)
    while True:
        s = size(); hi = int(np.argmax(s)); lo = int(np.argmin(s))
        if s[hi] == s[lo]: break
        seen = set()
        for e in [e for e in col if col[e] == hi]:                        # a component with one more edge of colour hi
            comp = {e}; stack = [e]
            while stack:
                x = stack.pop()
                for v in (('r', x[0]), ('s', x[1])):
                    for k in (hi, lo):
                        f = at.get((*v, k))
                        if f and f not in comp: comp.add(f); stack.append(f)
            if sum(1 if col[x] == hi else -1 for x in comp) == 1: flip(e, hi, lo); break
        else: raise RuntimeError('stuck')
    out = [[] for _ in range(K)]
    for e, k in col.items(): out[k].append(e)
    return out
def block(w):                                                            # weights with sum 4k on cells of a matching: spin up, spin down as arrays (cells, copies)
    m = int(round(sum(w))); a = horn(list(w)); S = [1j * np.kron(np.eye(m // 4), x) for x in I4]; P = (np.eye(m) + S[2]) / 2; l, u = np.linalg.eigh(P); up = u[:, l > .5]; dn = (S[0] - 1j * S[1]) / 2 @ up
    return np.stack([a @ up, a @ dn])
def six(n=6):                                                            # full matching of 6 cells, 3 copies, constant weight 1
    f = n // 2; e = np.exp(2j * np.pi / n); r = np.arange(n)[:, None]; k = np.arange(f); return np.stack([e ** (2 * k * r), np.exp(2j * np.pi * k / f) * e ** ((2 * k + 1) * r)]) / n ** .5
def build(b, c, d, parts):                                               # parts: list of (cells, weights)
    W = np.zeros((2, d, b, c), complex); at = 0
    for cells, w in parts:
        r, s = map(np.array, zip(*cells)); V = six(len(cells)) if round(sum(w)) % 4 else block(w); f = V.shape[2]; W[:, at:at + f, r, s] = V.transpose(0, 2, 1); at += f
    assert at == d, (at, d); return W / (2 * d) ** .5
def finish(b, c, d, parts):                                            # the rest of the grid is full: rook sets of four cells, and one of six if d is odd
    used = {x for T, _ in parts for x in T}; full = [(r, s) for r in range(b) for s in range(c) if (r, s) not in used]; parts = [p for p in parts if round(float(sum(p[1])))]
    if d % 2:
        m = []
        for r, s in full:
            if all(r != u and s != v for u, v in m): m.append((r, s))
            if len(m) == 6: break
        assert len(m) == 6; parts.append((m, [1] * 6)); full = [x for x in full if x not in m]
    return parts + [(m, [1] * 4) for m in colour(full, len(full) // 4)]
TABLE = ["5 1' e b c d", "d 4 2' a e c", "e d 3 3' a b", "b c d 2 4' a", "a b c e 1 5'"]
if __name__ == '__main__':
    if sys.argv[1] == 'check':
        N, seed, b0, b1 = map(int, sys.argv[2:6]); rng = np.random.default_rng(seed); n = no = top = odd = 0
        while n < N:
            b = int(rng.integers(b0, b1 + 1)); c = b + int(rng.integers(0, 4)) if rng.random() < .3 else int(rng.integers(b, 5 * b)); lo = ceil(Q(20 * c, b)); E = int(rng.integers(lo, 4 * c + 1) if rng.random() < .5 else rng.integers(lo, lo + 12)); E += (E - b * c) % 2
            if E > 4 * c: continue
            out, most = paths(b, c, E); n += 1; top = max(top, most); odd += E % 2
            if out is None or not check(b, c, E, out): no += 1; print('BAD', b, c, E, 'no diagonal left' if out is None else 'check')
        print('%d sizes (%d with E odd), b = %d ... %d, bad: %d, at most %d diagonals forbidden' % (N, odd, b0, b1, no, top))
    elif sys.argv[1] == 'state':
        b, c, E = map(int, sys.argv[2:5]); d = (b * c - E) // 2; out, most = paths(b, c, E)
        if out is None: sys.exit('no diagonal left')
        ok = check(b, c, E, out); parts = finish(b, c, d, [(T, [1 - z for z in eps]) for T, eps, e in out]); print('2 x %d x %d x %d   empty %d   fractions %s   %d rook sets   AB, AC, AD off by %.0e' % (b, c, d, E, 'ok' if ok else 'BAD', len(parts), miss(build(b, c, d, parts))))
    else:
        g = [r.split() for r in TABLE]; sets = {}
        for r in range(5):
            for s in range(6): x = g[r][s]; k = x if x.isalpha() else 'tick' if x.endswith("'") else 'bold'; sets.setdefault(k, []).append(((r, s), Q(0) if x.isalpha() else Q(int(x.strip("'")), 15)))
        eps = {x: z for v in sets.values() for x, z in v}; ok = all(sum(eps[r, s] for s in range(6)) == Q(2, 5) for r in range(5)) and all(sum(eps[r, s] for r in range(5)) == Q(2, 6) for s in range(6))
        for k, v in sets.items(): ok &= len({r for (r, s), _ in v}) == len({s for (r, s), _ in v}) == len(v) and sum(1 - z for _, z in v) == 4
        print('table 2 x 5 x 6 x 14: rows, columns and %d rook sets %s, AB, AC, AD off by %.0e' % (len(sets), 'ok' if ok else 'BAD', miss(build(5, 6, 14, [([x for x, _ in v], [1 - z for _, z in v]) for v in sets.values()]))))
