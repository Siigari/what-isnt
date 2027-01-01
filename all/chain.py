"""CHAIN.  Cut B in two, C and D in n >= 2 blocks each.  Take codes on (B1, Cj, Dj) and (B2, Cj, Dj+1), j around a circle.  Two of these 2n triples never share two blocks,
so the gluing lemma applies as soon as there are weights u_j, v_j > 0 with   sum u = b1/b,   u_j + v_j = c_j/c,   u_j+1 + v_j = d_j+1/d.
With near-equal blocks c_j = [jc/n]-[(j-1)c/n] (d the same way) the solution is u_j = (b1/b)/n + small, small < (1/c + 1/d)/2, so it is positive.
THEOREM.  b <= c <= d and one of (a) b >= 5 and d <= 2b + 2 (the cone), (b) b >= 15 and d <= 2c, (c) 10 (c + d) <= bc.  Then 2 x b x c x d has a code.
Proof of (b): if d > 2b + 2 then c >= b + 2; one chain with n = ceil(2c/b) >= 3. x = c/n lies between b/3 and b/2 and is >= 5 because c(b-10) >= 5b. With s = [x]: d/n <= 2x < 2s + 2 and b/2 <= 1.5 x < 2s + 2, so every piece is in the cone.
Proof of (c): m = max(2, ceil(d/c)), n = max(2, ceil(d/b)).  Chain with B halved, C and D in n; then every piece again with C halved, B and D in m.  What is left are pieces with sizes
near b/2m, c/2n, d/mn.  With g = bc/d these are g/2mu, g/2nu, g/(mu nu) with 1 <= mu, nu <= 1 + c/d <= 2, so the third is between 1 and 2 times each of the others and all are >= bc/(2(c + d)) >= 5: they lie in the cone.
   python chain.py arith     whole numbers: every b <= c <= d with 20 d <= bc, b <= B, c <= C, plus random big ones
   python chain.py states N  builds N random states with the rule alone and measures them"""
import sys, numpy as np; from fractions import Fraction as F
def blocks(x, n): return [j * x // n - (j - 1) * x // n for j in range(1, n + 1)]
def weights(b1, b, c, d, n):
    C, D = blocks(c, n), blocks(d, n); Y = Z = F(0); r = []
    for j in range(n):
        Z += F(D[j], d); r.append(Z - Y); Y += F(C[j], c)
    t = (F(b1, b) - sum(r)) / n; u = [t + x for x in r]; v = [F(C[j], c) - u[j] for j in range(n)]; return C, D, u, v
def rule(b1, b, c, d, n):                       # all marginal conditions, exactly
    C, D, u, v = weights(b1, b, c, d, n)
    return min(u + v) > 0 and sum(u) == F(b1, b) and sum(v) == F(b - b1, b) and all(u[j] + v[j] == F(C[j], c) and u[(j + 1) % n] + v[j] == F(D[(j + 1) % n], d) for j in range(n))
def cone(t): return min(t) >= 5 and max(t) <= 2 * min(t) + 2
def two(x, n): return {x // n, -(-x // n)}
def theorem(b, c, d, full=False):
    m, n = max(2, -(-d // c)), max(2, -(-d // b)); P = [(x, y, z) for x in two(b, 2) for y in two(c, n) for z in two(d, n)]
    if not all(cone((p, q, r)) for x, y, z in P for p in two(x, m) for q in two(y, 2) for r in two(z, m)): return False
    return not full or (rule(b // 2, b, c, d, n) and all(rule(y // 2, y, x, z, m) for x, y, z in P))
def partb(b, c, d, full=False):
    if d <= 2 * b + 2: return True
    n = -(-2 * c // b); ok = n >= 3 and all(cone((x, y, z)) for x in two(b, 2) for y in two(c, n) for z in two(d, n)); return ok and (not full or rule(b // 2, b, c, d, n))
def arithb(B, C):
    k = bad = 0
    for b in range(15, B + 1):
        for c in range(b, C + 1):
            for d in range(c, 2 * c + 1): k += 1; bad += not partb(b, c, d, (b * 7 + c * 5 + d) % 97 == 0)
    print('part (b): all sizes with 15 <= b <= %d, c <= %d, d <= 2c: %d, bad: %d (weights in exact fractions for every 97th)' % (B, C, k, bad)); return bad
def arith(B, C):
    k = bad = 0
    for b in range(20, B + 1):
        for c in range(b, C + 1):
            for d in range(c, b * c // 10 - c + 1): k += 1; bad += not theorem(b, c, d)
    print('all sizes with 10(c + d) <= bc, b <= %d, c <= %d: %d, pieces outside the cone: %d' % (B, C, k, bad)); rng = np.random.default_rng(1); w = 0
    for _ in range(1500):
        b = int(np.exp(rng.uniform(np.log(20), np.log(4000)))); c = int(b * np.exp(rng.uniform(0, 3))); hi = b * c // 10 - c
        if hi < c: continue
        d = int(rng.integers(c, hi + 1)) if rng.random() < .5 else hi - int(rng.integers(0, min(5, hi - c + 1)))
        if hi < c or max(d // b, d // c) > 400: continue
        w += 1
        if not theorem(b, c, d, True): print('FAILS', b, c, d); bad += 1
    print('random big ones with the weights in exact fractions:', w, '| bad in total:', bad); return bad
def states(N):
    import build; from family import off; from check_base import S; rng = np.random.default_rng(5); worst = 0; done = []; build.S = S; import os
    old = build.known
    def known(t):
        z = 'seeds/z-2-%d-%d-%d.npy' % t
        if os.path.exists(z): w = np.load(z); return (w / np.linalg.norm(w)).reshape((2,) + t)
        return old(t)
    build.known = known; base0 = build.base; build.base = lambda *t: base0(*t) or os.path.exists('seeds/z-2-%d-%d-%d.npy' % tuple(sorted(t)))
    def glue(b1, b, c, d, n, piece):
        C, D, u, v = weights(b1, b, c, d, n); z = np.zeros((2, b, c, d), complex); cs = np.cumsum([0] + C); ds = np.cumsum([0] + D)
        for j in range(n):
            z[:, :b1, cs[j]:cs[j + 1], ds[j]:ds[j + 1]] = np.sqrt(float(u[j])) * piece(b1, C[j], D[j]); k = (j + 1) % n
            z[:, b1:, cs[j]:cs[j + 1], ds[k]:ds[k + 1]] = np.sqrt(float(v[j])) * piece(b - b1, C[j], D[k])
        return z
    while len(done) < N:
        b = int(rng.integers(20, 42)); c = int(rng.integers(b, 64)); hi = b * c // 20
        if hi < c: continue
        d = int(rng.integers(c, hi + 1))
        if 2 * b * c * d > 420000: continue
        m, n = max(2, -(-d // c)), max(2, -(-d // b)); second = lambda x, y, w: glue(y // 2, y, x, w, m, lambda q, p, r: build.make(p, q, r).transpose(0, 2, 1, 3)).transpose(0, 2, 1, 3)
        try: z = glue(b // 2, b, c, d, n, second)
        except ValueError as e: print('  piece', e, 'needs another pattern, skipped', (b, c, d)); continue
        e = off(z); worst = max(worst, e); done.append((b, c, d)); print('  2 x %d x %d x %d  m=%d n=%d  off by %.0e' % (b, c, d, m, n, e), flush=True)
    print(len(done), 'states, worst %.0e' % worst)
if __name__ == '__main__':
    if sys.argv[1] == 'arith': a = [int(x) for x in sys.argv[2:4]] or [60, 120]; sys.exit(1 if arithb(*a) + arith(*a) else 0)
    else: n = int(sys.argv[2]); sys.argv = sys.argv[:1]; states(n)
