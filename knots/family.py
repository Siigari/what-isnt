"""THEOREM (12-30, from Mara's 16 terms and the one-line formula). Let 2 <= b and 2b <= c^2. A perfect knot 2 x b x c x c exists, except 2x2x2x2 and 2x2x3x3.
All of them are written down here except 2x4x3x3 (the cube) and 2x3x5x5 (integer proof, exact_cert.py).
X = shift, Z = clock on c levels, w = e^(2 pi i/c), O(g) = X^x Z^y for g = (x, y), |M>> = sum M_ij |i>|j>. Choose b pairs (g, g + v), all 2b points of the c x c grid different, in groups. A group has one step v: (0,1), (1,0), or (0,2) for c = 4. State:
    1/sqrt(2bc) sum_k  |k> ( |0> beta_k |O(g_k)>>  +  |1> |O(g_k + v_k)>> )
AB: the 2b operators are different clock-shift operators, so orthogonal: even.   A alone and the diagonal parts: every O is unitary: even.
AC: cross term sum_k conj(beta_k) O(g_k + v_k) O(g_k)^+ .   AD: cross term sum_k conj(beta_k) O(g_k)^+ O(g_k + v_k) .  For v = (0,s): O(g+v) O(g)^+ = w^(-s x) Z^s and O(g)^+ O(g+v) = Z^s. For v = (1,0): X and w^(-+y) X.
So, group by group, both are one fixed operator times a sum of conj(beta_k) with phases that are the same for all pairs on one line along v.
So a group is fine if (I) all its pairs lie on one line along v and the betas add up to 0: any size s >= 2, betas = the s-th roots of 1; or (II), for v = (0,1), one pair on each of the c lines x = m, betas w^m, c >= 3: the two sums are sum w^(-m) = 0 and sum w^(-2m) = 0.
c = 4: v = (0,2); the lines x = 0, 2 give the same phase, so do 1, 3: two groups with room for 4 pairs each: b = 2..8.
c = 5: b even: groups of 2 on the lines x = const; b odd >= 5: one group (II) on the rows y = 0, 1, then groups of 2 on the rows y = 2, 3, 4.
c >= 6: groups on the lines x = const, room for floor(c/2) >= 3 pairs each, so every b from 2 to c floor(c/2). c odd leaves the row y = 0 free: r = 2 .. (c-1)/2 more pairs fit there, and for one more pair take one away from a column first."""
import numpy as np
def split(b, hi):
    n = -(-b // hi); q, r = divmod(b, n); return [q + (i < r) for i in range(n)]
def plan(b, c):                               # list of groups (v, points g, betas)
    root = lambda s: [np.exp(2j * np.pi * i / s) for i in range(s)]
    if b < 2 or 2 * b > c * c or c < 4 or (b, c) == (3, 5): return None
    if c == 4:
        L = [[(x + s, y) for s in (0, 2) for y in (0, 1)] for x in (0, 1)]; return [((0, 2), l[:s], root(s)) for l, s in zip(L, split(b, 4))]
    col = lambda x: [(x, 2 * i + 1) for i in range(c // 2)] if c % 2 else [(x, 2 * i) for i in range(c // 2)]; row = lambda y, s: ((1, 0), [(2 * i, y) for i in range(s)], root(s))
    if c == 5 and b % 2 and b < 12: w = np.exp(2j * np.pi / 5); return [((0, 1), [(x, 0) for x in range(5)], [w ** x for x in range(5)])] + [row(2 + i, 2) for i in range((b - 5) // 2)]
    h = c // 2; full = c * h; extra = max(0, b - full); extra = 2 if extra == 1 else extra; n = b - extra
    parts = [2] * (n // 2) if c == 5 else split(n, h); return [((0, 1), col(x)[:s], root(s)) for x, s in enumerate(parts)] + ([row(0, extra)] if extra else [])
def state(b, c):
    X = np.roll(np.eye(c), 1, 0); Z = np.diag(np.exp(2j * np.pi * np.arange(c) / c)); mp = np.linalg.matrix_power; O = lambda x, y: mp(X, x % c) @ mp(Z, y % c); P = plan(b, c)
    if P is None: return None
    z = np.zeros((2, b, c, c), complex); k = 0; seen = set()
    for v, gs, be in P:
        for g, x in zip(gs, be): h = ((g[0] + v[0]) % c, (g[1] + v[1]) % c); assert g not in seen and h not in seen and g != h; seen |= {g, h}; z[0, k] = x * O(*g); z[1, k] = O(*h); k += 1
    assert k == b; return z / np.sqrt(2 * b * c)
def off(z):
    A, b, c, d = z.shape; f = lambda M: np.abs(M @ M.conj().T - np.eye(len(M)) / len(M)).max(); return max(f(z.reshape(2 * b, -1)), f(z.transpose(0, 2, 1, 3).reshape(2 * c, -1)), f(z.transpose(0, 3, 1, 2).reshape(2 * d, -1)))
if __name__ == '__main__':
    import sys; n, worst, miss = 0, 0, []
    for c in range(2, 13):
        for b in range(2, c * c // 2 + 1):
            z = state(b, c)
            if z is None: miss.append('2x%dx%dx%d' % (b, c, c)); continue
            n += 1; worst = max(worst, off(z))
    print(n, 'knots 2 x b x c x c written down, every c up to 12 and every b with 2b <= c^2, biggest miss %.0e' % worst); print('not covered:', miss)
    T = '2355 2356 2366 2367 2377 2444 2445 2446 2455 2456 2457 2466 2467 2477 2555 2556 2557 2566 2567 2577 2666 2667 2677 2777 2344 2345 2346 2447'.split(); can = []
    for t in T:
        d = [int(x) for x in t[1:]]
        for c in set(d):
            if d.count(c) >= 2: r = list(d); r.remove(c); r.remove(c); can += [t] if t not in can and state(r[0], c) is not None else []
    print(len(can), 'of the 28 computer proofs are not needed any more:', ' '.join(sorted(can))); print('left:', ' '.join(sorted(set(T) - set(can))))
