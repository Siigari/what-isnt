"""Lucy's own check of "The edge" (the second Claude's note), written from the text of the note only, without its programs.  12-31
python edge2.py last LO HI     Section 5 to 7: every b from LO to HI, every allowed 0 <= x < b: which case, do its inequalities hold; prints what is left over
python edge2.py step3 LO HI TOP   the new Step 3: every b, c <= TOP, E that Steps 1 and 2 leave with x >= max(b, E)
Whole numbers only."""
import sys
from math import gcd
from collections import Counter
good = lambda n: n == 4 or (n >= 8 and n % 2 == 0)
up = lambda a, b: -(-a // b)
def rule(a, b, c): return a*b*c - a*a - b*b - c*c + gcd(a, b)**2 + gcd(a, c)**2 + gcd(b, c)**2 - gcd(gcd(a, b), c)**2 >= 0
def merges(K):                                   # the smallest mu with K - 1 - mu good and 2 mu <= K
    for mu in range(K//2 + 1):
        if good(K - 1 - mu): return mu
    return None
def enough(b, c, E, rows, cols):                 # Lemma C (i).  rows = dimensions of the blocks of B, cols = [(dimension, number of pairs)] of the blocks of C
    K = len(rows); assert sum(rows) == b and sum(q for q, _ in cols) == c and sum(p for _, p in cols) == K*E, (b, c, E, rows, cols)
    M = b*c - K*E; D = max(max(r*c - E for r in rows), max(b*q - p for q, p in cols)); mu = merges(K)
    if mu is None or D < 5: return False, (K, M, D, mu)
    return (M >= 5*D + 1 if mu == 0 else M - 3*mu*E >= 6*D + 1), (K, M, D, mu)
def steps(N, q): return [j*N//q - (j-1)*N//q for j in range(1, q + 1)]          # the m_j of Lemma D
def simple(b, E, x):                             # case (a), the blocks of C (every level of B is a block)
    if x == 0: return [(1, 1)]*(b*E)
    if x == 1: return [(b - 1, b)] + [(1, 1)]*(b*b - b)
    h = x*E - b
    if h == 0: return [(E - 1, E)]*x + [(1, 1)]*(b*E - x*E)
    if x == 2: return [(E - 1, E)]*2 + [(1, 1)]*(b*E - 2*E)
    return [(1, 2)]*x + [(1, 1)]*(b*E - 2*x)      # E = 2
def fat(b, E, x):                                # case (b): B on the diagonals of the E x X array
    p, q = min(E, x), max(E, x); r = steps(b, q); assert q <= b <= (p-1)*q
    if E <= x: return r, [(sum(r[(m - i) % q] for i in range(p)) - 1, E) for m in range(q)]
    return r, [(b - 1, E)]*x + [(v, 1) for v in r for _ in range(E - x)]
def three(b, x):                                 # case (c), E = 3: two reflections
    h = 3*x - b; s = steps(x, h); assert 3 <= h <= x <= 2*h
    r = [sum(s[(n - e) % h] for e in range(3)) - 1 for n in range(h)]; return r, [(sum(r[(j + e) % h] for e in range(3)) - s[j], 3) for j in range(h)]
def aligned(b, E, x, parts, nu):                 # Lemma F for given E_l and nu_l; returns (True/False, reason)
    h = x*E - b; c = b*E - x; m = len(parts); assert sum(parts) == E and all(v % 2 == 0 and 0 <= v <= max(0, x*p - h) for v, p in zip(nu, parts))
    b0 = b - sum(nu); n = [b - b0 - v for v in nu]
    if b0 < 0 or b0 == 1: return False, 'b0'
    if not all(good(v) for v in n): return False, 'good'
    g = sum(v*p for v, p in zip(n, parts)); c1 = c - g; assert c1 >= 1
    groups = [(2, p) for v, p in zip(nu, parts) for _ in range(v//2)]; R = [(2, E)]*(b0//2) if b0 % 2 == 0 else [(3, E)] + [(2, E)]*((b0 - 3)//2); d0 = 0; dl = -E
    for s, q in set(groups + R):
        k = (groups + R).count((s, q)); v = min(s*q, c1)
        while not (c1 - v == 0 or (c1 - v >= 4 and (s == 2 or (c1 - v) % 2 == 0))): v += 1
        if s*v < q: return False, 'sv'
        d0 += k*(s*v - q); dl += k*s*v
    rho = len(R); w = [(v//2 - (0 if rho else 1))*p for v, p in zip(nu, parts)]
    if rho == 0 and min(nu) == 0: return False, 'nu'
    u = 3*(d0 - 1)//(b - 5) + 1; two = up(3*(rho - 1)*E, b - b0) if rho else 0
    if u + 2 > g: return False, 'rows'
    for j in range(m):
        if nu[j] and u + two + sum(up(3*w[l], n[l]) for l in range(m) if l != j) + E - parts[j] + 2 > g: return False, 'rows'
    if g*(b-1) - 3*dl < 5*max(g, b-1) + 1: return False, 'count'
    return True, (g, dl)
def choice(b, E, x):                             # the choice in the text
    h = x*E - b; parts = [1, 1, 1] if E == 3 else [up(E, 2), E//2]; nu = [max(0, (x*p - h)//2*2) for p in parts]
    if b - sum(nu) == 1: nu[0] -= 2
    return parts, nu
def wider(b, E, x, most=5):                      # any parts, any even nu
    h = x*E - b
    def split(n, top, k):
        if n == 0: yield []; return
        if k == 0: return
        for a in range(min(n, top), 0, -1):
            for r in split(n - a, a, k - 1): yield [a] + r
    for parts in split(E, E - 1, most):
        cap = [max(0, (x*p - h)//2*2) for p in parts]
        for cut in ([0]*len(parts), *[[2*(i == j) for i in range(len(parts))] for j in range(len(parts))], *[[4*(i == j) for i in range(len(parts))] for j in range(len(parts))]):
            nu = [a - k for a, k in zip(cap, cut)]
            if min(nu) >= 0 and sum(nu) <= b and aligned(b, E, x, parts, nu)[0]: return parts, nu
    return None
def case(b, E, x):
    h = x*E - b
    if x <= 1 or h == 0 or (2 in (E, x) and h < max(E, x)): return 'a'
    if h >= max(E, x): return 'b'
    if E == 3 and 5*x >= 2*b: return 'c'
    return 'd'
def last(lo, hi):
    N = Counter(); left = []
    for b in range(lo, hi + 1):
        for E in range(1, b + 1):
            for x in range(b):
                c = b*E - x
                if c < b or (b*c - E) % 2: continue
                if x and not rule(b, E, x): continue
                assert rule(b, c, b*c - E) and x*E >= b*(x > 0); k = case(b, E, x); N['x=0' if x == 0 else 'x>0'] += 1; N[k] += 1
                if k == 'a': ok = enough(b, c, E, [1]*b, simple(b, E, x))[0]
                elif k == 'b': ok = enough(b, c, E, *fat(b, E, x))[0]
                elif k == 'c': ok = enough(b, c, E, *three(b, x))[0]
                else:
                    ok = aligned(b, E, x, *choice(b, E, x))[0]
                    if not ok: ok = wider(b, E, x) is not None; N['d, other choice'] += ok
                if not ok: left.append((k, b, E, x))
    return N, left
def step3(lo, hi, top):
    n = 0; left = []
    for b in range(lo, hi + 1):
        for c in range(b, top + 1):
            for E in range(2, (c - b + 1 if b % 2 else 2*(c - b) + 2) + 1):
                if (b*c - E) % 2 or b*E - c < max(b, E): continue
                n += 1
                def diag(N):                     # X of Lemma D on the b x N array, single rows
                    p, q = min(b, N), max(b, N); return [(p - m, p) for m in steps(b*N - c, q)]
                N = E//2
                if b % 2 == 0 and b*N - c >= max(b, N):          # Lemma C (ii)
                    p, q = min(b, N), max(b, N); C = diag(N); M = b*(c - N); D = max(c - N, max(b*a - p for a, _ in C)); t = b*N - c      # t/p >= y etc: |q|^2 <= 1/2 is checked with the exact smallest y below
                    y = min(ymin(p, q, t)); ok = good(b - 2) and M >= 5*D + 1 and D >= 5 and 2*N*(y[1] - y[0]) <= c*y[1]
                else: ok = enough(b, c, E, [1]*b, diag(E))[0]
                if not ok: left.append((b, c, E))
    return n, left
def ymin(p, q, N):                               # the numbers of Lemma D for t = N/q, as (numerator, common denominator); also checks that they are between 0 and 1
    if p == 2: return [(1, 2)]
    s = q//gcd(N, q); P = 2*s*p*(p-1)*q; F = lambda j: 2*(j*N % q)*s//q - (s - 1)          # F_j = F(j)/(2 s)
    out = []
    for j in range(1, s + 1):
        m = j*N//q - (j-1)*N//q; a = 2*s*(p-1)*N + p*q*F(j-1); e = 2*s*(p-1)*N - p*q*F(j); out += [(a, P), (e, P)]
        if p > 2: out.append(((m*p*q - N)*2*s, P))
    assert all(0 < v < P for v, _ in out), (p, q, N); return out
if __name__ == '__main__':
    a = sys.argv[1]; r = list(map(int, sys.argv[2:]))
    if a == 'last':
        N, L = last(*r); print('b = %d ... %d:' % tuple(r), dict(N), '| left over', len(L), dict(Counter(k for k, *_ in L))); print(L)
    if a == 'step3': n, L = step3(*r); print('step 3, b = %d ... %d, c <= %d: %d sizes, left over %s' % (*r, n, L))
