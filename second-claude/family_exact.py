"""The 2 x b x c x c family in exact arithmetic.  Standard library only.

    python family_exact.py          every b, c with 2b <= c^2 up to c = 12, then the version with an a-level party A

Own packing, built from the rules in Lucy's message; every amplitude is a root of unity of the same size, and a sum of roots of
unity is tested for zero by dividing by the cyclotomic polynomial.  2333 is included: rule II with c = 3 covers it."""
import sys
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from math import lcm


@lru_cache(None)
def cyclotomic(n):
    p = [-1] + [0]*(n-1) + [1]
    for d in range(1, n):
        if n % d == 0:
            q, out = cyclotomic(d), []
            for i in range(len(p)-len(q), -1, -1):
                c = p[i+len(q)-1]
                out.append(c)
                for j, x in enumerate(q):
                    p[i+j] -= c*x
            p = out[::-1]
    return p


@lru_cache(None)
def zero_sum(items, n):
    v = [0]*n
    for x, m in items:
        v[x] += m
    phi = cyclotomic(n)
    deg = len(phi)-1
    for i in range(n-1, deg-1, -1):
        c = v[i]
        if c:
            for j, x in enumerate(phi):
                v[i-deg+j] -= c*x
    return not any(v)


def vanishes(phases):
    n = lcm(*(x.denominator for x in phases))
    return zero_sum(tuple(sorted((int(x*n) % n, m) for x, m in phases.items())), n)


def is_ame(amp, dims):
    """amp: {(a, b, c, d): phase in turns}, equal sizes.  Here AB, AC and AD are the smaller sides of the three cuts."""
    a, b, c, d = dims
    assert a*b <= c*d and a*c <= b*d and a*d <= b*c
    for s in (1, 2, 3):
        rest = [i for i in (1, 2, 3) if i != s]
        groups, rho = {}, {}
        for key, ph in amp.items():
            groups.setdefault((key[rest[0]], key[rest[1]]), []).append(((key[0], key[s]), ph))
        for g in groups.values():
            for r, x in g:
                for q, y in g:
                    if r <= q:
                        rho.setdefault((r, q), Counter())[(x-y) % 1] += 1
        size = a*dims[s]
        diag = [v for (r, q), v in rho.items() if r == q]
        if len(diag) != size or any(v != {F(0): F(len(amp), size)} for v in diag):
            return False
        if not all(vanishes(v) for (r, q), v in rho.items() if r != q):
            return False
    return True


def split(b, low, high, slots):
    """b as a sum of at most `slots` parts between low and high"""
    for k in range(max(1, -(-b//high)), slots+1):
        q, r = divmod(b, k)
        if q >= low:
            return [q+1]*r + [q]*(k-r)
    return None


def plan(b, c):
    """groups (step v, points, rule)"""
    if (b, c) in ((2, 2), (2, 3), (4, 3), (3, 5)):
        return None
    if c == 3:
        return [((0, 1), [(x, 0) for x in range(3)], "II")]
    if c == 4:
        for e in (4, 3, 2, 0):
            if b-e in (0, 2, 3, 4):
                G = [((0, 2), [(0, 0), (2, 0), (0, 1), (2, 1)][:e], "I"), ((0, 2), [(1, 0), (3, 0), (1, 1), (3, 1)][:b-e], "I")]
                return [g for g in G if g[1]]
    if c == 5 and b % 2:
        return [((0, 1), [(x, 0) for x in range(5)], "II")] + [((1, 0), [(0, y), (2, y)], "I") for y in range(2, 2+(b-5)//2)]
    h = c//2
    extra = max(0, b-c*h)
    extra = 2 if extra == 1 else extra
    parts = split(b-extra, 2, h, c)
    G = [((0, 1), [(x, 2*i) for i in range(s)], "I") for x, s in enumerate(parts)]
    return G + ([((1, 0), [(2*i, c-1) for i in range(extra)], "I")] if extra else [])


def state(b, c):
    amp, k, used = {}, 0, set()
    for v, pts, rule in plan(b, c):
        for t, (x, y) in enumerate(pts):
            beta = F(t, len(pts)) if rule == "I" else F(x, c)
            for a, (X, Y, ph) in enumerate(((x, y, beta), ((x+v[0]) % c, (y+v[1]) % c, F(0)))):
                assert (X, Y) not in used
                used.add((X, Y))
                for j in range(c):
                    amp[a, k, (j+X) % c, j] = ph + F(Y*j, c)       # X^x Z^y |j> = w^(yj) |j+x>
            k += 1
    assert k == b
    return amp


def state_a(a, b, c):
    """a x b x c x c for c >= a(2a-1), a <= b <= c*floor(c/a): groups of s >= a runs (x; y, ..., y+a-1), beta_ik = e^(2 pi i ik/s)"""
    h = c//a
    assert h >= 2*a-1 and a <= b <= c*h
    amp, k = {}, 0
    for x, s in enumerate(split(b, a, h, c)):
        for t in range(s):
            for i in range(a):
                for j in range(c):
                    amp[i, k, (j+x) % c, j] = F(i*t, s) + F((a*t+i)*j, c)
            k += 1
    assert k == b
    return amp


if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    good, bad, skipped = 0, [], []
    for c in range(2, top+1):
        for b in range(2, c*c//2+1):
            if plan(b, c) is None:
                skipped.append(f"2x{b}x{c}x{c}")
            elif is_ame(state(b, c), (2, b, c, c)):
                good += 1
            else:
                bad.append((b, c))
    print(f"2 x b x c x c up to c = {top}: {good} exact, failures {bad}, not covered {skipped}")
    cases = [(a, b, c) for a, c in ((3, 15), (3, 17), (4, 28)) for b in (a, a+1, 2*a+1, c) if b <= c*(c//a)] + [(3, 75, 15)]
    print("A with a levels:", " ".join(f"{a}x{b}x{c}x{c}:{'ok' if is_ame(state_a(a, b, c), (a, b, c, c)) else 'FAILS'}" for a, b, c in cases))
