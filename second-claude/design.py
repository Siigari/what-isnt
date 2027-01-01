"""N disjoint transversals of the b x c array with weights of sum 1 each, equal row sums N/b and equal column sums N/c.
Pairs, a walk, and cuts.  For b >= 12, N + b <= c + 1 and N b >= 3 c (2 c is enough if b and N are even), in the parities that are
needed: b even, or b odd and N = c mod 2.

    python design.py 12 16 60      all such N, b, c with 12 <= b <= 16 and c <= 60, everything in fractions
"""
import sys
import time
from fractions import Fraction as Q
from math import gcd


def assign(labels, bins, bad):
    """a different label for every bin, never a label that is bad for it"""
    where = {}
    def place(B, seen):
        for x in labels:
            if x in bad[B] or x in seen: continue
            seen.add(x)
            if x not in where or place(where[x], seen): where[x] = B; return True
        return False
    for B in bins: assert place(B, set()), "no assignment"
    return where


def design(N, b, c):
    """list of N lists of (row, column, weight)"""
    N1, n0, b1, b0, c1, c0 = N//2, N % 2, b//2, b % 2, c//2, c % 2
    assert b >= 9 and N+b <= c+1 and N*b >= (3 if n0 or b0 else 2)*c and (b0 == 0 or n0 == c0)
    # single row b-1: one cell in every T of a pair; single T, number N-1: one cell pair in every pair of rows.  At most one of these per bin
    first, second = (N1*b0, b1*n0) if N <= b else (b1*n0, N1*b0)
    A, B = list(range(first)), list(range(first, first+second)); rbins, ibins = (A, B) if N <= b else (B, A); assert first+second <= c1
    L = N1*b1//gcd(N1, b1)
    walk = [(n % N1, (n+n//L) % b1) if N1 <= b1 else ((n+n//L) % N1, n % b1) for n in range(N1*b1)]
    z = Q(4, b); room = [Q(2*N, c)-(Q(2, b) if C < first+second else 0) for C in range(c1)]; assert all(x >= z for x in room)
    if c0: room.append(Q(N, c)-(Q(1, b) if n0 and b0 else 0))
    bins = [[] for _ in room]; n = 0; left = z; v = 0
    for C, x in enumerate(room):                                  # pour the blocks of the walk into the bins; a cut block uses its two slots v = 0, 1
        while x > 0:
            y = min(x, left); bins[C].append((*walk[n], v, y)); x -= y; left -= y
            if left: v += 1; assert v == 1
            else: n += 1; left = z; v = 0
    assert n == len(walk)
    T = [[] for _ in range(N)]; w = []; bada, badb = [], []
    for C, items in enumerate(bins):
        sa, sb, ws = {}, {}, []
        for a, r, v, _ in items:
            k = sa.get(a, []); l = sb.get(r, []); free = [w0 for w0 in (0, 1) if w0 not in k and (w0-v) % 2 not in l]; assert free, "slots"
            ws.append(free[0]); sa.setdefault(a, []).append(free[0]); sb.setdefault(r, []).append((free[0]-v) % 2)
        if c0 and C == c1: assert all(len(x) == 1 for x in (*sa.values(), *sb.values()))
        w.append((ws, sa, sb)); bada.append({a for a, x in sa.items() if len(x) > 1}); badb.append({r for r, x in sb.items() if len(x) > 1})
    for C, items in enumerate(bins):
        for (a, r, v, y), w0 in zip(items, w[C][0]):
            for t in (0, 1): T[2*a+t].append((2*r+(t+v) % 2, c-1 if C == c1 else 2*C+(t+w0) % 2, y/2))
    for a, C in assign(range(N1), rbins, bada).items():
        w0 = 1-w[C][1].get(a, [1])[0]
        for t in (0, 1): T[2*a+t].append((b-1, 2*C+(t+w0) % 2, Q(1, b)))
    for r, C in assign(range(b1), ibins, badb).items():
        w0 = 1-w[C][2].get(r, [1])[0]
        for t in (0, 1): T[N-1].append((2*r+t, 2*C+(t+w0) % 2, Q(1, b)))
    if n0 and b0: T[N-1].append((b-1, c-1, Q(1, b)))
    return T


def check(N, b, c, T):
    cells = [(r, s) for t in T for r, s, _ in t]; rows, cols = [Q(0)]*b, [Q(0)]*c
    for t in T:
        for r, s, x in t: rows[r] += x; cols[s] += x
    return (len(T) == N and len(set(cells)) == len(cells) and all(len({r for r, _, _ in t}) == len(t) == len({s for _, s, _ in t}) for t in T)
            and all(sum(x for *_, x in t) == 1 and min(x for *_, x in t) > 0 for t in T) and set(rows) == {Q(N, b)} and set(cols) == {Q(N, c)})


if __name__ == "__main__":
    b0, b1, c1 = map(int, sys.argv[1:4]); t0 = time.time(); good = 0; bad = []
    for b in range(b0, b1+1):
        for c in range(b, c1+1):
            for N in range(1, c+2-b):
                if N*b < (3 if N % 2 or b % 2 else 2)*c or (b % 2 and (N-c) % 2): continue
                try: ok = check(N, b, c, design(N, b, c))
                except AssertionError as e: ok = False; why = str(e)
                if ok: good += 1
                else: bad.append((N, b, c))
    print(good, "sizes right |", len(bad), "wrong", bad[:12], f"[{time.time()-t0:.0f} s]")
