"""The strip next to 2d = bc.  For b >= 12 and b <= c this gives a code (b, c, d) whenever 2d >= 8c and e = bc - 2d satisfies
    e >= 3c/b  (b odd),   e >= 6c/b  (b even; 4c/b if 4 divides e),   or   e >= c-b+1  (b odd),   e >= 2(c-b)+4  (b even).
All cells of the b x c array are cut into transversals (cells pairwise different in row and column) with weights omega in [0,1]:
all rows have the sum 2d/b, all columns 2d/c, every transversal 2f with f = 4, 5, 6, ..., or f >= 2 and omega constant.

    python strip.py cells 12 15 30        every such size with 12 <= b <= 15 and c <= 30, in fractions
    python strip.py states 40 1           40 random sizes: the state itself, measured
    python strip.py count 15 40 100       how many allowed sizes with 15 <= b <= 40 and c <= 100 stay open, in draft 5 and now
"""
import random
import sys
import time
from fractions import Fraction as Q
from math import factorial as F, gcd

import numpy as np

sys.path.insert(0, __file__.rpartition("/")[0] or ".")
from design import design
from frames import frame


def numbers(b, c, d):
    """delta = 1 - omega on the diagonals T_j = {(r, j+r mod c)}, for e >= c (b odd) or e >= 2c (b even), and 2d >= 8c"""
    e = b*c-2*d; odd = b % 2; k = Q(e, c); assert k >= 2-odd and 2*d >= 8*c
    x = [(j*(k-odd)/2) % 1 for j in range(c)]; q = ((k-odd)/2).denominator; Phi = [2*v-Q(q-1, q) for v in x]
    g = [Q(0), Q(1, b)]+[Q(b-2, b*(b-3))]*(b-3)+[Q(1, b), Q(0)] if odd else [Q(0)]+[Q(1, b-1)]*(b-1)+[Q(0)]
    return [[k/b-Phi[j]*g[r]+Phi[j-1]*g[r+1] for r in range(b)] for j in range(c)]


def cg2(j1, j2, J, m1, m2):
    """square of a Clebsch-Gordan coefficient; all arguments are twice the spin"""
    M = m1+m2
    if abs(M) > J: return Q(0)
    h = lambda x: x//2
    lo, hi = max(0, h(j2-J-m1), h(j1-J+m2)), min(h(j1+j2-J), h(j1-m1), h(j2+m2))
    s = sum(Q((-1)**k, F(k)*F(h(j1+j2-J)-k)*F(h(j1-m1)-k)*F(h(j2+m2)-k)*F(h(J-j2+m1)+k)*F(h(J-j1-m2)+k)) for k in range(lo, hi+1))
    return s*s*Q((J+1)*F(h(J+j1-j2))*F(h(J-j1+j2))*F(h(j1+j2-J)), F(h(j1+j2+J)+1))*F(h(J+M))*F(h(J-M))*F(h(j1-m1))*F(h(j1+m1))*F(h(j2-m2))*F(h(j2+m2))


def free(x, y): return x[0] != y[0] and x[1] != y[1]


def even_ones(full, pairs):
    """transversals of even size >= 4 from transversals `full` of cells with omega = 1 and a few loose pairs of such cells"""
    out = []; full = [list(t) for t in full]
    for p in pairs:                                                # 2 loose cells and 2 from a transversal
        t = full.pop(); two = [x for x in t if all(free(x, y) for y in p)][:2]; assert len(two) == 2
        out += [list(p)+two, [x for x in t if x not in two]]
    odd = [t for t in full if len(t) % 2]; out += [t for t in full if len(t) % 2 == 0]; assert len(odd) % 2 == 0
    for p, q in zip(odd[::2], odd[1::2]):                          # b, b  ->  b-3, b-3, 6
        x = p[:3]; y = [v for v in q if all(free(u, v) for u in x)][:3]; assert len(y) == 3
        out += [p[3:], [v for v in q if v not in y], x+y]
    return out


def split_rest(b, c, used, k):
    """the unused cells, k in every row and at most k in every column, as k transversals of b cells (Koenig)"""
    from scipy.sparse import csr_matrix
    from scipy.sparse.csgraph import maximum_bipartite_matching
    G = np.ones((c, c), int); G[b:] = 0
    for r, s in used: G[r, s] = 0
    need = k-G[:b].sum(0); assert (need >= 0).all() and (G[:b].sum(1) == k).all()
    r, left = b, k
    for s in range(c):                                             # empty rows make it k-regular
        while need[s] > 0: x = min(left, need[s]); G[r, s] += x; need[s] -= x; left -= x; r, left = (r+1, k) if left == 0 else (r, left)
    out = []
    for _ in range(k):
        m = maximum_bipartite_matching(csr_matrix(G), perm_type="column"); assert (m >= 0).all(); G[np.arange(c), m] -= 1; out.append([(i, int(m[i])) for i in range(b)])
    return out


def transversals(b, c, d):
    e = b*c-2*d; assert b <= c and e > 0
    if e >= (c if b % 2 else 2*c): return [[(r, (j+r) % c, 1-x) for r, x in enumerate(t)] for j, t in enumerate(numbers(b, c, d))]
    odd = b % 2; N = e if odd else e//2; D = 1 if odd else 2; assert odd or e % 2 == 0
    if N+b <= c+1-odd:                                             # pairs, a walk, and cuts
        T = design(N, b, c); used = {(r, s) for t in T for r, s, _ in t}; out = []
        for t in T:
            rows = {r for r, _, _ in t}; cols = {s for _, s, _ in t}; new = [(r, s, 1-D*x) for r, s, x in t]
            for r in range(b):
                if r not in rows: s = next(s for s in range(c) if s not in cols and (r, s) not in used); cols.add(s); used.add((r, s)); new.append((r, s, Q(1)))
            out.append(new)
        return out+[[(*x, Q(1)) for x in t] for t in even_ones(split_rest(b, c, used, c-N), [])]
    spins = [e-1] if odd else ([e//2-2, e//2] if (e//2-c) % 2 == 0 else [e//2-3, e//2+1])     # twice the spins
    assert all(c-b <= J <= c and (J-b-c) % 2 == 0 for J in spins)
    out, full, single = [], [], []
    for x in range(c):                                              # the weight M belongs to the diagonal r + s = M + (b+c-2)/2 mod c
        cells = [(r, (x-r) % c) for r in range(b)]
        w = [1-sum(cg2(b-1, c-1, J, 2*r-b+1, 2*s-c+1) for J in spins) for r, s in cells]; miss = b-sum(w)
        if miss == 0: full.append(cells)
        elif miss == D: out.append([(*z, v) for z, v in zip(cells, w)])
        else:                                                       # 2M, cells, omega, and the cells of the diagonal that do not have the weight M, in a corner
            assert not odd and miss == 1; M = (2*x-b-c+2+c) % (2*c)-c; single.append((M, cells, w, [z for z in cells if 2*sum(z)-b-c+2 != M]))
    single.sort(); pairs = []                                       # the first and the last belong together
    for y in zip(single[:len(single)//2], single[::-1]):            # one missing number on b cells: leave out 3 cells with omega = 1, or 1 if there are fewer than 3
        n = 3 if len(y[0][3]) >= 3 else 1; cut = [y[0][3][-n:], y[1][3][:n]]; both = cut[0]+cut[1]
        assert y[0][0] == -y[1][0] < 0 and len(y[0][3]) == len(y[1][3]) and all(free(u, v) for i, u in enumerate(both) for v in both[:i])
        for (_, cells, w, _), z0 in zip(y, cut): out.append([(*z, v) for z, v in zip(cells, w) if z not in z0])
        if n == 3: out.append([(*z, Q(1)) for z in both])
        else: pairs.append(both)
    return out+[[(*x, Q(1)) for x in t] for t in even_ones(full, pairs)]


def check(b, c, d, T):
    cells = [(r, s) for t in T for r, s, _ in t]; rows, cols = [Q(0)]*b, [Q(0)]*c
    if sorted(cells) != [(r, s) for r in range(b) for s in range(c)]: return "cells"
    for t in T:
        w = [x for *_, x in t]; m = sum(w)
        if min(w) < 0 or max(w) > 1: return "range"
        if len({r for r, _, _ in t}) < len(t) or len({s for _, s, _ in t}) < len(t): return "not a transversal"
        if m.denominator != 1 or m % 2 or not (m in (0, 4) or m >= 8 or (m == 6 and len(set(w)) == 1)): return f"sum {m}"
        for r, s, x in t: rows[r] += x; cols[s] += x
    return "ok" if set(rows) == {Q(2*d, b)} and set(cols) == {Q(2*d, c)} else "rows or columns"


def fourier(n, f):
    z = np.exp(2j*np.pi/n); k = np.arange(f); r = np.arange(n)[:, None]; u = np.zeros((n, 2, f), complex)
    u[:, 0] = z**(2*k*r)/n**.5; u[:, 1] = np.exp(2j*np.pi*k/f)*z**((2*k+1)*r)/n**.5; return u


def state(b, c, d, T):
    psi = np.zeros((2, b, c, d), complex); k = 0
    for t in T:
        w = np.array([float(x) for *_, x in t]); f = int(round(w.sum()/2))
        if f == 0: continue
        u = frame(w) if f != 3 else fourier(len(t), 3)
        for (r, s, _), v in zip(t, u): psi[:, r, s, k:k+f] = v
        k += f
    assert k == d; return psi/(2*d)**.5


def error(psi):
    """largest entry of rho_AX - 1 for X = B, C, D, each scaled so that 1 is maximally mixed"""
    out = 0
    for ax in (1, 2, 3):
        m = np.moveaxis(psi, ax, 1); n = 2*m.shape[1]; m = m.reshape(n, -1); out = max(out, abs(n*(m @ m.conj().T)-np.eye(n)).max())
    return out


def covered(b, c, d):
    e = b*c-2*d; return e*b >= (3 if b % 2 else 6 if e % 4 else 4)*c or e >= (c-b+1 if b % 2 else 2*(c-b)+4)


def sizes(b, c):
    """all d >= 4c that the proof covers"""
    return [d for d in range(4*c, (b*c+1)//2) if covered(b, c, d)]


def allowed(b, c, d):
    """the rule of Bryan, Reichstein and Van Raamsdonk for every grouping, equation (1) of the draft"""
    for x, y, z in ((2*b, c, d), (2*c, b, d), (2*d, b, c), (2, b*c, d), (2, b*d, c), (2, c*d, b)):
        if max(x, y, z)**2 <= x*y*z and x*y*z-x*x-y*y-z*z+gcd(x, y)**2+gcd(x, z)**2+gcd(y, z)**2-gcd(x, gcd(y, z))**2 < 0: return False
    return True


if __name__ == "__main__":
    t0 = time.time()
    if sys.argv[1] == "cells":
        b0, b1, c1 = map(int, sys.argv[2:5]); n = [0, 0]; bad = []
        for b in range(b0, b1+1):
            for c in range(b, c1+1):
                for d in sizes(b, c):
                    e = b*c-2*d; r = check(b, c, d, transversals(b, c, d)); n[e < c] += 1
                    if r != "ok": bad.append((b, c, d, r))
        print(n[0], "sizes with bc-2d >= c and", n[1], "with bc-2d < c | wrong:", len(bad), bad[:8], f"[{time.time()-t0:.0f} s]")
    elif sys.argv[1] == "count":
        b0, b1, c1 = map(int, sys.argv[2:5]); assert b0 >= 15; n = [0, 0, 0]; pairs = 0
        for b in range(b0, b1+1):
            for c in range(b, c1+1):
                pairs += b < c
                for d in range(c, (b*c+1)//2):
                    if not allowed(b, c, d): continue
                    n[0] += 1; old = d <= 2*c or 2*d <= (b-4)*c or b == c; n[1] += not old; n[2] += not (old or covered(b, c, d))
        print("allowed sizes with c <= d and 2d < bc: %d | open in draft 5: %d (%.1f %%) | open now: %d (%.2f %%) | for one pair b < c on average %.0f before and %.1f now" % (n[0], n[1], 100*n[1]/n[0], n[2], 100*n[2]/n[0], n[1]/pairs, n[2]/pairs), f"[{time.time()-t0:.0f} s]")
    else:
        rng = random.Random(int(sys.argv[3])); worst = 0; shown = []
        for _ in range(int(sys.argv[2])):
            b = rng.randint(12, 17); c = rng.randint(b, 34); S = sizes(b, c); S = [d for d in S if b*c-2*d < 2*c]; d = rng.choice(S); T = transversals(b, c, d); assert check(b, c, d, T) == "ok"
            x = error(state(b, c, d, T)); worst = max(worst, x); shown.append(f"2x{b}x{c}x{d}"); assert x < 1e-9
        print(len(shown), "states measured, largest deviation %.0e:" % worst, " ".join(shown), f"[{time.time()-t0:.0f} s]")
