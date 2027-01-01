"""A second look at Section 6, written without domino.py and three_rows.py.  Integers and fractions only.

    python second_look.py walk 40          the walk: all b <= 40, c <= 40, all N that divide bc (10 seconds)
    python second_look.py rows FOLDER      three rows; FOLDER is the folder "all" of the archive.  Only the data are read from there:
                                           the two block tables and the designs seeds/tidy-*.json.  Everything is rebuilt as a list of states and tested.
"""
import ast
import glob
import itertools
import json
import os
import re
import sys
import time
from fractions import Fraction as F
from math import lcm

free = lambda p, q: p[0] != q[0] and p[1] != q[1]              # different row and different column


# ---------------------------------------------------------------- the walk
def splitting(b, c, N):
    """returns spins: list of dict m2 -> (cells tuple, diagonal entries dict cell->F, mixed?)  following the text of the paper"""
    L = lcm(b, c); n = b*c; k = n//N
    w = [(i % b, (i+i//L) % c) for i in range(n)]
    o = n % 2; dom = [(w[i], w[i+1]) for i in range(o, n, 2)]
    j2 = N-1; spins = [dict() for _ in range(k)]; use = 0; u = 0; diag = {}
    def mix(d, spin_p, m2, spin_q):                       # |m> of spin_p and |-m> of spin_q on domino d, equal weights
        spins[spin_p][m2] = d; spins[spin_q][-m2] = d
    pair_of = {}                                           # domino -> |m2| carried and by whom
    if k % 2:
        if N % 2: spins[0][0] = (w[0],); ms = range(2, j2+1, 2)
        else:
            assert o == 0; spins[0][1] = (dom[0][0],); spins[0][-1] = (dom[0][1],); diag[dom[0][0]] = F(1,2); diag[dom[0][1]] = F(-1,2); use = 1; ms = range(3, j2+1, 2)
        for m2 in ms: mix(dom[use], 0, m2, 0); pair_of[dom[use]] = m2; use += 1
        u = 1
    while u < k:
        for i in range(1, N+1): m2 = j2+2-2*i; mix(dom[use], u, m2, u+1); pair_of[dom[use]] = m2; use += 1
        u += 2
    assert use == len(dom)
    if k % 2 and N % 2 == 0:
        for P, Q, e in (((0,1),(1,2),F(-1,2)), ((2,0),(3,1),F(-1,2)), ((2,1),(3,2),F(1,2))):
            assert (P, Q) in pair_of and abs(pair_of[P, Q]) >= 1 and abs(e) <= F(abs(pair_of[P, Q]), 2)    # the domino exists and can carry the entry
            assert P not in diag and Q not in diag; diag[P] = e; diag[Q] = -e
    return w, dom, spins, diag
def good(b, c, N):
    w, dom, spins, diag = splitting(b, c, N)
    if len(set(w)) != b*c: return "walk misses a cell"
    for P, Q in dom:
        if not free(P, Q): return "domino in a line"
    # orthonormality: every cell is used by exactly the two states of its domino, or by one single state
    count = {}
    for s in spins:
        if sorted(s) != list(range(-(N-1), N, 2)): return "missing weight"
        for m2, cells in s.items():
            for x in cells: count[x] = count.get(x, 0)+1
        for m2 in s:                                       # links of J+: every pair of cells has to differ in row and column
            if m2+2 in s:
                A, B = s[m2], s[m2+2]
                for p in A:
                    for q in B:
                        if not free(p, q): return f"link {m2}->{m2+2}: {p} {q}"
    singles = {s[m2][0] for s in spins for m2 in s if len(s[m2]) == 1}
    if any(count[x] != (1 if x in singles else 2) for x in w): return "cell count"
    rows = [F(0)]*b; cols = [F(0)]*c
    for (r, s_), v in diag.items(): rows[r] += v; cols[s_] += v
    return "ok" if not any(rows) and not any(cols) else "J3 sums"


def walk(top):
    t = time.time(); num = 0; fails = []
    for b in range(4, top+1):
        for c in range(5, top+1):
            if b*c % 2 == 0 and b % 2: continue                # the orientation of the paper: b even if bc is even
            for N in range(2, b*c+1):
                if b*c % N == 0:
                    r = good(b, c, N); num += 1
                    if r != "ok": fails.append((b, c, N, r))
    bad = [(b, c) for b in range(4, 200) for c in range(b, 200) if (b, c) != (4, 4) and not any(x >= 4 and y >= 5 and (x*y % 2 == 1 or x % 2 == 0) for x, y in ((b, c), (c, b)))]
    print(f"{num} splittings on the walk, failures: {fails[:5]} [{time.time()-t:.0f} s] | sizes b, c >= 4 without a legal orientation, except 4 x 4: {bad}")
    return not fails and not bad


# ---------------------------------------------------------------- three rows
# a splitting: {(spin, weight): ("S", cell, value) or ("D", cellP, cellQ, e)} ; for a mixed pair both signs point to the same domino, e belongs to cellP
def verify(st, k, N, ncol):
    """all conditions of a tidy splitting of 3 x ncol into k spins with N levels"""
    j = F(N-1, 2); W = [j-i for i in range(N)]
    assert set(st) == {(u, m) for u in range(k) for m in W}, "weights"
    use = {}; diag = {}
    for (u, m), x in st.items():
        if x[0] == "S": use.setdefault(x[1], []).append((u, m)); diag[x[1]] = m
        else:
            _, P, Q, e = x; assert m != 0 and st[u, -m] == x and free(P, Q) and abs(e) <= abs(m), "domino"
            use.setdefault(P, []).append((u, m)); use.setdefault(Q, []).append((u, m)); diag[P] = e; diag[Q] = -e
    assert set(use) == {(r, c) for r in range(3) for c in range(ncol)}, "cells"
    for cell, who in use.items(): assert len(who) == (1 if st[who[0]][0] == "S" else 2) and (len(who) == 1 or (who[0][0] == who[1][0] and who[0][1] == -who[1][1])), "double use"
    cells = lambda x: [x[1]] if x[0] == "S" else [x[1], x[2]]
    for u in range(k):
        for m in W[1:]:                                                    # link m -> m+1
            assert all(free(p, q) for p in cells(st[u, m]) for q in cells(st[u, m+1])), f"link {u} {m}"
    assert all(sum(diag[r, c] for c in range(ncol)) == 0 for r in range(3)) and all(sum(diag[r, c] for r in range(3)) == 0 for c in range(ncol)), "sums"
    return True
def top_rows(st, k, N):
    j = F(N-1, 2); return [{p[0] for s in (j, -j) for p in (([st[u, s][1]] if st[u, s][0] == "S" else [st[u, s][1], st[u, s][2]]))} for u in range(k)]
def load(k, c):
    d = json.load(open(f"{ALL}/seeds/tidy-{k}-{c}.json")); N = 3*c//k; assert d["spins"] == k and d["c"] == c and d["N"] == N
    col = iter(d["col"]); st = {}; dom = []
    for u, ch in enumerate(d["pattern"]):
        for x in ch:
            m = F(x[0]).limit_denominator(2)
            if x[1] == "S":
                st[u, m] = ("S", (x[2], next(col)))
                if m: st[u, -m] = ("S", (x[3], next(col)))
            else: P, Q = (x[3], next(col)), (x[4], next(col)); dom.append((u, m, P, Q))
    # the entries of the dominoes from the columns: solve column sums (each column has at most one unknown after propagation)
    val = {x[1]: m for (u, m), x in st.items()}; todo = list(dom); e = {}
    changed = True
    while todo and changed:
        changed = False
        for t in list(todo):
            u, m, P, Q = t
            for A, B, s in ((P, Q, 1), (Q, P, -1)):
                rest = [(r, A[1]) for r in range(3) if r != A[0]]
                if all(z in val for z in rest): v = -sum(val[z] for z in rest); val[A] = v; val[B] = -v; st[u, m] = st[u, -m] = ("D", P, Q, val[P]); todo.remove(t); changed = True; break
    assert not todo, "undetermined domino"
    return st, N
def grow(st, k, N, ncol, block, perm):
    """adds the block; perm[u] = row that the top of spin u leaves free; rows of the block are renamed accordingly"""
    kind, order, T = block; j = F(N-1, 2); w = len(T); st = dict(st)
    copies = 1 if kind == 1 else 3; spin = (lambda g: g//2) if kind == 3 else (lambda g: 0); off = (lambda g: 3*(g % 2)) if kind == 3 else (lambda g: 3*g)
    ren = {order[[g for g in range(len(order)) if spin(g) == u and off(g) == 0][0]]: perm[u] for u in range(copies)}
    if copies == 1: rest = [r for r in range(3) if r not in ren.values()]; ren.update({r: rest.pop(0) for r in range(3) if r not in ren})
    val, half = {}, {}
    for i, (g, s, p, q) in enumerate(T):
        used = []
        for h, v in (p, q): m = (j+v) if v > 0 else -(j-v); cell = (ren[order[h]], ncol+i); assert cell not in val; val[cell] = m; assert (spin(h), m) not in st; st[spin(h), m] = ("S", cell); used.append(cell[0])
        r = ({0, 1, 2}-set(used)).pop(); val[r, ncol+i] = -sum(val[x, ncol+i] for x in used); half.setdefault(g, {})[s] = (r, ncol+i)
    for g, D in half.items(): m = j+off(g)+2; P, Q = D[1], D[-1]; assert val[P] == -val[Q]; st[spin(g), m] = st[spin(g), -m] = ("D", P, Q, val[P])
    more = 27 if kind == 1 else 6; return st, N+2*more, ncol+w
def free_perm(st, k, N):
    A = [{0, 1, 2}-t for t in top_rows(st, k, N)]
    for p in itertools.permutations(range(3), k):
        if all(p[u] in A[u] for u in range(k)): return p
    return None


def rows():
    src = open(ALL+"/three_block.py", encoding="utf-8").read(); block = {}; good_ = True
    for name in ("ONE", "THREE"):
        B = ast.literal_eval(re.search(r"^%s = (.*)$" % name, src, re.M).group(1)); block[B[0]] = B
        ok = all(sorted([p[1] > 0, q[1] > 0]) == [False, True] for g, s, p, q in B[2]); es = {}
        for g, s, p, q in B[2]: es.setdefault(g, []).append(-(p[1]+q[1]))
        need = max(abs(v[0])-(3*(g % 2) if B[0] == 3 else 3*g)-2 for g, v in es.items())
        print(f"block {name}: one weight j+x, one weight -(j+y) and one domino cell in every column: {ok}; |e| <= weight for all j >= {need}"); good_ &= ok
    have = {1: {}, 3: {}}; n = 0
    for f in sorted(glob.glob(ALL+"/seeds/tidy-*.json")):
        k, c = map(int, re.findall(r"tidy-(\d+)-(\d+)", os.path.basename(f))[0]); st, N = load(k, c); verify(st, k, N, c); n += 1; have[k][c] = free_perm(st, k, N)
    print(n, "stored designs right in fractions; one spin on 3 x n, n =", *sorted(have[1]), "| three spins on 3 x N, N =", *sorted(have[3]))
    grown = 0; big = 0
    for k, period, more in ((1, 18, 1), (3, 12, 3)):
        for c, p in have[k].items():
            if p is None: continue
            st, N = load(k, c); col = c
            for _ in range(3):
                st, N, col = grow(st, k, N, col, block[k], free_perm(st, k, N)); verify(st, k, N, col); grown += 1; big = max(big, col)
    print(grown, "splittings made with the blocks, up to", big, "columns: all right in fractions")
    small = {1: set(range(3, 21)), 3: {4, 5, 7, 8, 10, 11, 13, 14}}                # proven one by one or by a stored design
    for k, period, top in ((1, 18, 32), (3, 12, 26)):
        for z in range(period):
            if k == 3 and z % 3 == 0: continue                                    # 3 | N: then 3 x n with one spin does it
            start = [c for c, p in have[k].items() if p is not None and c % period == z]; first = min(start) if start else None
            lowest = z if z >= (3 if k == 1 else 4) else z+period
            ok = first is not None and first <= top and all(c in small[k] or c in have[k] for c in range(lowest, first, period)); good_ &= ok
            if not ok: print("  gap: k =", k, "class", z, "mod", period, "start", first)
    print("every class of n mod 18 and of N mod 12 has a start, and the smaller members of the class are small pieces:", good_)
    return good_


if __name__ == "__main__":
    if sys.argv[1:2] == ["walk"]: sys.exit(not walk(int(sys.argv[2]) if len(sys.argv) > 2 else 40))
    if sys.argv[1:2] == ["rows"]: ALL = sys.argv[2]; sys.exit(not rows())
    print(__doc__)
