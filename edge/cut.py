"""Where the inequality of Lemma C fails: cut the full cells into rook sets one by one, and check the result with a function that knows nothing of how it was made.  Lucy, 12-31, from the text of the note only.
A piece of the state space is a place (k, g): block k of B times block g of C.  Every pair (k, e) sits in one place.  zeta vectors touch two k and two g.
python cut.py list | tables      """
import sys, random, itertools
from fractions import Fraction as F
from edge2 import good, merges, steps, fat, three, rule, last, enough
class System:                                    # rows: dims of the blocks of B; cols: dims of the blocks of C; at[k][e] = index g
    def __init__(s, b, c, E, rows, cols, at):
        s.b, s.c, s.E, s.rows, s.cols, s.at = b, c, E, rows, cols, at; K = len(rows); G = len(cols); assert sum(rows) == b and sum(cols) == c and all(v > 0 for v in rows + cols)
        s.n = [[rows[k]*cols[g] for g in range(G)] for k in range(K)]; used = set()
        for k in range(K):
            assert len(set(at[k])) == E                                         # g(k, e) != g(k, e')
            for e in range(E): used.add((k, at[k][e])); s.n[k][at[k][e]] -= 1
        assert len(used) == K*E and all(len({at[k][e] for k in range(K)}) == K for e in range(E)) and min(map(min, s.n)) >= 0
def fat_system(b, E, x):
    p, q = min(E, x), max(E, x); r = steps(b, q); c = b*E - x
    if E <= x: return System(b, c, E, r, [sum(r[(m - i) % q] for i in range(p)) - 1 for m in range(q)], [[(k + e) % q for e in range(E)] for k in range(q)])
    cols = [b - 1]*x; at = []
    for k in range(q):
        row = []
        for e in range(E):
            m = (e - k) % q
            if m < p: row.append(m)
            else: row.append(len(cols)); cols.append(r[k])
        at.append(row)
    return System(b, c, E, r, cols, at)
def three_system(b, x):
    h = 3*x - b; s = steps(x, h); r = [sum(s[(n - e) % h] for e in range(3)) - 1 for n in range(h)]
    return System(b, 3*b - x, 3, r, [sum(r[(j + e) % h] for e in range(3)) - s[j] for j in range(h)], [[(n - e) % h for e in range(3)] for n in range(h)])
def step3_system(b, c, E):                        # E <= b: array with E rows (the e) and b columns (the levels of B)
    x = b*E - c; m = steps(x, b); return System(b, c, E, [1]*b, [E - v for v in m], [[(r - e) % b for e in range(E)] for r in range(b)])
def color(edges, n, K, G):                        # Koenig: proper edge coloring with n colors, bit masks of the free colors
    full = (1 << n) - 1; fr = [full]*K; fc = [full]*G; R = [dict() for _ in range(K)]; C = [dict() for _ in range(G)]
    for k, g in edges:
        both = fr[k] & fc[g]
        if not both:
            a = (fr[k] & -fr[k]).bit_length() - 1; z = (fc[g] & -fc[g]).bit_length() - 1; path = []; col, node, side = a, g, 1          # walk from g along a, z, a, ...
            while True:
                nxt = (C[node] if side else R[node]).get(col)
                if nxt is None: break
                path.append(((nxt, node) if side else (node, nxt), col)); node = nxt; side ^= 1; col = z if col == a else a
            for (u, v), t in path: del R[u][t]; del C[v][t]
            for (u, v), t in path: w = z if t == a else a; R[u][w] = v; C[v][w] = u
            for u, v in {(p[0]) for p in path}:
                for M, f, i in ((R, fr, u), (C, fc, v)):
                    for t in (a, z): f[i] = f[i] & ~(1 << t) if t in M[i] else f[i] | (1 << t)
            both = fr[k] & fc[g]; assert both
        t = (both & -both).bit_length() - 1; R[k][t] = g; C[g][t] = k; fr[k] &= ~(1 << t); fc[g] &= ~(1 << t)
    cl = [set() for _ in range(n)]
    for k in range(K):
        for t, g in R[k].items(): cl[t].add((k, g))
    return cl
def level(cl, size):                              # exchange along alternating paths until every color has the size 4
    while True:
        cl.sort(key=len); lo, hi = cl[0], cl[-1]
        if len(lo) == size == len(hi): return cl
        if len(hi) - len(lo) < 2: return None
        U = {}
        for name, S in ((0, lo), (1, hi)):
            for k, g in S: U.setdefault(('r', k), {})[name] = (k, g); U.setdefault(('c', g), {})[name] = (k, g)
        seen = set(); done = False
        for v in U:
            if len(U[v]) == 1 and v not in seen:
                comp = []; node = v; t = next(iter(U[v]))
                while True:
                    seen.add(node); ed = U[node].get(t)
                    if ed is None: break
                    comp.append((t, ed)); node = ('c', ed[1]) if node[0] == 'r' else ('r', ed[0]); t ^= 1
                if sum(1 if t else -1 for t, _ in comp) == 1:
                    for t, ed in comp: (hi if t else lo).discard(ed)
                    for t, ed in comp: (lo if t else hi).add(ed)
                    done = True; break
        assert done
def solve(S, rnd, tries=60, extra=2):
    K, G, E = len(S.rows), len(S.cols), S.E
    for mu in [m for m in range(K//2 + 1) if good(K - 1 - m)][:extra]:
        for _ in range(tries):
            n = [r[:] for r in S.n]; dr = [sum(r) for r in n]; dc = [sum(n[k][g] for k in range(K)) for g in range(G)]; tot = sum(dr); sets = []; ok = True
            for e in range(E):
                ks = sorted(range(K), key=lambda k: (max(dr[k], dc[S.at[k][e]]) + 3*rnd.random())); ks = ks[:2*mu]; rnd.shuffle(ks)          # merge where the degrees are small
                for a, z in zip(ks[::2], ks[1::2]):
                    br, bc = {a, z}, {S.at[a][e], S.at[z][e]}; pick = []; big = max(max(dr), max(dc))
                    for _ in range(3):
                        best = None
                        for k in range(K):
                            if k in br: continue
                            for g in range(G):
                                if g in bc or not n[k][g]: continue
                                w = 4.0**(dr[k] - big) + 4.0**(dc[g] - big) + 1e-3*rnd.random()
                                if best is None or w > best[0]: best = (w, k, g)
                        if best is None: ok = False; break
                        _, k, g = best; br.add(k); bc.add(g); pick.append((k, g)); n[k][g] -= 1; dr[k] -= 1; dc[g] -= 1; tot -= 1
                    if not ok: break
                    sets.append((('z', e, a, z), pick))
                if not ok: break
            if not ok: continue
            if tot % 4:                           # one matching of six, at the largest degrees
                br, bc, pick = set(), set(), []; big = max(max(dr), max(dc))
                for _ in range(6):
                    best = None
                    for k in range(K):
                        if k in br: continue
                        for g in range(G):
                            if g in bc or not n[k][g]: continue
                            w = 4.0**(dr[k] - big) + 4.0**(dc[g] - big) + 1e-3*rnd.random()
                            if best is None or w > best[0]: best = (w, k, g)
                    if best is None: break
                    _, k, g = best; br.add(k); bc.add(g); pick.append((k, g)); n[k][g] -= 1; dr[k] -= 1; dc[g] -= 1; tot -= 1
                if len(pick) < 6: continue
                sets.append((None, pick))
            q = tot//4
            if max(max(dr), max(dc)) > q: continue
            edges = [(k, g) for k in range(K) for g in range(G) for _ in range(n[k][g])]; rnd.shuffle(edges); cl = level(color(edges, q, K, G), 4)
            if cl is None: continue
            return mu, sets + [(None, sorted(s)) for s in cl]
    return None
def check(S, mu, sets):                           # from nothing but S and the sets: every full cell once, every zeta once, all sets are rook sets of even size >= 4, the L_e are good
    K, G, E = len(S.rows), len(S.cols), S.E; n = [r[:] for r in S.n]; Z = {e: [] for e in range(E)}
    for z, cells in sets:
        r = [k for k, _ in cells]; c = [g for _, g in cells]
        if z: _, e, a, y = z; Z[e] += [a, y]; r += [a, y]; c += [S.at[a][e], S.at[y][e]]
        size = len(cells) + (1 if z else 0)
        if len(set(r)) != len(r) or len(set(c)) != len(c) or size % 2 or size < 4: return False
        for k, g in cells: n[k][g] -= 1
    return not any(map(any, n)) and all(len(v) == len(set(v)) == 2*mu for v in Z.values()) and good(K - 1 - mu) and (S.b*S.c - E) % 2 == 0 and E*(K - mu) + sum(len(c) + (1 if z else 0) for z, c in sets) == S.b*S.c
if __name__ == '__main__':
    rnd = random.Random(5)
    if sys.argv[1] == 'list':
        N, L = last(12, 30); todo = [(k, b, E, x, fat_system(b, E, x) if k == 'b' else three_system(b, x)) for k, b, E, x in L if k in 'bc'] + [('3', b, E, b*E - c, step3_system(b, c, E)) for b, c, E in ((12, 13, 4), (12, 14, 4), (12, 15, 4), (14, 15, 4))]; bad = []; good_ = 0
        for k, b, E, x, S in todo:
            r = solve(S, rnd)
            if r and check(S, *r): good_ += 1
            else: bad.append((k, b, E, x))
        print(len(todo), 'sizes,', good_, 'cut and checked, left:', bad)
        # does check() notice mistakes?
        S = todo[5][4]; mu, sets = solve(S, rnd); w = [(z, list(c)) for z, c in sets]; w[-1][1][0] = w[-2][1][0]; a = check(S, mu, w); w = [(z, list(c)) for z, c in sets][:-1]; e = check(S, mu, w); w = [(z, list(c)) for z, c in sets]; i = next(i for i, (z, _) in enumerate(w) if z) if mu else 0; print('wrong ones refused:', not a, not e)
