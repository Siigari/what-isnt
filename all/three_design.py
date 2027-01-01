"""THREE ROWS, tidy designs: every link m -> m+1 has no partial traces by itself (so blocks of three_block.py can be added).
Magnitudes from the middle outwards. Type S: +m and -m are single cells. Type R: they are mixed on a domino, diagonal entries e, -e with |e| <= m. Two linked cells differ in row and column. Rows are chosen by a random search, columns and the numbers e by a
mixed integer program (HiGHS in scipy).   python three_design.py spins c seconds"""
import sys, random, time, itertools, json, numpy as np; from scipy.optimize import milp, LinearConstraint, Bounds; from scipy.sparse import coo_matrix
def pattern(spins, c, rng, nR, tries=400):                                 # list per spin of (m, 'S', r+, r-) or (m, 'R', third row, row of P, row of Q)
    N = 3 * c // spins; mags = [m / 2 for m in range((N - 1) % 2, N, 2)]; best = None
    for _ in range(tries):
        cnt = [0, 0, 0]; out = []; ok = True; left = nR
        quota = [nR // spins + (u < nR % spins) for u in range(spins)]; rng.shuffle(quota)
        for u in range(spins):
            q = quota[u]; pos = [i for i, m in enumerate(mags) if m >= 1]; R = set(); rng.shuffle(pos)
            for i in pos:
                if len(R) < q and i - 1 not in R and i + 1 not in R: R.add(i)
            if len(R) < q: ok = False; break
            ch = []
            for i, m in enumerate(mags):
                need = [None, None]; forb = [set(), set()]
                if i:
                    p = ch[-1]
                    if p[1] == 'R': need = [p[2], p[2]]
                    else: forb = [{p[2]}, {p[3]}]
                if i in R:
                    p = ch[-1]
                    if p[2] != p[3]: ok = False; break
                    t = p[2]; a, b = [r for r in range(3) if r != t]; a, b = (a, b) if rng.random() < .5 else (b, a); ch.append((m, 'R', t, a, b)); cnt[a] += 1; cnt[b] += 1; continue
                rows = []
                for s in (0, 1): rows.append([r for r in range(3) if r not in forb[s] and (need[s] is None or r == need[s])])
                P = [(x, y) for x in rows[0] for y in rows[1] if (m > 0 or x == y) and (m != .5 or x != y) and (i + 1 not in R or x == y)]
                if not P: ok = False; break
                x, y = min(P, key=lambda t: cnt[t[0]] + (cnt[t[1]] if m else 0) + 1.2 * rng.random()); ch.append((m, 'S', x, y)); cnt[x] += 1
                if m: cnt[y] += 1
            if not ok: break
            out.append(ch)
        if ok and cnt == [c, c, c]: return out
    return None
def solve(pat, c, T):
    items = []; ident = {}                                                 # (row, kind, value or domino, sign)
    links = []; dom = []
    for u, ch in enumerate(pat):
        prev = None
        for x in ch:
            m = x[0]
            if x[1] == 'S':
                a = len(items); items.append((x[2], 's', m)); b = a
                if m: b = len(items); items.append((x[3], 's', -m))
                cur = ([a], [b])
                if m == .5: links.append((a, b))
            else: g = len(dom); dom.append(m); a = len(items); items += [(x[3], 'd', g, 1), (x[4], 'd', g, -1)]; cur = ([a, a + 1], [a, a + 1]); links.append((a, a + 1))
            if prev: links += [(p, q) for s in (0, 1) for p in prev[s] for q in cur[s]]
            prev = cur
    links = [(p, q) for p, q in set(links) if items[p][0] != items[q][0]]; rows = [[i for i, t in enumerate(items) if t[0] == r] for r in range(3)]; fix = {i: k for k, i in enumerate(rows[0])}; I, J, V, lo, hi = [], [], [], [], []; nv = 0; X = {}
    for r in (1, 2):
        for i in rows[r]:
            for k in range(c): X[i, k] = nv; nv += 1
    nx = nv; Y = {}
    for i, t in enumerate(items):
        if t[1] == 'd' and t[0]:
            for k in range(c): Y[i, k] = nv; nv += 1
    E = [nv + g for g in range(len(dom))]; nv += len(dom); L = np.zeros(nv); U = np.ones(nv)
    for (i, k), v in Y.items(): L[v], U[v] = -dom[items[i][2]], dom[items[i][2]]
    for g, v in enumerate(E): L[v], U[v] = -dom[g], dom[g]
    def con(t, a, b): n = len(lo); [(I.append(n), J.append(j), V.append(v)) for j, v in t]; lo.append(a); hi.append(b)
    for r in (1, 2):
        for i in rows[r]: con([(X[i, k], 1) for k in range(c)], 1, 1)
        for k in range(c): con([(X[i, k], 1) for i in rows[r]], 1, 1)
    for i, t in enumerate(items):
        if t[1] == 'd' and t[0]:
            M = dom[t[2]]; con([(Y[i, k], 1) for k in range(c)] + [(E[t[2]], -1)], 0, 0)
            for k in range(c): con([(Y[i, k], 1), (X[i, k], -M)], -np.inf, 0); con([(Y[i, k], -1), (X[i, k], -M)], -np.inf, 0)
    for k in range(c):
        t0 = items[rows[0][k]]; t = [(X[i, k], items[i][2]) for r in (1, 2) for i in rows[r] if items[i][1] == 's'] + [(Y[i, k], items[i][3]) for r in (1, 2) for i in rows[r] if items[i][1] == 'd']; b = 0
        if t0[1] == 's': b = -t0[2]
        else: t.append((E[t0[2]], t0[3]))
        con(t, b, b)
    for r in range(3): con([(E[items[i][2]], items[i][3]) for i in rows[r] if items[i][1] == 'd'], *([-sum(items[i][2] for i in rows[r] if items[i][1] == 's')] * 2))
    for p, q in links:
        if items[p][0] == 0 or items[q][0] == 0:
            p, q = (p, q) if items[p][0] == 0 else (q, p); U[X[q, fix[p]]] = 0
        else: [con([(X[p, k], 1), (X[q, k], 1)], 0, 1) for k in range(c)]
    A = coo_matrix((V, (I, J)), (len(lo), nv)).tocsr(); r = milp(np.zeros(nv), constraints=LinearConstraint(A, lo, hi), integrality=np.r_[np.ones(nx), np.zeros(nv - nx)], bounds=Bounds(L, U), options=dict(time_limit=T))
    if r.x is None: return None
    col = dict(fix); [col.__setitem__(i, k) for (i, k), v in X.items() if r.x[v] > .5]; return items, col, [float(r.x[v]) for v in E], links
def exact(items, col, links, dom_m, c):                                    # e as fractions from the column equations, then every condition again
    from fractions import Fraction as F; e = {}; cells = {(t[0], col[i]): i for i, t in enumerate(items)}
    if len(cells) != 3 * c: return None
    ch = True
    while ch:
        ch = False
        for k in range(c):
            t = [items[cells[r, k]] for r in range(3)]; unk = [x for x in t if x[1] == 'd' and x[2] not in e]
            if len(unk) == 1: s = sum(F(x[2]) if x[1] == 's' else x[3] * e[x[2]] for x in t if x is not unk[0]); e[unk[0][2]] = -s * unk[0][3]; ch = True
    if len(e) < len(dom_m): return None
    val = lambda i: F(items[i][2]) if items[i][1] == 's' else items[i][3] * e[items[i][2]]
    ok = all(sum(val(cells[r, k]) for r in range(3)) == 0 for k in range(c)) and all(sum(val(cells[r, k]) for k in range(c)) == 0 for r in range(3)) and all(abs(e[g]) <= dom_m[g] for g in e) and all(items[p][0] != items[q][0] and col[p] != col[q] for p, q in links); return e if ok else None
def design(spins, c, T, seed=0):
    rng = random.Random(seed); t0 = time.time(); N = 3 * c // spins; n = 0
    while time.time() - t0 < T:
        nR = (c + 1) // 2 if N % 2 == 0 else rng.choice([0, 1, 2, 3]); p = pattern(spins, c, rng, nR); n += 1
        if p is None: continue
        if N % 2 == 0 and nR == c // 2 and any(sum((x[1] == 'S') * ((x[2] == r) + (x[3] == r)) for ch in p for x in ch) % 2 for r in range(3)): continue      # one domino cell per column: then every e is a whole number, and a row with an odd number of half-integers never adds up to 0
        s = solve(p, c, min(12, T - (time.time() - t0) + 1))
        if s:
            items, col, e, links = s; dm = [x[0] for ch in p for x in ch if x[1] == 'R']; ex = exact(items, col, links, dm, c)
            if ex is not None: return dict(spins=spins, c=c, N=N, pattern=p, col=[col[i] for i in range(len(items))], e=[str(ex[g]) for g in range(len(dm))], seconds=round(time.time() - t0, 1))
    return None
if __name__ == '__main__':
    spins, c, T = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); d = design(spins, c, T, int(sys.argv[4]) if len(sys.argv) > 4 else 0); print(spins, 'spin(s), 3 x %d, N = %d:' % (c, 3 * c // spins), 'found in %.1f s, %d dominoes' % (d['seconds'], len(d['e'])) if d else 'nothing in %.0f s' % T, flush=True)
    if d: json.dump(d, open('seeds/tidy-%d-%d.json' % (spins, c), 'w'))
