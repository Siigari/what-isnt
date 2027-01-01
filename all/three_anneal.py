"""Finds the tidy designs of three_design.py by simulated annealing: singles of each row are swapped between columns until every column and every row adds up to 0. The result is checked again with fractions (three_design.exact).
python three_anneal.py spins seconds c c c ..."""
import sys, time, json, random, numpy as np; from numba import njit; import three_design as D
@njit(cache=True)
def anneal(seed, steps, T0, T1, nslot, slot_item, slot_col, row_of_slot, rowptr, val, colkind, colg, colsgn, dm, da, db, rowsum, link, ncol):
    np.random.seed(seed); ng = len(dm); S = np.zeros(ncol); item = slot_item.copy(); colslots = -np.ones((ncol, 3), np.int64); fill = np.zeros(ncol, np.int64)
    for s in range(nslot): S[slot_col[s]] += val[item[s]]; colslots[slot_col[s], fill[slot_col[s]]] = s; fill[slot_col[s]] += 1
    # items inside a column: singles from the slots, plus the domino cell itself (its item number is stored in colsgn as index: handled through link rows of domino cells)
    def_pen = 3.0
    def colviol(c):
        v = 0
        for i in range(fill[c]):
            a = item[colslots[c, i]]
            if colkind[c] >= 0 and link[a, colkind[c]]: v += 1
            for j in range(i + 1, fill[c]):
                if link[a, item[colslots[c, j]]]: v += 1
        return v
    P = np.zeros(ng, np.int64); Q = np.zeros(ng, np.int64)
    for c in range(ncol):
        if colg[c] >= 0:
            if colsgn[c] > 0: P[colg[c]] = c
            else: Q[colg[c]] = c
    R = rowsum.copy()
    for g in range(ng): e = (S[Q[g]] - S[P[g]]) / 2; R[da[g]] += e; R[db[g]] -= e
    def local(c):
        g = colg[c]
        if g < 0: return abs(S[c])
        e = (S[Q[g]] - S[P[g]]) / 2; return abs(S[P[g]] + S[Q[g]]) + max(0.0, abs(e) - dm[g])
    viol = 0.0; E1 = 0.0
    for c in range(ncol): viol += colviol(c)
    for g in range(ng): E1 += local(P[g])
    for c in range(ncol):
        if colg[c] < 0: E1 += abs(S[c])
    lam = np.log(T1 / T0) / steps
    for it in range(steps):
        T = T0 * np.exp(lam * it); r = np.random.randint(3); n = rowptr[r + 1] - rowptr[r]
        if n < 2: continue
        i = rowptr[r] + np.random.randint(n); j = rowptr[r] + np.random.randint(n)
        if i == j: continue
        ci, cj = slot_col[i], slot_col[j]; gi, gj = colg[ci], colg[cj]; same = gi >= 0 and gi == gj
        old = local(ci) + (0.0 if same else local(cj)) + def_pen * (colviol(ci) + colviol(cj)) + abs(R[0]) + abs(R[1]) + abs(R[2]); R0, R1, R2 = R[0], R[1], R[2]
        for g in (gi, gj):
            if g >= 0 and not (same and g == gj and False): pass
        if gi >= 0: e = (S[Q[gi]] - S[P[gi]]) / 2; R[da[gi]] -= e; R[db[gi]] += e
        if gj >= 0 and not same: e = (S[Q[gj]] - S[P[gj]]) / 2; R[da[gj]] -= e; R[db[gj]] += e
        a, b = item[i], item[j]; S[ci] += val[b] - val[a]; S[cj] += val[a] - val[b]; item[i], item[j] = b, a
        if gi >= 0: e = (S[Q[gi]] - S[P[gi]]) / 2; R[da[gi]] += e; R[db[gi]] -= e
        if gj >= 0 and not same: e = (S[Q[gj]] - S[P[gj]]) / 2; R[da[gj]] += e; R[db[gj]] -= e
        new = local(ci) + (0.0 if same else local(cj)) + def_pen * (colviol(ci) + colviol(cj)) + abs(R[0]) + abs(R[1]) + abs(R[2])
        if new > old and np.random.random() >= np.exp((old - new) / T):
            S[ci] -= val[b] - val[a]; S[cj] -= val[a] - val[b]; item[i], item[j] = a, b; R[0], R[1], R[2] = R0, R1, R2
        elif it % 64 == 0 or T < .6:
            tot = abs(R[0]) + abs(R[1]) + abs(R[2])
            if tot < 1e-9:
                bad = 0.0
                for g in range(ng): bad += local(P[g])
                for c in range(ncol): bad += colviol(c) + (abs(S[c]) if colg[c] < 0 else 0.0)
                if bad < 1e-9: return 0.0, item
    bad = abs(R[0]) + abs(R[1]) + abs(R[2])
    for g in range(ng): bad += local(P[g])
    for c in range(ncol): bad += colviol(c) + (abs(S[c]) if colg[c] < 0 else 0.0)
    return bad, item
def prepare(pat, c):
    items, links, dom = [], [], []
    for ch in pat:
        prev = None
        for x in ch:
            m = x[0]
            if x[1] == 'S':
                a = b = len(items); items.append((x[2], 's', m))
                if m: b = len(items); items.append((x[3], 's', -m))
                cur = ([a], [b]); links += [(a, b)] if m == .5 else []
            else: g = len(dom); a = len(items); dom.append((m, x[3], x[4], x[2])); items += [(x[3], 'd', g, 1), (x[4], 'd', g, -1)]; cur = ([a, a + 1],) * 2
            if prev: links += [(p, q) for s in (0, 1) for p in prev[s] for q in cur[s]]
            prev = cur
    n = len(items); L = np.zeros((n, n), np.bool_)
    for p, q in links: L[p, q] = L[q, p] = True
    kind, colg, sgn = [], [], []; need = [[], [], []]
    for i, t in enumerate(items):
        if t[1] == 'd': k = len(kind); kind.append(i); colg.append(t[2]); sgn.append(t[3]); [need[r].append(k) for r in range(3) if r != t[0]]
    while len(kind) < c: k = len(kind); kind.append(-1); colg.append(-1); sgn.append(0); [need[r].append(k) for r in range(3)]
    si, sc, rs, ptr = [], [], [], [0]
    for r in range(3):
        s = [i for i, t in enumerate(items) if t[0] == r and t[1] == 's']
        if len(s) != len(need[r]): return None
        si += s; sc += need[r]; rs += [r] * len(s); ptr.append(len(si))
    val = np.array([t[2] if t[1] == 's' else 0. for t in items], float); return items, dom, links, L, np.array(kind), np.array(colg), np.array(sgn), np.array(si), np.array(sc), np.array(rs), np.array(ptr), val
def run(spins, c, T, seed=0):
    rng = random.Random(seed); t0 = time.time(); N = 3 * c // spins; best = 9e9; n = 0
    while time.time() - t0 < T:
        nR = c // 2 if c % 2 == 0 and N % 2 == 0 else (c - rng.choice([1, 3, 5, 7])) // 2 if c % 2 else (c - rng.choice([0, 2, 4])) // 2
        if nR < 0: continue
        p = D.pattern(spins, c, rng, nR, 200)
        if p is None: continue
        if N % 2 == 0 and any(sum((x[1] == 'S') * ((x[2] == r) + (x[3] == r)) for ch in p for x in ch) % 2 for r in range(3)): continue
        z = prepare(p, c)
        if z is None: continue
        items, dom, links, L, kind, colg, sgn, si, sc, rs, ptr, val = z; rowsum = np.array([sum(t[2] for t in items if t[0] == r and t[1] == 's') for r in range(3)], float); si = si.copy()
        for r in range(3): q = si[ptr[r]:ptr[r + 1]].copy(); np.random.default_rng(rng.randrange(1 << 30)).shuffle(q); si[ptr[r]:ptr[r + 1]] = q
        E, it = anneal(rng.randrange(1 << 30), 1500000, max(2., c / 3), .08, len(si), si, sc, rs, ptr, val, kind, colg, sgn, np.array([d[0] for d in dom] or [0.], float)[:len(dom)], np.array([d[1] for d in dom], np.int64), np.array([d[2] for d in dom], np.int64), rowsum, L, c); n += 1; best = min(best, E)
        if E == 0:
            col = [None] * len(items)
            for s, i in enumerate(it): col[i] = int(sc[s])
            for k, i in enumerate(kind):
                if i >= 0: col[i] = k
            e = D.exact(items, col, [(a, b) for a, b in links], [d[0] for d in dom], c)
            if e is not None: return dict(spins=spins, c=c, N=N, pattern=p, col=col, e=[str(e[g]) for g in range(len(dom))], seconds=round(time.time() - t0, 1), runs=n)
    print('    3 x %d: %d runs, best %.1f' % (c, n, best)); return None
if __name__ == '__main__':
    k = int(sys.argv[1])
    for c in map(int, sys.argv[3:]):
        d = run(k, c, float(sys.argv[2])); print(k, 'spin(s), 3 x %d, N = %d:' % (c, 3 * c // k), 'FOUND in %.1f s, run %d' % (d['seconds'], d['runs']) if d else 'nothing', flush=True)
        if d: json.dump(d, open('seeds/tidy-%d-%d.json' % (k, c), 'w'))
