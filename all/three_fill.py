"""Tidy designs for three rows (see three_design.py), found by filling the columns domino by domino at random, compiled. Results are checked again with fractions.
python three_fill.py spins seconds c c c ..."""
import sys, time, json, random, numpy as np; from numba import njit; import three_design as D; from three_anneal import prepare
@njit(cache=True)
def fill(seed, tries, val, row, S0, ptr, dm, da, db, dt, P, Q, link, extra, rowsum, order_noise):
    np.random.seed(seed); ng = len(dm); n = len(val); nS = len(S0); best = 1e9; free = np.zeros((3, nS), np.int64); nf = np.zeros(3, np.int64); cols = np.zeros((2 * ng + extra, 3), np.int64); e = np.zeros(ng); filled = 0
    for t in range(tries):
        for r in range(3):
            nf[r] = ptr[r + 1] - ptr[r]
            for i in range(nf[r]): free[r, i] = S0[ptr[r] + i]
        k = 0; ok = True
        for _ in range(extra):                                          # columns of three singles
            got = False
            for _2 in range(400):
                i0, i1 = np.random.randint(nf[0]), np.random.randint(nf[1]); x, y = free[0, i0], free[1, i1]
                if link[x, y]: continue
                for i2 in range(nf[2]):
                    z = free[2, i2]
                    if val[x] + val[y] + val[z] == 0 and not link[x, z] and not link[y, z]:
                        cols[k, 0], cols[k, 1], cols[k, 2] = x, y, z; k += 1; free[0, i0] = free[0, nf[0] - 1]; free[1, i1] = free[1, nf[1] - 1]; free[2, i2] = free[2, nf[2] - 1]; nf -= 1; got = True; break
                if got: break
            if not got: ok = False; break
        if not ok: continue
        o = np.argsort(dm + np.random.random(ng) * order_noise)
        for q in range(ng):
            g = o[q]; m, a, b, c = dm[g], da[g], db[g], dt[g]; bq = 1e9; bx = by = bz = bw = -1; lim = 40 if q < ng - 2 else nf[b] * nf[c]
            for h in range(lim):
                if q < ng - 2: i, j = np.random.randint(nf[b]), np.random.randint(nf[c])
                else: i, j = h // nf[c], h % nf[c]
                x, y = free[b, i], free[c, j]; s = val[x] + val[y]
                if abs(s) > m or abs(s) > bq or link[x, P[g]] or link[y, P[g]] or link[x, y]: continue
                off = np.random.randint(nf[a])
                for z_ in range(nf[a]):
                    iz = (z_ + off) % nf[a]; z = free[a, iz]
                    if link[z, Q[g]]: continue
                    for iw in range(nf[c]):
                        w = free[c, iw]
                        if iw != j and val[z] + val[w] == -s and not link[w, Q[g]] and not link[w, z]:
                            u = abs(s) + np.random.random() * 3
                            if u < bq: bq = u; bx, by, bz, bw = i, j, iz, iw
                            break
                    if bq < 1e8 and np.random.random() < .5: break
            if bx < 0: ok = False; break
            x, y, z, w = free[b, bx], free[c, by], free[a, bz], free[c, bw]; e[g] = -(val[x] + val[y]); cols[k, 0], cols[k, 1], cols[k, 2] = P[g], x, y; cols[k + 1, 0], cols[k + 1, 1], cols[k + 1, 2] = Q[g], z, w; k += 2
            nf[b] -= 1; free[b, bx] = free[b, nf[b]]; nf[a] -= 1; free[a, bz] = free[a, nf[a]]
            hi, lo = max(by, bw), min(by, bw); nf[c] -= 1; free[c, hi] = free[c, nf[c]]; nf[c] -= 1; free[c, lo] = free[c, nf[c]]
        if not ok: continue
        filled += 1; R0, R1, R2 = rowsum[0], rowsum[1], rowsum[2]
        for g in range(ng):
            for r, s in ((da[g], 1.), (db[g], -1.)):
                if r == 0: R0 += s * e[g]
                elif r == 1: R1 += s * e[g]
                else: R2 += s * e[g]
        d = abs(R0) + abs(R1) + abs(R2); best = min(best, d)
        if d < 1e-9: return 0., filled, cols
    return best, filled, cols
def run(spins, c, T, seed=0):
    rng = random.Random(seed); t0 = time.time(); N = 3 * c // spins; best = 9e9; n = tot = 0
    while time.time() - t0 < T:
        nR = c // 2 if N % 2 == 0 else (c - rng.choice([1, 3, 5, 7])) // 2 if c % 2 else (c - rng.choice([0, 2, 4])) // 2
        if nR < 0: continue
        p = D.pattern(spins, c, rng, nR, 200)
        if p is None: continue
        if N % 2 == 0 and any(sum((x[1] == 'S') * ((x[2] == r) + (x[3] == r)) for ch in p for x in ch) % 2 for r in range(3)): continue
        if spins == 3:                                                    # the tops |j>, |-j> of the three spins must leave three different rows free, so that the block THREE can be added
            A = [{0, 1, 2} - ({x[2], x[3]} if x[1] == 'S' else {x[3], x[4]}) for x in (ch[-1] for ch in p)]
            if not any(q[0] in A[0] and q[1] in A[1] and q[2] in A[2] for q in ((0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0))): continue
        z = prepare(p, c)
        if z is None: continue
        items, dom, links, L, kind, colg, sgn, si, sc, rs, ptr, val = z; rowsum = np.array([sum(t[2] for t in items if t[0] == r and t[1] == 's') for r in range(3)], float); ng = len(dom); P = np.zeros(ng, np.int64); Q = np.zeros(ng, np.int64)
        for i, t in enumerate(items):
            if t[1] == 'd': (P if t[3] > 0 else Q)[t[2]] = i
        A = lambda j, ty: np.array([d[j] for d in dom], ty) if ng else np.zeros(0, ty)
        E, f, cols = fill(rng.randrange(1 << 30), 3000, val, np.array([t[0] for t in items]), si, ptr, A(0, float), A(1, np.int64), A(2, np.int64), A(3, np.int64), P, Q, L, c - 2 * ng, rowsum, 2. if rng.random() < .7 else 6.); n += 1; tot += f; best = min(best, E)
        if E == 0:
            col = [None] * len(items)
            for k, t in enumerate(cols):
                for i in t: col[int(i)] = k
            e = D.exact(items, col, [(a, b) for a, b in links], [d[0] for d in dom], c)
            if e is not None: return dict(spins=spins, c=c, N=N, pattern=p, col=col, e=[str(e[g]) for g in range(ng)], seconds=round(time.time() - t0, 1), runs=n)
            print('    a hit that fails the exact check', flush=True)
    print('    3 x %d: %d patterns, %d filled, best %.1f' % (c, n, tot, best)); return None
if __name__ == '__main__':
    k = int(sys.argv[1])
    for c in map(int, sys.argv[3:]):
        d = run(k, c, float(sys.argv[2]), int(__import__('os').environ.get('SEED', 0))); print(k, 'spin(s), 3 x %d, N = %d:' % (c, 3 * c // k), 'FOUND in %.1f s' % d['seconds'] if d else 'nothing', flush=True)
        if d: json.dump(d, open('seeds/tidy-%d-%d.json' % (k, c), 'w'))
