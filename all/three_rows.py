"""THREE ROWS, everything together: for every c >= 3 and every N >= 3 that divides 3c, k = 3c/N copies of a spin with N levels split C^3 x C^c evenly.
1. If 3 divides N = 3n, 3 x c is c/n pieces 3 x n with one spin each (n >= 3); n = 1 and n = 2 use the pieces 3x3, 3x4, 3x5 (N = 3) and 3x4, 3x6 (N = 6) of spin_cert.py. If not, 3 x c is c/N pieces 3 x N with three spins each.
2. One spin on 3 x n: n = 3 ... 20 proven one by one (three_base.py 1,n). Tidy designs (seeds/tidy-1-n.json) in every class n mod 18, and the block ONE adds 18 columns to a tidy design.
3. Three spins on 3 x N, N not divisible by 3: N = 4, 5, 7, 8, 10, 11, 13, 14 proven one by one (three_base.py 3,N). Tidy designs in every class N mod 12, and the block THREE adds 12.
This program checks the designs with fractions, checks that all classes are there, and builds and measures large ones."""
import json, glob, re, itertools, sys, numpy as np; from fractions import Fraction as F; from three_anneal import prepare; import three_design as D; from three_block import ONE, THREE, add, miss, test
def load(k, c):
    d = json.load(open('seeds/tidy-%d-%d.json' % (k, c))); pat = [[tuple(x) for x in ch] for ch in d['pattern']]; items, dom, links = prepare(pat, c)[:3]; e = D.exact(items, d['col'], links, [x[0] for x in dom], c); return pat, items, dom, d['col'], e, links
def legal(pat, k, c):                                                     # the links that prepare() makes are all links, no two mixed magnitudes are neighbours, 1/2 is never mixed
    N = 3 * c // k; ok = len(pat) == k
    for ch in pat: ok &= [x[0] for x in ch] == [m / 2 for m in range((N - 1) % 2, N, 2)] and all(not (a[1] == b[1] == 'R') for a, b in zip(ch, ch[1:])) and all(x[0] >= 1 for x in ch if x[1] == 'R')
    return ok
def avoided(ch): t = ch[-1]; return {0, 1, 2} - ({t[2], t[3]} if t[1] == 'S' else {t[3], t[4]})      # rows that |j> and |-j> do not touch
def match(k, pat):                                                        # which row is avoided by which spin: rows are then renamed so that spin u avoids row u (one spin: row 0)
    A = [avoided(ch) for ch in pat]
    for p in itertools.permutations(range(3), k):
        if all(p[u] in A[u] for u in range(k)): return p
    return None
def matrix(k, c, rename):
    pat, items, dom, col, e, links = load(k, c); N = 3 * c // k; V = np.zeros((3 * c, 3 * c), complex); it = iter(range(len(items))); pos = lambda i: rename[items[i][0]] * c + col[i]; lev = lambda u, m: int(round((N - 1) / 2 - m)) * k + u; g = 0
    for u, ch in enumerate(pat):
        for x in ch:
            m = x[0]
            if x[1] == 'S':
                V[pos(next(it)), lev(u, m)] = 1
                if m: V[pos(next(it)), lev(u, -m)] = 1
            else: a, b = next(it), next(it); t = np.arccos(float(e[g]) / m) / 2; V[pos(a), lev(u, m)], V[pos(b), lev(u, m)], V[pos(a), lev(u, -m)], V[pos(b), lev(u, -m)] = np.cos(t), np.sin(t), -np.sin(t), np.cos(t); g += 1
    return V
if __name__ == '__main__':
    have = {1: [], 3: []}; bad = 0; worst = 0
    for f in glob.glob('seeds/tidy-*.json'): k, c = map(int, re.findall(r'\d+', f.replace('\\', '/').split('/')[-1])); have[k].append(c)
    for k, block, w, first in ((1, ONE, 18, range(3, 21)), (3, THREE, 12, (4, 5, 7, 8, 10, 11, 13, 14))):
        good = []
        for c in sorted(have[k]):
            pat, items, dom, col, e, links = load(k, c); m = match(k, pat)
            if e is None or not legal(pat, k, c): bad += 1; print('BAD', k, c); continue
            if m is None: print('   ', k, 'spins, 3 x %d: right, but the tops leave no free rows' % c); continue
            good.append(c)
        need = [r for r in range(w) if k == 1 or r % 3]; miss_ = [r for r in need if not any(c % w == r for c in good)]; start = {r: min(c for c in good if c % w == r) for r in need if r not in miss_}
        gaps = [c for r, s in start.items() for c in range(r if r >= 3 else r + w, s, w) if c not in first]; print(k, 'spin(s): %d tidy designs right (fractions);' % len(good), 'classes mod %d without one:' % w, miss_, '| sizes below the first design that are not proven one by one:', gaps); bad += len(miss_) + len(gaps)
        j = [x / 2 for x in range(3 if k == 3 else 8, 2000)]; assert all(test(block, x) for x in j)
        for c in sorted(start.values()):
            if len(sys.argv) > 1 and 3 * c > int(sys.argv[1]): continue
            p = match(k, load(k, c)[0]); ren = {p[u]: u for u in range(k)}; rest = [x for x in range(3) if x not in ren.values()]; ren.update({r: rest.pop(0) for r in range(3) if r not in ren})
            V = matrix(k, c, ren); N = 3 * c // k; a = miss(V, c, N); V, c2, N2 = add(V, 1 if k == 1 else 3, c, N, block); b = miss(V, c2, N2); worst = max(worst, a, b)
            if c < 12: V, c2, N2 = add(V, 1 if k == 1 else 3, c2, N2, block); worst = max(worst, miss(V, c2, N2))
    print('built and measured, with one or two blocks added: worst miss %.0e' % worst); print('all ok' if not bad and worst < 1e-12 else 'BAD'); sys.exit(int(bool(bad) or worst > 1e-12))
