# The knots the strict test couldn't decide, once more with a symmetry built in: every part gets a clock, and only entries whose clocks add up to zero may be there.
# Then the strict test only has to look at the conditions the symmetry leaves over. If the map is onto those, an exact knot sits right next to the found one.
import sys, time, itertools, numpy as np
from math import prod
from lm import Knot
def sets(D): 
    n = len(D); out = []
    for p, _, a, _, _ in Knot(D).E:
        for k in range(1, n):
            if prod(D[i] for i in p[:k]) == a: out.append(tuple(p[:k])); break
    return out
def test(z, D, ch, m):
    E = sets(D); F = []
    for S in E:
        idx = list(itertools.product(*[range(D[i]) for i in S])); q = [sum(ch[i][x] for i, x in zip(S, s)) % m for s in idx]
        F += [(S, idx[i], idx[j]) for i in range(len(idx)) for j in range(len(idx)) if q[i] == q[j]]
    nz = [t for t in itertools.product(*[range(d) for d in D]) if sum(ch[i][x] for i, x in enumerate(t)) % m == 0]; pos = {t: i for i, t in enumerate(nz)}; J = np.zeros((len(F), 2 * len(nz)), complex); off = 0.; G = np.zeros((len(F), len(F)))
    for f, (S, s, t) in enumerate(F):
        O = [i for i in range(4) if i not in S]; val = 0
        for r in itertools.product(*[range(D[i]) for i in O]):
            u, v = [0] * 4, [0] * 4
            for i, x, y in zip(S, s, t): u[i], v[i] = x, y
            for i, x in zip(O, r): u[i] = v[i] = x
            u, v = tuple(u), tuple(v); a, b = pos.get(u), pos.get(v)
            if a is not None and b is not None: J[f, a] += np.conj(z[v]); J[f, len(nz) + b] += z[u]; val += z[u] * np.conj(z[v])
        off += abs(val - (s == t) / prod(D[i] for i in S)) ** 2
    key = [({i: (x, y) for i, x, y in zip(S, s, t)}) for S, s, t in F]
    for f in range(len(F)):
        for g in range(f, len(F)):
            A, B = key[f], key[g]; w = 1.
            for i in range(4):
                if i in A and i in B: w *= A[i] == B[i]
                elif i in A: w *= A[i][0] == A[i][1]
                elif i in B: w *= B[i][0] == B[i][1]
                else: w *= D[i]
                if not w: break
            G[f, g] = G[g, f] = w
    need = int((np.linalg.eigvalsh(G) > 1e-9).sum()); s = np.linalg.svd(J, compute_uv=False); rank = int((s > 1e-9 * s[0]).sum()); return need, rank, s[rank - 1], np.sqrt(off), len(nz)
if __name__ == '__main__':
    D = tuple(map(int, sys.argv[1].split(','))); secs = float(sys.argv[2]); rng = np.random.default_rng(int(sys.argv[3])); t0 = time.time(); K = Knot(D); n = hit = 0; best = None
    while time.time() - t0 < secs:
        m = int(rng.integers(2, 9)); ch = [rng.integers(0, m, size=d) for d in D]; mask = np.zeros(D, bool)
        for t in itertools.product(*[range(d) for d in D]): mask[t] = sum(ch[i][x] for i, x in enumerate(t)) % m == 0
        if mask.sum() < max(D) * 2 or any((mask.sum(axis=tuple(j for j in range(4) if j != i)) == 0).any() for i in range(4)): continue
        z = (rng.normal(size=D) + 1j * rng.normal(size=D)) * mask; z /= np.linalg.norm(z); z, f = K.solve(z, tmax=4); n += 1
        if f > 1e-24: continue
        hit += 1; need, rank, smin, off, k = test(z, D, ch, m)
        if best is None or (rank == need, -k) > (best[0] == best[1], -best[4]):
            best = (rank, need, smin, off, k, m); np.savez('sym-%s.npz' % '-'.join(map(str, D)), z=z, m=m, **{'c%d' % i: c for i, c in enumerate(ch)})
            if rank == need and time.time() - t0 > secs * .5: break
    print(*D, 'tries', n, 'knots', hit, ('CERTAIN' if best[0] == best[1] else 'not yet') + ' conditions %d of %d, smallest %.1e, off %.0e, entries %d, clock of %d' % (best[0], best[1], best[2], best[3], best[4], best[5]) if best else 'nothing', flush=True)
