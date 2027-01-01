"""Theorem 3 (c) close to the edge 2d = bc, for b >= 12: the three steps of the proof as a program. Written by Lucy from the text; the programs of the other Claude, who found the proof, are in second-claude.
e = bc - 2d cells' worth are empty, delta = 1 - omega is the empty part of a cell. A rook set may have the sum 2f of omega with f = 0, 2, 4, 5, 6, ..., or f = 3 if omega is constant on it.
    python thin.py all b0 b1 c1 [k]     every size with b0 <= b <= b1, b <= c <= c1 and e < k c (default 5) that the theorem allows, in fractions
    python thin.py large N seed         N random sizes with 12 <= b <= 60, c <= 400 close to the edge, in fractions
    python thin.py states N seed        N random states, built and measured
    python thin.py count b0 b1 c1       how many allowed sizes with c <= d, 2d < bc are proven"""
import sys, numpy as np; from fractions import Fraction as Q; from math import floor, gcd, comb; from collections import Counter
def step(b, c, e):                                                       # which step of the proof is responsible (0: none)
    odd = b % 2
    if e >= (c if odd else 2 * c): return 1
    if e >= (c - b + 1 if odd else 2 * (c - b) + 4): return 2
    return 3 if e * b >= (3 if odd else 6 if e % 4 else 4) * c else 0
def far(b, c, e):                                                        # step 1: diagonals
    be = b % 2; k = Q(e, c); h = (k - be) / 2; fr = [j * h - floor(j * h) for j in range(c)]; q = h.denominator; F = [2 * x - Q(q - 1, q) for x in fr]; g = [Q(0)] * (b + 1)
    for r in range(1, b): g[r] = Q(1, b - 1) if not be else Q(1, b) if r in (1, b - 1) else Q(b - 2, b * (b - 3))
    return [([(r, (j + r) % c) for r in range(b)], [k / b - F[j] * g[r] + F[j - 1] * g[r + 1] for r in range(b)]) for j in range(c)]
def spin(b, c, n):                                                       # squares of the Clebsch-Gordan coefficients of the spin with n levels, by the three-term recursion of J^2 in a basis without roots; cell (r, s): weights (b-1)/2 - r and (c-1)/2 - s
    out = {}; j1, j2, J = Q(b - 1, 2), Q(c - 1, 2), Q(n - 1, 2)
    for K in range(b + c - 1):
        if abs(j1 + j2 - K) > J: continue
        lo, hi = max(0, K - c + 1), min(b - 1, K); y = [Q(0), Q(1)]
        for r in range(lo, hi + 1):                                      # equation in the place r gives the entry r + 1; the last one has to give 0
            s = K - r; v = -((j1 * (j1 + 1) + j2 * (j2 + 1) + 2 * (j1 - r) * (j2 - s) - J * (J + 1)) * y[-1] + (b - r) * (s + 1) * y[-2])
            if r < hi: y.append(v / ((r + 1) * (c - s)))
            else: assert v == 0
        w = [a * a / (comb(b - 1, r) * comb(c - 1, K - r)) for r, a in zip(range(lo, hi + 1), y[1:])]; t = sum(w)
        for r, a in zip(range(lo, hi + 1), w): out[r, K - r] = a / t
    return out
near = lambda x, y: x[0] == y[0] or x[1] == y[1]
def evens(full, two):                                                    # rook sets full of ones: `two` are loose pairs, then odd sets are taken in twos
    out = []; full = [list(t) for t in full]
    for p in two: t = full.pop(); q = [x for x in t if not any(near(x, y) for y in p)][:2]; assert len(q) == 2; out += [list(p) + q, [x for x in t if x not in q]]
    out += [t for t in full if len(t) % 2 == 0]; odd = [t for t in full if len(t) % 2]; assert len(odd) % 2 == 0
    while odd: p, q = odd.pop(), odd.pop(); a = p[:3]; z = [x for x in q if not any(near(x, y) for y in a)][:3]; assert len(z) == 3; out += [p[3:], [x for x in q if x not in z], a + z]
    return [(t, [Q(0)] * len(t)) for t in out]
def middle(b, c, e):                                                     # step 2: projectors onto spins
    odd = b % 2; g = 1 if (e // 2 - c) % 2 == 0 else 2; ns = [e] if odd else [e // 2 - g, e // 2 + g]; assert all(c - b + 1 <= n <= b + c - 1 and (n - b - c + 1) % 2 == 0 for n in ns); D = Counter()
    for n in ns: D.update(spin(b, c, n))
    sets = {}
    for r in range(b):
        for s in range(c): sets.setdefault((r + s) % c, []).append((r, s))
    out, full, one = [], [], []
    for K, T in sets.items():
        m = sum(D[x] for x in T)
        if m == 0: full.append(T)
        elif (b - m) % 2 == 0: out.append((T, [D[x] for x in T]))
        else: assert m == 1; one.append(T)
    pairs = []; full0 = {}
    for T in one:                                                        # partner: the cells turned by 180 degrees
        k = sorted(T); q = sorted((b - 1 - r, c - 1 - s) for r, s in T)
        if k > q: continue
        assert k != q and q in [sorted(x) for x in one]; cut = []
        for S in (k, q):
            M = Counter(r + s for r, s in S if D[r, s]).most_common(1)[0][0]; z = [x for x in S if sum(x) != M]; assert z and all(D[x] == 0 for x in z); cut.append(z)
        n = 3 if len(cut[0]) >= 3 else 1; cut = [z[:n] for z in cut]; both = cut[0] + cut[1]; assert not any(near(x, y) for i, x in enumerate(both) for y in both[:i])
        for S, z in zip((k, q), cut): S = [x for x in S if x not in z]; out.append((S, [D[x] for x in S]))
        if n == 3: out.append((both, [Q(0)] * 6))
        else: pairs.append(both)
    return out + evens(full, pairs)
def claim(N, b, c):                                                      # step 3: N disjoint rook sets with weights, sum 1 each, equal rows, equal columns
    A, R, C = N // 2, b // 2, c // 2; nN, nb, nc = N % 2, b % 2, c % 2; unit = Q(4, b); kinds = [('a', A if nb else 0, A), ('r', R if nN else 0, R)]; kinds.sort(key=lambda k: k[2])      # the kind with fewer values first
    hold = [k for k, n, _ in kinds for _ in range(n)]; assert len(hold) <= C; room = [Q(2 * N, c) - (Q(2, b) if i < len(hold) else 0) for i in range(C)] + ([Q(N, c) - (Q(1, b) if nN and nb else 0)] if nc else []); assert min(room[:C]) >= unit and min(room) > 0
    L = A * R // gcd(A, R); walk = [(n % A, (n + n // L) % R) if A <= R else ((n + n // L) % A, n % R) for n in range(A * R)]; assert len(set(walk)) == A * R
    ends = [Q(0)]; [ends.append(ends[-1] + x) for x in room]; assert ends[-1] == A * R * unit; parts = [[] for _ in room]
    for n, (a, r) in enumerate(walk):
        lo, hi = n * unit, (n + 1) * unit; p = [(i, min(hi, ends[i + 1]) - max(lo, ends[i])) for i in range(int(lo * C / ends[C]) and max(0, int(lo * C / ends[C]) - 2), len(room)) if ends[i] < hi and ends[i + 1] > lo]; assert 1 <= len(p) <= 2 and sum(x for _, x in p) == unit
        for v, (i, x) in enumerate(p): parts[i].append((a, r, v, x))
    S = [dict() for _ in range(N)]; seen = set()
    def put(i, cell, x): assert cell not in seen and cell not in S[i]; seen.add(cell); S[i][cell] = x
    ww = []
    for i, P in enumerate(parts):
        w = []
        for a, r, v, x in P:
            ok = [t for t in (0, 1) if all((a != a2 or t != t2) and (r != r2 or (t - v) % 2 != (t2 - v2) % 2) for (a2, r2, v2, _), t2 in zip(P, w))]; assert ok; w.append(ok[0])
        if i == C: assert len({p[0] for p in P}) == len(P) == len({p[1] for p in P})
        for (a, r, v, x), t in zip(P, w):
            for q in (0, 1): put(2 * a + q, (2 * r + (q + v) % 2, 2 * i + (q + t) % 2 if i < C else c - 1), x / 2)
        ww.append(w)
    for kind, n, _ in kinds:                                             # single items: a matching between items and pairs of columns
        bins = [i for i, k in enumerate(hold) if k == kind]; j = 0 if kind == 'a' else 1; no = {i: {x for x, m in Counter(p[j] for p in parts[i]).items() if m > 1} for i in bins}; at = {}
        def give(i, seen2):
            for x in range(n):
                if x not in no[i] and x not in seen2:
                    seen2.add(x)
                    if x not in at or give(at[x], seen2): at[x] = i; return True
            return False
        for i in bins: assert give(i, set())
        for x, i in at.items():
            bad = {t if kind == 'a' else (t - p[2]) % 2 for p, t in zip(parts[i], ww[i]) if p[j] == x}; t = min({0, 1} - bad)
            for q in (0, 1): put(2 * x + q if kind == 'a' else N - 1, (b - 1 if kind == 'a' else 2 * x + q, 2 * i + (q + t) % 2), Q(1, b))
    if nN and nb: put(N - 1, (b - 1, c - 1), Q(1, b))
    return S
def right(N, b, c, S):
    row, col = Counter(), Counter(); ok = len(S) == N and len({x for s in S for x in s}) == sum(map(len, S))
    for s in S:
        ok &= sum(s.values()) == 1 and min(s.values()) > 0 and max(s.values()) <= Q(2, b) and len({r for r, _ in s}) == len(s) == len({k for _, k in s})
        for (r, k), x in s.items(): row[r] += x; col[k] += x
    return ok and all(row[r] == Q(N, b) for r in range(b)) and all(col[k] == Q(N, c) for k in range(c))
def close(b, c, e, paint=True):
    odd = b % 2; N = e if odd else e // 2; D = 1 if odd else 2; S = claim(N, b, c); assert right(N, b, c, S); used = {x for s in S for x in s}; out = []
    for s in S:
        cs = {k for _, k in s}; rs = {r for r, _ in s}; T = [(x, D * v) for x, v in s.items()]
        for r in range(b):
            if r not in rs: k = next(k for k in range(c) if k not in cs and (r, k) not in used); cs.add(k); used.add((r, k)); T.append(((r, k), Q(0)))
        out.append(([x for x, _ in T], [v for _, v in T]))
    rest = [(r, k) for r in range(b) for k in range(c) if (r, k) not in used]; K = c - N; assert all(n == K for n in Counter(r for r, _ in rest).values()) and max(Counter(k for _, k in rest).values()) <= K and (b % 2 == 0 or K % 2 == 0)
    if not paint: return out, rest
    from sliding import colour
    return out + evens(colour(rest, K), [])
def sets_for(b, c, e): return [None, far, middle, close][step(b, c, e)](b, c, e)
def good(b, c, d, sets):                                                 # the conditions of the lemma
    cells = [x for T, _ in sets for x in T]; row, col = [Q(0)] * b, [Q(0)] * c; ok = len(cells) == b * c == len(set(cells)); tot = 0
    for T, D in sets:
        m = len(T) - sum(D); f = m / 2; ok &= len({r for r, _ in T}) == len(T) == len({k for _, k in T}) and min(D) >= 0 and max(D) <= 1 and Q(f).denominator == 1 and (f in (0, 2) or f >= 4 or (f == 3 and len(set(D)) == 1)); tot += f
        for (r, k), x in zip(T, D): row[r] += 1 - x; col[k] += 1 - x
    return bool(ok and tot == d and all(x == Q(2 * d, b) for x in row) and all(x == Q(2 * d, c) for x in col))
# ---- the vectors of the lemma
def rows(nu, w):                                                         # real matrix T, orthonormal columns, sum_k T_rk^2 nu_k = w_r (Horn; one rotation for every row, largest w first)
    n = len(w); m = len(nu); lam = np.zeros(n); lam[:m] = nu; U = np.eye(n)[:, :m]; act = list(range(n)); out = np.zeros((n, m))
    for i in np.argsort(-np.asarray(w)):
        hi = [a for a in act if lam[a] >= w[i] - 1e-14] or [max(act, key=lambda a: lam[a])]; p = min(hi, key=lambda a: lam[a]); lo = [a for a in act if a != p and lam[a] <= w[i] + 1e-14]
        if not lo or lam[p] - w[i] < 1e-15: act.remove(p); out[i] = U[p]; continue
        q = max(lo, key=lambda a: lam[a]); s2 = (lam[p] - w[i]) / (lam[p] - lam[q]) if lam[p] > lam[q] else 0.; co, si = (1 - s2) ** .5, s2 ** .5; out[i] = co * U[p] + si * U[q]; U[q] = -si * U[p] + co * U[q]; lam[q] = lam[p] + lam[q] - w[i]; act.remove(p)
    return out
H4 = np.array([[[1, 0], [0, 1]], [[1j, 0], [0, -1j]], [[0, 1j], [1j, 0]], [[0, 1], [-1, 0]]]) / 2 ** .5
def vectors(w):                                                          # u[r, a, i]: lengths w, qubit a mixed in each, sum of the projectors 1
    w = np.array([float(x) for x in w]); f = int(round(w.sum() / 2)); n = len(w)
    if f % 2 == 0: T = rows(np.ones(2 * f), w); return np.einsum('nkx,xai->naki', T.reshape(n, f // 2, 4), H4).reshape(n, 2, f)
    if np.ptp(w) < 1e-12: z = np.exp(2j * np.pi / n); r = np.arange(n)[:, None]; k = np.arange(f); return np.stack([z ** (2 * k * r), np.exp(2j * np.pi * k / f) * z ** ((2 * k + 1) * r)], 1) / n ** .5
    assert f >= 5; u = np.zeros((n, 2, f), complex); at = 0; K = []
    for j in range(3):
        g = []; s = 0.
        while s < 2 - 1e-11: g.append(at); s += w[at]; at += 1
        K.append((g, max(s - 2, 0)))
    rest = list(range(at, n)); h = vectors(np.concatenate([[b for _, b in K], w[rest]])); u[rest, :, 3:] = h[3:]
    for j, (g, be) in enumerate(K):
        nu = [1, 1, be][:min(3, len(g))]; T = rows(np.array(nu, float), w[g]); p = np.zeros((2, 3), complex); q = p.copy(); p[0, j] = p[1, (j + 1) % 3] = 2 ** -.5; q[0, j] = 1j * 2 ** -.5; q[1, (j + 1) % 3] = -1j * 2 ** -.5
        for r, t in zip(g, T):
            u[r, :, :3] = t[0] * p + t[1] * q
            if len(t) > 2: u[r, :, 3:] = t[2] * h[j]
    return u
def state(b, c, d, sets):
    W = np.zeros((2, d, b, c), complex); at = 0
    for T, D in sets:
        f = int((len(T) - sum(D)) / 2)
        if f: r, s = map(np.array, zip(*T)); W[:, at:at + f, r, s] = vectors([1 - x for x in D]).transpose(1, 2, 0); at += f
    assert at == d; return W / (2 * d) ** .5
if __name__ == '__main__':
    a = sys.argv[1]; v = list(map(int, sys.argv[2:])); n = Counter(); bad = []
    if a == 'all':
        k = v[3] if len(v) > 3 else 5
        for b in range(v[0], v[1] + 1):
            for c in range(b, v[2] + 1):
                for e in range(1, min(k * c, b * c - 8 * c + 1)):
                    if (e - b * c) % 2 == 0 and step(b, c, e):
                        n[step(b, c, e)] += 1
                        if not good(b, c, (b * c - e) // 2, sets_for(b, c, e)): bad.append((b, c, e))
        print('%d sizes, step 1: %d, step 2: %d, step 3: %d, bad: %d' % (sum(n.values()), n[1], n[2], n[3], len(bad)), bad[:9])
    elif a == 'large':
        rng = np.random.default_rng(v[1])
        while sum(n.values()) < v[0]:
            b = int(rng.integers(12, 61)); c = int(rng.integers(b, 401)); odd = b % 2; m = 3 if odd else 4; lo = -(-m * c // b); e = int(rng.integers(lo, lo + 9)) if rng.random() < .5 else int(rng.integers(lo, max(lo + 1, 2 * (c - b) + 3)))
            if (e - b * c) % 2 or step(b, c, e) != 3: continue
            N = e if odd else e // 2; out, rest = close(b, c, e, False); D = 1 if odd else 2; n['odd b' if odd else '4 | e' if e % 4 == 0 else 'even b'] += 1
            if not all(sum(x) == D and len(T) == b == len({r for r, _ in T}) == len({s for _, s in T}) for T, x in out): bad.append((b, c, e))
        print('%d large sizes in step 3 %s, bad: %d' % (sum(n.values()), dict(n), len(bad)), bad[:9])
    elif a == 'states':
        from diagonals import miss
        rng = np.random.default_rng(v[1]); worst = 0; L = []
        while len(L) < v[0]:
            b = int(rng.integers(12, 20)); c = int(rng.integers(b, 40)); s = 1 + len(L) % 3; E = [e for e in range(1, min(4 * c, b * c - 8 * c + 1)) if (e - b * c) % 2 == 0 and step(b, c, e) == s]
            if not E: continue
            e = int(rng.choice(E)); d = (b * c - e) // 2; S = sets_for(b, c, e); assert good(b, c, d, S); w = miss(state(b, c, d, S)); worst = max(worst, w); L.append('2x%dx%dx%d' % (b, c, d))
        print(len(L), 'states, AB, AC, AD off by at most %.0e:' % worst, ' '.join(L))
    else:
        from holes import allowed
        for b in range(v[0], v[1] + 1):
            for c in range(b, v[2] + 1):
                for d in range(c, (b * c + 1) // 2):
                    e = b * c - 2 * d
                    if not allowed(b, c, d): continue
                    old = b == c or d <= 2 * c or e >= 4 * c; n['allowed'] += 1; n['open before'] += not old; n['open now'] += not (old or step(b, c, e))
        print(dict(n))
