"""Real states, built from the text of "The edge" and measured.  Lucy, 12-31.  Uses only my own cut.py, tables.py and the vectors of thin.py (Lemma 18 of the paper).
python build2.py KIND ...    kinds: step3 b c E | two b c E (Lemma C (ii)) | simple b E x | fat b E x | three b x | table b E x"""
import sys, random, numpy as np; sys.path.insert(0, '../all')
from thin import vectors, rows as horn
from edge2 import good, steps, case
import cut, tables
from cut import System, solve, check, fat_system, three_system, step3_system
rnd = random.Random(3)
def lemma_d(p, q, N):                             # Y = sum of Y_j on the diagonals of a p x q array: orthonormal vectors Y[i, col, n], and the list of j for every n
    t = N/q; m = steps(N, q); s = q//np.gcd(N, q); Fj = lambda j: (j*N % q)/q - (s - 1)/(2*s); Y = np.zeros((p, q, N)); J = []; at = 0
    for j in range(1, q + 1):
        if p == 2: y = [.5, .5]
        else: y = [t/p + Fj(j-1)/(p-1)] + [(m[j-1] - t/p)/(p-1)]*(p-2) + [t/p - Fj(j)/(p-1)]
        T = horn(np.ones(m[j-1]), np.array(y))
        for i in range(p): Y[i, (j - 1 + i) % q, at:at + m[j-1]] = T[i]
        J += [j - 1]*m[j-1]; at += m[j-1]
    G = Y.reshape(p*q, N); assert abs(G.T @ G - np.eye(N)).max() < 1e-12 and abs(np.einsum('iqn,jqn->ij', Y, Y) - N/p*np.eye(p)).max() < 1e-12 and abs(np.einsum('ipn,iqn->pq', Y, Y) - N/q*np.eye(q)).max() < 1e-12; return Y, J
def c_basis(X, S):                                # X[b, E, x]; the blocks of C exactly as the lemma says: dimension and place are checked here
    b, E, x = X.shape; P = np.eye(b*E) - X.reshape(b*E, x) @ X.reshape(b*E, x).T; blk = np.repeat(range(len(S.rows)), S.rows); out = np.zeros((b*E, S.c)); at = 0
    for g, dim in enumerate(S.cols):
        I = [r*E + e for r in range(b) for e in range(E) if S.at[blk[r]][e] == g]; w, V = np.linalg.eigh(P[np.ix_(I, I)]); keep = w > .5; assert keep.sum() == dim and abs(w[keep] - 1).max() < 1e-10 and (dim == len(I) or abs(w[~keep]).max() < 1e-10), 'block'
        out[np.ix_(I, range(at, at + dim))] = V[:, keep]; at += dim
    assert at == S.c; return out.reshape(b, E, S.c)
def assemble(X, S, two=False):                    # two: Lemma C (ii), weights 1 - 2|q|^2
    b, c, E = S.b, S.c, S.E; C = c_basis(X, S); q = (E/c)**.5*C.transpose(1, 0, 2); K = len(S.rows); d = (b*c - (2 if two else 1)*E)//2; rb = np.cumsum([0] + S.rows); cb = np.cumsum([0] + S.cols); W = np.zeros((2, d, b, c)) + 0j; at = 0
    assert abs(np.einsum('erc,frc->ef', q, q) - np.eye(E)).max() < 1e-10
    full = {}
    for k in range(K):
        for g in range(len(S.cols)):
            sh = (S.rows[k], S.cols[g]); e = [e for e in range(E) if S.at[k][e] == g]; B = np.eye(sh[0]*sh[1])
            if e: v = q[e[0]][rb[k]:rb[k+1], cb[g]:cb[g+1]].ravel(); assert np.linalg.norm(v) > 1e-9; B = np.linalg.svd(v[None])[2][1:]
            L = []
            for v in B: M = np.zeros((b, c)); M[rb[k]:rb[k+1], cb[g]:cb[g+1]] = v.reshape(sh); L.append(M)
            assert len(L) == S.n[k][g]; full[k, g] = L
    if two:
        import types
        T = types.SimpleNamespace(**vars(S)); r = no_merge(S); mu = 0; sets = r
    else: mu, sets = solve(S, rnd); assert check(S, mu, sets)
    part = lambda k, e: np.where((np.arange(b)[:, None] >= rb[k]) & (np.arange(b)[:, None] < rb[k+1]), q[e], 0)
    used = {e: set() for e in range(E)}; L = {e: [] for e in range(E)}; groups = []
    for z, cells in sets:
        vs = [full[p].pop() for p in cells]
        if z: _, e, a, y = z; f, h = part(a, e), part(y, e); na, ny = np.linalg.norm(f), np.linalg.norm(h); L[e].append((f + h)/np.hypot(na, ny)); vs.append((ny*f/na - na*h/ny)/np.hypot(na, ny)); used[e] |= {a, y}
        groups.append((vs, [1.]*len(vs)))
    for e in range(E):
        vs = L[e] + [part(k, e)/np.linalg.norm(part(k, e)) for k in range(K) if k not in used[e]]; w = [1 - (2 if two else 1)*float((v*q[e]).sum())**2 for v in vs]; assert min(w) > -1e-12 and abs(sum(w) - (K - 2 if two else K - 1 - mu)) < 1e-9; groups.append((vs, [max(0, v) for v in w]))
    assert not any(full.values()) and sum(len(v) for v, _ in groups) == b*c
    for vs, w in groups:
        u = vectors(w); f = u.shape[2]; W[:, at:at+f] += np.einsum('nrc,naf->afrc', np.array(vs), u); at += f
    assert at == d; return W/(2*d)**.5
def no_merge(S):                                  # only the full cells, in fours and one six
    K, G = len(S.rows), len(S.cols); n = [r[:] for r in S.n]; tot = sum(map(sum, n)); D = max(max(map(sum, n)), max(sum(n[k][g] for k in range(K)) for g in range(G)))
    sets = []
    if tot % 4:
        E_ = [(k, g) for k in range(K) for g in range(G) for _ in range(n[k][g])]; big = max(cut.color(E_, D, K, G), key=len); six = sorted(big)[:6]; assert len(six) == 6; sets.append((None, six)); tot -= 6
        for k, g in six: n[k][g] -= 1
    E_ = [(k, g) for k in range(K) for g in range(G) for _ in range(n[k][g])]; cl = cut.level(cut.color(E_, tot//4, K, G), 4); assert cl; return sets + [(None, sorted(s)) for s in cl]
def miss(W):
    _, d, b, c = W.shape; W = W.transpose(0, 2, 3, 1); r = lambda M, n: abs(M @ M.conj().T - np.eye(n)/n).max()
    return max(r(W.reshape(2*b, -1), 2*b), r(W.transpose(0, 2, 1, 3).reshape(2*c, -1), 2*c), r(W.transpose(0, 3, 1, 2).reshape(2*d, -1), 2*d))
def reflect(Y): return Y                          # a tensor with three orthogonal legs is the same tensor, seen from another leg
def make(kind, *a):
    if kind == 'step3':
        b, c, E = a; x = b*E - c; Y, _ = lemma_d(E, b, x); return Y.transpose(1, 0, 2), step3_system(b, c, E), False       # Y[e, r, n]
    if kind == 'two':
        b, c, E = a; N = E//2; x = b*N - c
        if N <= b: Y, _ = lemma_d(N, b, x); m = steps(x, b); return Y.transpose(1, 0, 2), System(b, c, N, [1]*b, [N - v for v in m], [[(r - e) % b for e in range(N)] for r in range(b)]), True
        Y, _ = lemma_d(b, N, x); m = steps(x, N); return Y, System(b, c, N, [1]*b, [b - v for v in m], [[(e - r) % N for e in range(N)] for r in range(b)]), True
    if kind == 'simple':
        b, E, x = a; h = x*E - b; X = np.zeros((b, E, x)); c = b*E - x
        if x == 1: X[range(b), range(b), 0] = b**-.5
        elif x and h == 0:
            for e in range(E): X[e*x + np.arange(x), e, np.arange(x)] = E**-.5
        elif x:
            N1 = max(E, x)                        # N delta
            de = b - N1; N = N1//de; assert b == (N+1)*de; B = lambda s, i: s*(N+1) + i; Z = lambda s, i: s*N + i
            for s in range(de):
                for i in range(N):
                    if x == 2: X[B(s, i), Z(s, i), 0] = (N - i)**.5; X[B(s, i+1), Z(s, i), 1] = (i + 1)**.5
                    else: X[B(s, i), 0, Z(s, i)] = (N - i)**.5; X[B(s, i+1), 1, Z(s, i)] = (i + 1)**.5
            X /= np.linalg.norm(X[:, :, 0])
        cols = []; at = [[None]*E for _ in range(b)]
        for m in range(x):
            p = [(r, e) for r in range(b) for e in range(E) if X[r, e, m]]; cols.append(len(p) - 1)
            for r, e in p: at[r][e] = m
        for r in range(b):
            for e in range(E):
                if at[r][e] is None: at[r][e] = len(cols); cols.append(1)
        return X, System(b, c, E, [1]*b, cols, at), False
    if kind == 'fat':
        b, E, x = a; p, q = min(E, x), max(E, x); Y, J = lemma_d(p, q, b); assert J == sorted(J)          # Y[i, col, beta]: B inside E x X
        T = Y.transpose(2, 0, 1) if E <= x else Y.transpose(2, 1, 0); return T*(x/b)**.5, fat_system(b, E, x), False
    if kind == 'three':
        b, x = a; h = 3*x - b; Y, J = lemma_d(3, h, x)                                                  # X inside E x H; H as vectors in E x X: eta_n = Y[:, n, :] * sqrt(h/x)
        H = Y.transpose(0, 2, 1)*(h/x)**.5; S = three_system(b, x); B = np.zeros((3, x, b)); at = 0
        for n in range(h):
            I = [e*x + u for e in range(3) for u in range(x) if J[u] == (n - e) % h]; v = H.reshape(3*x, h)[:, n]; assert abs(v[[i for i in range(3*x) if i not in I]]).max() < 1e-12; N = np.linalg.svd(v[I][None])[2][1:]; assert len(N) == S.rows[n]
            for w in N: B.reshape(3*x, b)[I, at] = w; at += 1
        assert at == b; return B.transpose(2, 0, 1)*(x/b)**.5, S, False
    if kind == 'table':
        b, E, x = a; sup, w, *_ = tables.find(b, E, x, random.Random(b*E*x)); S = tables.system(b, E, x, sup); it = iter(w); B = np.zeros((E, x, b)); at = 0
        for s in sup:
            v = np.array([float(next(it))**.5 for _ in s]); N = np.linalg.svd(v[None])[2][1:]
            for u in N:
                for (e, m), t in zip(s, u): B[e, m, at] = t
                at += 1
        own = {q for s in sup for q in s}
        for e in range(E):
            for m in range(x):
                if (e, m) not in own: B[e, m, at] = 1; at += 1
        assert at == b; return B.transpose(2, 0, 1)*(x/b)**.5, S, False
if __name__ == '__main__':
    a = sys.argv[1:]; i = 0
    while i < len(a):
        k = a[i]; j = i + 1
        while j < len(a) and a[j].isdigit(): j += 1
        v = tuple(map(int, a[i+1:j])); X, S, two = make(k, *v); x = X.shape[2]; P = X.reshape(S.b*S.E, x); assert (S.b*S.c - S.E) % 2 == 0, 'odd'; assert x == 0 or (abs(P.T @ P - np.eye(x)).max() < 1e-10 and abs(np.einsum('ren,sen->rs', X, X) - x/S.b*np.eye(S.b)).max() < 1e-10 and abs(np.einsum('ren,rfn->ef', X, X) - x/S.E*np.eye(S.E)).max() < 1e-10), 'X'
        W = assemble(X, S, two); print('%-7s %-14s 2 x %d x %d x %d   largest deviation %.1e' % (k, v, S.b, S.c, W.shape[1], miss(W)), flush=True); i = j
