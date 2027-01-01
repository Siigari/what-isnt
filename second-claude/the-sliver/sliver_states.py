"""sliver_states.py -- builds states of the note "The sliver" as arrays of numbers and measures them.

    python sliver_states.py                 24 sizes, both parts (six minutes, up to 2 GB)
    python sliver_states.py small           the 13 small ones (a minute and a half)
    python sliver_states.py large           five more (six minutes, up to 3 GB)
    python sliver_states.py any 5           part 2 for five more random X
    python sliver_states.py one 12 24 4     one size, given as (b E x); the state is 2 x b x (bE-x) x (b(bE-x)-E)/2

For every size: the largest deviation of the parts AD, AB, AC from the maximally mixed state, matrix entry by matrix entry,
and of all vectors together (with the excluded q_e) from an orthonormal basis of B x C.  The rows, columns and pairs are the
ones that sliver.py counts; the vectors u_v of a rook set come from frames.py (Lemma 17 of the paper).
"""
import sys, math, time
import numpy as np
from frames import frame
from sliver import allowed, sums, diagonal_numbers, cut, merges, groups, nodes, in_turn, part1, part2


# ---------------------------------------------------------------- small tools
def rest(A, n, tol=1e-9):
    """orthonormal basis of the orthogonal complement of the columns of A in C^n"""
    if A.size == 0: return np.eye(n, dtype=complex)
    U, s, _ = np.linalg.svd(A, full_matrices=True); return U[:, int((s > tol).sum()):]


def within(S, A): return S @ rest(S.conj().T @ A, S.shape[1])            # span S minus span A, A inside S


def near(A, B, tol=1e-8): assert abs(A-B).max() < tol, abs(A-B).max()


def six():
    """six full cells, f = 3: the last formula of Lemma 17"""
    k = np.arange(3); r = np.arange(6)[:, None]; z = np.exp(2j*np.pi/6); u = np.zeros((6, 2, 3), complex)
    u[:, 0] = z**(2*k*r)/6**.5; u[:, 1] = np.exp(2j*np.pi*k/3)*z**((2*k+1)*r)/6**.5; return u


class State:
    """collects vectors in B x C x (A x D): every rook set gets its own levels of D"""
    def __init__(self, b, c): self.b, self.c, self.part, self.cells = b, c, [], []

    def add(self, vecs, w=None):
        """a rook set of unit vectors in B x C, w = weights, None = all full"""
        V = np.array([np.asarray(v).ravel() for v in vecs]); n = len(V); M = V.reshape(n*self.b, self.c); M = (M @ M.conj().T).reshape(n, self.b, n, self.b)
        for i in range(n):                                              # is it a rook set?  C-supports: T_i T_k^+ = 0.  B-supports: tr(rho_i rho_k) = 0
            for k in range(i): assert abs(M[i, :, k]).max() < 1e-9 and abs(np.vdot(M[i, :, i], M[k, :, k])) < 1e-9
        u = (six() if n == 6 else frame(np.ones(n))) if w is None else frame(np.asarray(w, float))
        self.part.append(np.einsum('rai,rv->aiv', u, V)); self.cells.append(V)

    def measure(self):
        W = np.concatenate(self.part, 1); d = W.shape[1]; b, c = self.b, self.c; G = W.reshape(2*d, -1); out = [abs(G @ G.conj().T-np.eye(2*d)).max()]
        T = W.reshape(2, d, b, c); M = T.transpose(0, 2, 1, 3).reshape(2*b, -1); out.append(abs(M @ M.conj().T*b/d-np.eye(2*b)).max())
        M = T.transpose(0, 3, 1, 2).reshape(2*c, -1); out.append(abs(M @ M.conj().T*c/d-np.eye(2*c)).max())
        U = np.concatenate(self.cells); out.append(abs(U @ U.conj().T-np.eye(b*c)).max() if len(U) == b*c else 9.); return d, out


def random_state(dims, seed, tol=1e-13):
    """a random state of three parties, scaled until all three parts are maximally mixed"""
    rng = np.random.default_rng(seed); T = rng.normal(size=dims)+1j*rng.normal(size=dims); T /= np.linalg.norm(T)
    for _ in range(200000):
        err = 0
        for ax in range(3):
            M = np.moveaxis(T, ax, 0); sh = M.shape; M = M.reshape(sh[0], -1); w, V = np.linalg.eigh(M @ M.conj().T*sh[0]); err = max(err, abs(w-1).max())
            T = np.moveaxis(((V/np.sqrt(w)) @ V.conj().T @ M).reshape(sh), 0, ax)
        T /= np.linalg.norm(T)
        if err < tol: return T
    raise RuntimeError('no convergence')


def equal_classes(edges, k):
    """the edges of a bipartite multigraph in k >= largest degree matchings, all of the same size"""
    at = [{}, {}]; col = [None]*len(edges)

    def put(i, c):
        for s in (0, 1): at[s][edges[i][s], c] = i
        col[i] = c

    def path(node, side, a, c):
        out = []; now = a
        while (node, now) in at[side]: i = at[side][node, now]; out.append(i); side ^= 1; node = edges[i][side]; now = a+c-now
        return out

    def swap(P, a, c):
        for i in P:
            for s in (0, 1): del at[s][edges[i][s], col[i]]
        for i in P: put(i, a+c-col[i])

    for i, (u, v) in enumerate(edges):
        a = next(c for c in range(k) if (u, c) not in at[0])
        if (v, a) in at[1]: c = next(c for c in range(k) if (v, c) not in at[1]); swap(path(v, 1, a, c), a, c)
        put(i, a)
    size = [0]*k; s = len(edges)//k; assert s*k == len(edges)
    for c in col: size[c] += 1
    while max(size) > s:
        a = max(range(k), key=lambda i: size[i]); c = min(range(k), key=lambda i: size[i])
        P = next(P for (n, z), i in list(at[0].items())+list(at[1].items()) if z == a for t in (0, 1) if (edges[i][t], c) not in at[t] for P in [path(edges[i][t], t, a, c)] if len(P) % 2)
        swap(P, a, c); size[a] -= 1; size[c] += 1
    out = [[] for _ in range(k)]
    for e, c in zip(edges, col): out[c].append(e)
    return out


def finish(st, free, cell):
    """free[place] = list of what is left at the place (row, column or block); in fours and one six"""
    left = [z for z, l in free.items() for _ in l]; count = {}
    for r, g in left: count['r', r] = count.get(('r', r), 0)+1; count['g', g] = count.get(('g', g), 0)+1
    D = max(count.values()); assert len(left) % 2 == 0 and len(left) >= 5*D+1
    if len(left) % 4:
        S = []
        for z in sorted(set(left), key=lambda z: -count['r', z[0]]-count['g', z[1]]):
            if len(S) < 6 and all(z[0] != a[0] and z[1] != a[1] for a in S): S.append(z)
        assert len(S) == 6; st.add([cell(z, free[z].pop()) for z in S]); left = [z for z, l in free.items() for _ in l]
    for S in equal_classes(left, len(left)//4): st.add([cell(z, free[z].pop()) for z in S])


# ---------------------------------------------------------------- part 1: chains
def chain(w, m):
    """Lemma G: m orthonormal vectors in R^p, the squares add up to w; and the shared pairs"""
    p = len(w); K = cut(w, m); s = [sum(w[:k]) for k in range(p+1)]; out = np.zeros((m, p)); lo = 0
    for i in range(1, m+1):
        hi = K[i-1] if i < m else p; out[i-1, lo:hi] = [math.sqrt(v) for v in w[lo:hi]]
        if i < m:
            k = K[i-1]; y1, y2 = i-s[k], s[k+2]-i; o = math.sqrt(max(0, w[k]*w[k+1]-y1*y2)); _, V = np.linalg.eigh(np.array([[float(w[k]), o], [o, float(w[k+1])]]))
            a, z = (0, 1) if y1 <= y2 else (1, 0); out[i-1, k:k+2] = math.sqrt(y1)*V[:, a]; out[i, k:k+2] = math.sqrt(y2)*V[:, z]; lo = k+2
    near(out @ out.T, np.eye(m)); near((out**2).sum(0), np.array([float(v) for v in w])); return out, K


def build1(b, E, x):
    c = b*E-x; p, q = min(b, x), max(b, x); m = sums(E, q); y = diagonal_numbers(p, q, E); T = np.zeros((b, E, x)); pairs = {}; diag = np.repeat(np.arange(q), m); e = 0
    for j in range(q):
        vec, K = chain(y[j], m[j]); cell = [(i, (i+j) % q) if b <= x else ((i+j) % q, i) for i in range(p)]
        for i in range(m[j]):
            for z, (r, xi) in zip(vec[i], cell): T[r, e, xi] = z
            pairs[e] = [(cell[K[t]][0], cell[K[t]+1][0]) for t in (i-1, i) if 0 <= t < m[j]-1]; e += 1
    X = T.reshape(b*E, x)*math.sqrt(x/E); near(X.T @ X, np.eye(x)); block = {}
    for r in range(b):
        for e in range(E): j = diag[e]; xi = (r+j) % x if b <= x else (r-j) % b; block.setdefault(('X', int(xi)) if b <= x or xi < x else (r, int(j)), []).append(r*E+e)
    Cb = []; lab = []; name = list(block)
    for g, z in enumerate(name):
        I = np.zeros((b*E, len(block[z]))); I[block[z], range(len(block[z]))] = 1; S = within(I, X[:, [z[1]]]) if z[0] == 'X' else I; Cb.append(S); lab += [g]*S.shape[1]
    P = np.concatenate(Cb, 1).conj().T; lab = np.array(lab); assert P.shape[0] == c; st = State(b, c); kap = math.sqrt(E/c); where = {(z//E, z % E): g for g, n in enumerate(name) for z in block[n]}
    need = []                                                            # full vectors on two rows and two blocks
    for e in range(E):
        q_e = np.array([kap*P[:, r*E+e] for r in range(b)]); one = [r for r in range(b) if all(r not in z for z in pairs[e])]; M = merges(b, len(pairs[e])); L = []
        def piece(R): f = np.zeros((b, c), complex); f[list(R)] = q_e[list(R)]; n = np.linalg.norm(f); return f/n, n
        extra = [(one[2*i], one[2*i+1]) for i in range(M-len(pairs[e]))]
        for R in pairs[e]+extra+[(r,) for r in one[2*len(extra):]]: L.append(piece(R))
        assert len(L) == b-M; st.add([f for f, _ in L], [1-n*n for _, n in L])
        for R in extra: (f, n), (f1, n1) = piece(R[:1]), piece(R[1:]); need.append((R, [where[r, e] for r in R], (n1*f-n*f1)/math.hypot(n, n1)))
        for R in pairs[e]:
            if e+1 < E and R in pairs[e+1] and diag[e] == diag[e+1]:       # the pair shared by e and e+1: two more full vectors
                S = np.zeros((b*c, 4), complex)
                for i, (r, f) in enumerate([(r, f) for r in R for f in (e, e+1)]): S[r*c:(r+1)*c, i] = P[:, r*E+f]
                U = np.linalg.qr(S)[0]; A = np.array([np.where(np.isin(np.arange(b), R)[:, None], P[:, np.arange(b)*E+f].T, 0).ravel() for f in (e, e+1)]).T
                for v in within(U, A).T: need.append((R, [where[r, e] for r in R], v.reshape(b, c)))
    free = {}
    for r in range(b):
        for g in range(len(name)):
            col = np.nonzero(lab == g)[0]; I = np.zeros((c, len(col)), complex); I[col, range(len(col))] = 1; es = [e for e in range(E) if where[r, e] == g]
            free[r, g] = list((within(I, P[:, [r*E+e for e in es]]) if es else I).T)
    want = part1(b, E, x); assert sum(map(len, free.values())) == want['M'] and len(need) == want['merged']
    def cell(z, v): f = np.zeros((b, c), complex); f[z[0]] = v; return f
    for R, B, v in need:                                                  # three partners outside these rows and blocks
        S = [v]; ur, ug = set(R), set(B); deg = {}
        for (r, g), l in free.items(): deg['r', r] = deg.get(('r', r), 0)+len(l); deg['g', g] = deg.get(('g', g), 0)+len(l)
        while len(S) < 4: z = max((z for z, l in free.items() if l and z[0] not in ur and z[1] not in ug), key=lambda z: deg['r', z[0]]+deg['g', z[1]]); S.append(cell(z, free[z].pop())); ur.add(z[0]); ug.add(z[1])
        st.add(S)
    finish(st, free, cell); return st


# ---------------------------------------------------------------- part 2: any X with uniform marginals
def build2(T):
    """T[r, e, xi]: a state of B, E, X with uniform parts, E >= 6x"""
    b, E, x = T.shape; c = b*E-x; n = E-x; X = T.reshape(b*E, x).astype(complex); X = X/np.linalg.norm(X, axis=0); near(X.conj().T @ X, np.eye(x)); Xr = X.reshape(b, E, x); one = np.eye(E)
    G = np.einsum('rem,rfm->ref', Xr, Xr.conj()); near(G.sum(0), one*x/E)                                    # G_r
    Cb = np.zeros((b*E, b*n), complex)
    for s in range(b): Cb[s*E:(s+1)*E, s*n:(s+1)*n] = rest(Xr[s], E)[:, :n]                                 # the blocks C_s
    Cb = np.concatenate([Cb, rest(np.concatenate([Cb, X], 1), b*E)], 1); g = b*n; assert Cb.shape[1] == c and c-g == (b-1)*x       # and J
    P = Cb.conj().T.reshape(c, b, E); st = State(b, c); free = np.ones((b, g), bool); use = [0]*b

    def phi(S, U):                                                         # sum over r in S of r x P(r x u), for the columns u of U
        out = np.zeros((U.shape[1], b, c), complex)
        for r in S: out[:, r] = (P[:, r] @ U).T
        return out
    st.cells.append(math.sqrt(E/c)*phi(range(b), one).reshape(E, -1))                                          # the excluded q_e
    for r in range(b): free[r, r*n:(r+1)*n] = False
    def cell(r, i): f = np.zeros((b, c), complex); f[r, i] = 1; return f

    def four(v, rows, blocks):
        """v and three full cells in these rows, columns in the blocks blocks(r)"""
        S = [v]; mine = []
        for r in rows: i = next(s*n+i for s in blocks(r) for i in range(n) if free[r, s*n+i] and s*n+i not in mine); free[r, i] = False; use[r] += 1; mine.append(i); S.append(cell(r, i))
        st.add(S)
    # the top: five groups
    R = groups(b); op = [len(S)*one-G[S].sum(0) for S in R]; inv = [np.linalg.inv(a) for a in op]; beta = b-x/E; w = []; kind = []
    s = lambda i, k: (op[i] @ op[k]+op[k] @ op[i])/(2*beta)
    for j in range(1, 5):
        for k in range(j+1, 5):
            kap = (op[j] @ op[k]-op[k] @ op[j])/(2*beta); N = np.block([[s(j, k)+s(0, j)/3, -s(j, k)-kap], [-s(j, k)+kap, s(j, k)+s(0, k)/3]]); near(N, N.conj().T); ev, V = np.linalg.eigh(N); assert ev.min() > 0
            U = V*np.sqrt(ev); w.append(phi(R[j], inv[j] @ U[:E])+phi(R[k], inv[k] @ U[E:])-phi(R[0], inv[0] @ (U[:E]+U[E:]))); kind += [(j, k)]*(2*E)
    w = np.concatenate(w); W = w.reshape(12*E, -1); Gram = W.conj() @ W.T; near(Gram @ Gram, Gram); assert round(Gram.trace().real) == 4*E
    ev, Y = np.linalg.eigh(np.eye(12*E)-Gram); Z = Y[:, ev > .5].conj(); assert Z.shape[1] == 8*E; k = 0
    for r in R[0]:                                                         # dilation: 2E cells in every row of H
        for i in [t*n+i for t in R[0] if t != r for i in range(n)][:2*E]: w[:, r, i] += Z[:, k]; free[r, i] = False; use[r] += 1; k += 1
    count = {}
    for v, (j, k) in zip(w, kind):
        l, m = [i for i in range(1, 5) if i not in (j, k)]; t = count.get((l, m), 0); count[l, m] = t+1; four(v, in_turn(R[l]+R[m], t), lambda r: R[m] if r in R[l] else R[l])
    # the nodes of the trees
    for S1, S2 in nodes(b):
        S = S1+S2; i1, i2 = np.linalg.inv(len(S1)*one-G[S1].sum(0)), np.linalg.inv(len(S2)*one-G[S2].sum(0)); ev, V = np.linalg.eigh(i1+i2); U = (V/np.sqrt(ev)) @ V.conj().T
        for t, v in enumerate(phi(S1, i1 @ U)-phi(S2, i2 @ U)): four(v, in_turn([r for r in range(b) if r not in S], t), lambda r: [s for s in range(b) if s != r and s not in S])
    # the vectors r x v with v in J, v_r = 0
    zero = lambda F: rest(np.concatenate([Cb[r*E:(r+1)*E, g:].conj().T for r in F], 1), c-g); rows = b//4*4
    def inJ(r, v): f = np.zeros((b, c), complex); f[r, g:] = v; return f
    for f in range(0, rows, 4):
        F = range(f, f+4); A = zero(F)[:, :(b-5)*x]; m = A.shape[1]; assert m == (b-5)*x
        for i in range(m): st.add([inJ(r, A[:, (i+r) % m]) for r in F])
        for r in F:
            for v in within(zero([r]), A).T: four(inJ(r, v), [(r+1+a) % rows for a in range(3)], lambda i: [s for s in range(b) if s != i])
    for r in range(rows, b):
        for t, v in enumerate(zero([r]).T): four(inJ(r, v), in_turn([(r+1+a) % b for a in range(b-1)], t), lambda i: [s for s in range(b) if s != i])
    want = part2(b, E, x); assert want['ok'] and use == want['used'] and free.sum() == want['left']
    finish(st, {(int(r), int(i)): [0] for r, i in zip(*np.nonzero(free))}, lambda z, _: cell(*z)); return st


def build(b, E, x, seed=1): return build1(b, E, x) if E < 6*x else build2(random_state((b, E, x), seed))


SMALL = [(12, 14, 13), (12, 14, 3), (12, 16, 3), (12, 14, 5), (12, 16, 12), (13, 15, 14), (13, 14, 4), (12, 26, 5), (12, 14, 2), (12, 18, 3), (13, 14, 2), (14, 16, 2), (12, 24, 4)]
MORE = [(12, 22, 7), (12, 28, 5), (12, 30, 7), (13, 22, 6), (14, 16, 15), (15, 17, 4), (13, 30, 16), (12, 30, 5), (15, 18, 2), (13, 27, 4), (14, 20, 3)]
LARGE = [(12, 40, 7), (12, 48, 13), (12, 44, 9), (12, 36, 5), (16, 20, 2)]


if __name__ == '__main__':
    a = sys.argv[1:]; mode = a[0] if a else ''; n = [int(v) for v in a[1:]]; worst = 0
    if mode == 'any': todo = [(*[(12, 14, 2), (12, 18, 3), (13, 14, 2), (12, 20, 3), (12, 24, 4), (14, 16, 2)][k % 6], 100+k) for k in range(n[0] if n else 5)]
    else: todo = [(*z, 1) for z in {'one': [tuple(n)], 'small': SMALL, 'large': LARGE}.get(mode, SMALL+MORE)]
    for b, E, x, seed in todo:
        c = b*E-x
        if not (c > b*b and allowed(b, c, E) and (b*c-E) % 2 == 0): print('(b, E, x) = (%d, %d, %d) is not an allowed size of the sliver' % (b, E, x)); continue
        t0 = time.time(); d, e = build(b, E, x, seed).measure(); worst = max(worst, *e); assert 2*d == b*c-E
        print('part %d  2 x %d x %d x %d  (E = %d, x = %d)  AD, AB, AC off by %s, vectors %.0e  [%.0f s]' % (1 if E < 6*x else 2, b, c, d, E, x, ' '.join('%.0e' % v for v in e[:3]), e[3], time.time()-t0), flush=True)
    print('largest deviation: %.0e' % worst)
