"""states.py -- builds the states of the note as arrays of numbers and measures them.

    python states.py            two dozen sizes, every construction at least once (some minutes, up to 1 GB)
    python states.py small      only the small ones (seconds)
    python states.py any 4      aligned rows for 4 random Q: there Q may be any projector with uniform marginals
    python states.py one 17 43 3   one size (b c E)

For every size: the largest deviation of the parts AB, AC, AD from the maximally mixed state, matrix entry by matrix entry.
The rook sets come from edge.py (whole numbers), the vectors of a rook set from frames.py (Lemma 17 of the paper).
"""
import sys, math, time
import numpy as np
import edge
from edge import sums, diagonal_numbers, merged_pairs
from frames import frame, schur_horn


# ---------------------------------------------------------------- small tools
def rest(A, n, tol=1e-9):
    """orthonormal basis of the orthogonal complement of the columns of A in C^n"""
    if A.size == 0: return np.eye(n, dtype=complex)
    U, s, _ = np.linalg.svd(A, full_matrices=True); return U[:, int((s > tol).sum()):]


def span(A, tol=1e-9): U, s, _ = np.linalg.svd(A, full_matrices=False); return U[:, s > tol]


def within(S, A): return S @ rest(S.conj().T @ A, S.shape[1])            # span S minus span A, A inside S


def six():
    """six cells, f = 3, equal weights: the last formula of Lemma 17"""
    k = np.arange(3); r = np.arange(6)[:, None]; z = np.exp(2j*np.pi/6); u = np.zeros((6, 2, 3), complex)
    u[:, 0] = z**(2*k*r)/6**.5; u[:, 1] = np.exp(2j*np.pi*k/3)*z**((2*k+1)*r)/6**.5; return u


class State:
    """collects vectors in B x C x (A x D): every rook set gets its own levels of D"""
    def __init__(self, b, c): self.b, self.c, self.part, self.cells = b, c, [], []

    def add(self, vecs, w=None):
        """a rook set of unit vectors in B x C (rows of vecs), w = weights, None = all full"""
        V = np.array([np.asarray(v).ravel() for v in vecs]); n = len(V)
        u = (six() if n == 6 else frame(np.ones(n))) if w is None else frame(np.asarray(w, float))
        self.part.append(np.einsum('rai,rv->aiv', u, V)); self.cells.append(V)

    def rectangle(self, R, J):
        """two rows (columns of R) times m >= 4 columns (columns of J): the state 2 x 2 x m x m of Section 4 of the paper"""
        m = J.shape[1]; assert R.shape[1] == 2 and m >= 4; w = np.exp(2j*np.pi/m); Z = np.diag(w**np.arange(m)); P = np.roll(np.eye(m), 1, 0)
        out = np.zeros((2, m, self.b*self.c), complex)
        for k, (g, h, s) in enumerate(((0, 1, 1), (2, 3, -1))):
            for a, z in ((0, g), (1, h)):
                col = J @ np.linalg.matrix_power(Z, z)*(s if a == 0 else 1); out[a] += np.einsum('r,cd->drc', R[:, k], col).reshape(m, -1)
        out /= np.linalg.norm(out, axis=2)[:, :, None]; self.part.append(out)
        self.cells.append(np.einsum('rk,cj->kjrc', R, J).reshape(2*m, -1))

    def measure(self):
        """d, the deviations of AD, AB, AC, and how well all cells together form an orthonormal basis of B x C"""
        W = np.concatenate(self.part, 1); d = W.shape[1]; b, c = self.b, self.c; G = W.reshape(2*d, -1); out = [abs(G @ G.conj().T-np.eye(2*d)).max()]
        T = W.reshape(2, d, b, c); M = T.transpose(0, 2, 1, 3).reshape(2*b, -1); out.append(abs(M @ M.conj().T*b/d-np.eye(2*b)).max())
        M = T.transpose(0, 3, 1, 2).reshape(2*c, -1); out.append(abs(M @ M.conj().T*c/d-np.eye(2*c)).max())
        U = np.concatenate(self.cells); out.append(abs(U @ U.conj().T-np.eye(b*c)).max() if len(U) == b*c else 9.); return d, out


# ---------------------------------------------------------------- the state on B x E x X, as an array T[r, e, m]; lab[r] = block of the row r
def on_diagonals(p, q, N):
    """A[i, s, n]: basis of a projector of rank N on C^p x C^q with uniform marginals; label[n] = its diagonal"""
    y = diagonal_numbers(p, q, N); out = []; lab = []
    for j, m in enumerate(sums(N, q)):
        H = schur_horn(np.ones(m), np.array([float(v) for v in y[j]]))
        for n in range(m):
            A = np.zeros((p, q)); A[np.arange(p), (np.arange(p)+j) % q] = H[:, n]; out.append(A); lab.append(j)
    return np.moveaxis(np.array(out), 0, 2), lab


def tensor(name, b, E, x):
    if name == 'S': return (on_diagonals(b, E, x)[0] if b <= E else np.swapaxes(on_diagonals(E, b, x)[0], 0, 1)), list(range(b))
    if name == 'F':
        A, lab = on_diagonals(min(E, x), max(E, x), b); A = A if E <= x else np.swapaxes(A, 0, 1); return np.moveaxis(A, 2, 0), lab
    rows = []; lab = []

    def minus(cells, eta, block):
        """the vectors of span(cells) orthogonal to eta become levels of B"""
        for w in rest(np.array(eta)[:, None].astype(complex).conj(), len(cells)).T:
            M = np.zeros((E, x), complex)
            for z, v in zip(cells, w): M[z] = v
            rows.append(M); lab.append(block)
    if name == 'T':
        h = 3*x-b; A, xl = on_diagonals(3, h, x)
        for n in range(h):
            U = [(e, m) for e in range(3) for m in range(x) if xl[m] == (n-e) % h]; minus(U, [A[e, n, m] for e, m in U], n)
    if name == 'table':
        T, h = edge.table_cells(E, x, *edge.TABLES[E, x, E*x-b]); k = 0
        for z in sorted({v[0] for v in T.values()}):
            U = [u for u in sorted(T) if T[u][0] == z]
            if len(U) > 1: minus(U, [math.sqrt(T[u][1]) for u in U], k); k += 1
        for e in range(E):
            for m in range(x):
                if (e, m) not in T: M = np.zeros((E, x)); M[e, m] = 1; rows.append(M); lab.append(k); k += 1
    if rows: return np.array(rows), lab
    T = np.zeros((b, E, x)); h = E*x-b                                    # all levels simple
    if x == 1: T[range(b), range(b), 0] = 1
    elif h == 0:
        for e in range(E):
            for m in range(x): T[e*x+m, e, m] = 1
    elif x:
        n = x if E == 2 else E; dl = b-n; N = n//dl
        for s in range(dl):
            for i in range(N):
                r, k = i+(N+1)*s, i+N*s; u, v = ((k, 0), (k, 1)) if x == 2 else ((0, k), (1, k)); T[(r, *u)] = math.sqrt(N-i); T[(r+1, *v)] = math.sqrt(i+1)
    return T, list(range(b))


# ---------------------------------------------------------------- Lemmas B and C: from T to the state
def fill(T, lab, data, double=False):
    bb, cc, gam = data; b, E, x = T.shape; c = b*E-x; kappa = E/c; K = len(bb); lab = np.array(lab); assert [int((lab == k).sum()) for k in range(K)] == list(bb)
    X = T.reshape(b*E, x).astype(complex); X = X/np.linalg.norm(X, axis=0) if x else X
    assert x == 0 or abs(X.conj().T @ X-np.eye(x)).max() < 1e-9; home = {}
    for m in range(x):                                                    # every level of X lives in one block of C
        g = {gam[lab[z//E]][z % E] for z in np.nonzero(abs(X[:, m]) > 1e-10)[0]}; assert len(g) == 1; home.setdefault(g.pop(), []).append(m)
    Cb = []; Cl = []
    for g in range(len(cc)):
        idx = [r*E+e for r in range(b) for e in range(E) if gam[lab[r]][e] == g]; I = np.zeros((b*E, len(idx)), complex); I[idx, range(len(idx))] = 1
        S = within(I, X[:, home[g]]) if g in home else I; assert S.shape[1] == cc[g]; Cb.append(S); Cl += [g]*cc[g]
    P = np.concatenate(Cb, 1).conj().T; Cl = np.array(Cl); assert P.shape[0] == c; st = State(b, c); part = {}; wt = {}
    for e in range(E):
        for k in range(K):
            M = np.zeros((b, c), complex)
            for r in np.nonzero(lab == k)[0]: M[r] = math.sqrt(kappa)*P[:, r*E+e]
            n = np.linalg.norm(M); assert n > 1e-9; part[k, e] = M/n; wt[k, e] = n*n*(2 if double else 1)
        assert abs(sum(wt[k, e] for k in range(K))-(2 if double else 1)) < 1e-9
    full = {}
    for k in range(K):
        for g in range(len(cc)):
            rr, zz = np.nonzero(lab == k)[0], np.nonzero(Cl == g)[0]; S = np.zeros((b*c, len(rr)*len(zz)), complex); S[[r*c+z for r in rr for z in zz], range(S.shape[1])] = 1
            es = [e for e in range(E) if gam[k][e] == g]; assert len(es) <= 1
            full[k, g] = list((within(S, part[k, es[0]].ravel()[:, None]) if es else S).T)
    found = edge.rook_sets(b, c, E, data, mu=0 if double else None); assert found; pairs, six_, fours = found; cells = {(k, e): (part[k, e], 1-wt[k, e]) for k in range(K) for e in range(E)}
    for e, (k1, k2), S in pairs:
        (f1, w1), (f2, w2) = cells.pop((k1, e)), cells.pop((k2, e)); a1, a2 = math.sqrt(1-w1), math.sqrt(1-w2); s = math.hypot(a1, a2)
        cells[k1, e] = ((a1*f1+a2*f2)/s, w1+w2-1); st.add([(a2*f1-a1*f2)/s]+[full[z].pop() for z in S])
    for e in range(E): L = [v for (k, f), v in cells.items() if f == e]; st.add([v for v, _ in L], [w for _, w in L])
    for S in fours+([six_] if six_ else []): st.add([full[z].pop() for z in S])
    assert not any(full.values()); return st


# ---------------------------------------------------------------- Lemma F: aligned rows, for any T with uniform parts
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


def aligned(T, Es, nu):
    """T[r, e, m] any state with uniform parts, b = E x - h; the levels e in parts of sizes Es, nu[j] rows clean for all parts but the j-th"""
    b, E, x = T.shape; c = b*E-x; kappa = E/c; h = x*E-b; m = len(Es); lev = np.repeat(np.arange(m), Es); U = []
    for j in range(m):
        N = rest(T[:, lev != j, :].reshape(b, -1), b); assert N.shape[1] >= x*Es[j]-h; U.append(N[:, :nu[j]])
    N = np.concatenate(U, 1); assert abs(N.conj().T @ N-np.eye(N.shape[1])).max() < 1e-9                  # they are orthogonal by themselves
    V = np.concatenate([N, rest(N, b)], 1); T = np.einsum('sr,sem->rem', V.conj(), T); where = np.concatenate([np.repeat(np.arange(m), nu), np.full(b-sum(nu), m)])
    X = T.reshape(b*E, x); X = X/np.linalg.norm(X, axis=0); hon = [(r, e) for e in range(E) for r in range(b) if where[r] < m and where[r] != lev[e]]; g = len(hon)
    I = np.zeros((b*E, g), complex); I[[r*E+e for r, e in hon], range(g)] = 1; P3 = rest(np.concatenate([X, I], 1), b*E).conj().T; c3 = len(P3); assert g+c3 == c
    st = State(b, c); col = {z: i for i, z in enumerate(hon)}; wide = lambda M: np.concatenate([np.zeros((b, g), complex), M], 1)

    def cell(r, i): M = np.zeros((b, c), complex); M[r, i] = 1; return M
    Phi = np.zeros((E, b, c3), complex)
    for e in range(E):
        for r in range(b):
            if (r, e) not in col: Phi[e, r] = math.sqrt(kappa)*P3[:, r*E+e]
        n2 = np.linalg.norm(Phi[e])**2; H = [(r, col[r, e]) for r in range(b) if (r, e) in col]
        st.add([cell(r, i) for r, i in H]+[wide(Phi[e])/math.sqrt(n2)], [1-kappa]*len(H)+[1-n2])
    groups = []
    for j in range(m+1):
        R = list(np.nonzero(where == j)[0])
        while R: n = 3 if len(R) == 3 else 2; assert len(R) >= 2; groups.append((R[:n], j)); R = R[n:]
    want = []; tops = {j: [] for j in range(m+1)}                          # (rows, vectors): needs 4 - len(vectors) honest partners in other rows
    unit = lambda r: np.eye(b)[:, [r]]
    for R, j in groups:
        es = np.arange(E) if j == m else np.nonzero(lev == j)[0]; VI = span(np.array([Phi[e, r] for e in es for r in R]).T); left = c3-VI.shape[1]
        keep = left//3*3 if len(R) == 3 and left >= 12 else left if len(R) == 2 and left >= 4 else 0       # columns for the rectangles
        if keep < left: VI = np.concatenate([VI, rest(VI, c3)[:, :left-keep]], 1)
        J = rest(VI, c3); vi = VI.shape[1]; J = np.concatenate([np.zeros((g, keep)), J]) if keep else None; two = lambda a, z: np.eye(b)[:, [a, z]]
        if keep and len(R) == 2: st.rectangle(two(*R), J)
        if keep and len(R) == 3:                                            # three rows: three rectangles 2 x t and t rook sets of three cells
            t = keep//3; J = [J[:, i*t:(i+1)*t] for i in range(3)]
            for i in range(3): st.rectangle(two(R[i-1], R[i-2]), J[i])
            want += [(set(R), [np.outer(unit(R[i]), J[i][:, k]) for i in range(3)]) for k in range(t)]
        S = np.zeros((b*c3, len(R)*vi), complex); part = np.zeros((b*c3, len(es)), complex)
        for i, r in enumerate(R): S[r*c3:(r+1)*c3, i*vi:(i+1)*vi] = VI; part[r*c3:(r+1)*c3] = Phi[es, r].T
        want += [(set(R), [wide(v.reshape(b, c3))]) for v in within(S, part).T]; tops[j].append(span(part))
    R0 = set(np.nonzero(where == m)[0]); on0 = np.isin(np.arange(b), list(R0))[:, None]
    if R0: want += [(R0, [wide(v.reshape(b, c3))]) for v in within(np.concatenate(tops[m], 1), (Phi*on0).reshape(E, -1).T).T]
    for l in range(m):
        es = np.nonzero(lev == l)[0]; A = tops[l]+([span((Phi[es]*on0).reshape(len(es), -1).T)] if R0 else [])
        want += [(set(np.nonzero(where == l)[0]) | R0, [wide(v.reshape(b, c3))]) for v in within(np.concatenate(A, 1), Phi[es].reshape(len(es), -1).T).T]
    free = np.ones((b, g), bool); free[[r for r, _ in hon], range(g)] = False; want.sort(key=lambda z: -len(z[0]))
    for R, S in want:
        ur = set(R); uc = set()
        while len(S) < 4:
            r = max((r for r in range(b) if r not in ur), key=lambda r: free[r].sum()-sum(free[r, i] for i in uc)); i = max((i for i in range(g) if free[r, i] and i not in uc), key=lambda i: free[:, i].sum())
            free[r, i] = False; ur.add(r); uc.add(i); S.append(cell(r, i))
        st.add(S)
    left = [(int(r), int(i)) for r, i in zip(*np.nonzero(free))]
    if len(left) % 4:
        S = []; cnt = free.sum(1), free.sum(0)
        for r, i in sorted(left, key=lambda z: -cnt[0][z[0]]-cnt[1][z[1]]):
            if len(S) < 6 and all(r != a and i != z for a, z in S): S.append((r, i))
        st.add([cell(*z) for z in S]); left = [z for z in left if z not in S]
    for S in edge.equal_classes(left, len(left)//4): st.add([cell(*z) for z in S])
    return st


def build(b, c, E):
    """the construction that edge.py names for this size; returns (name, state)"""
    name, how = edge.settle(b, c, E); x = b*E-c; assert how
    if name == 'S2': N = E//2; T, lab = tensor('S', b, N, b*N-c); return name, fill(T, lab, edge.blocks_S(b, N, b*N-c), True)
    if name == 'thin': Es, nu = edge.thin(b, E, x); return name, aligned(random_state((b, E, x), 1), Es, nu)
    data = {'S': edge.blocks_S, 'F': edge.blocks_F, 'T': edge.blocks_T, 'simple': edge.blocks_simple, 'table': edge.blocks_table}[name](b, E, x)
    return name, fill(*tensor(name, b, E, x), data)


SMALL = [(13, 25, 5), (13, 40, 10), (12, 13, 4), (12, 15, 4), (14, 15, 4), (12, 30, 6), (12, 20, 6), (14, 24, 10), (12, 38, 4), (12, 41, 4), (13, 31, 3), (17, 43, 3), (12, 24, 2), (13, 13, 1), (13, 14, 2), (12, 45, 4),
         (13, 48, 4), (12, 44, 4), (13, 33, 3)]
LARGE = [(13, 164, 14), (12, 152, 14), (16, 91, 6), (15, 69, 5), (19, 49, 3), (15, 56, 4), (15, 39, 3), (17, 81, 5), (14, 80, 6), (16, 59, 4), (12, 143, 12), (20, 116, 6)]


if __name__ == '__main__':
    a = sys.argv[1:]; mode = a[0] if a else ''; n = [int(v) for v in a[1:]]; worst = 0
    if mode == 'any':
        for seed in range(n[0] if n else 4):
            b, E, x = [(18, 4, 5), (21, 3, 8), (16, 6, 3), (20, 4, 6), (22, 4, 7), (21, 6, 4)][seed % 6]; Es, nu = edge.thin(b, E, x); t0 = time.time()
            d, e = aligned(random_state((b, E, x), 100+seed), Es, nu).measure(); print('any Q, seed %d: 2 x %d x %d x %d  deviation %.0e  [%.0f s]' % (seed, b, b*E-x, d, max(e), time.time()-t0), flush=True)
    else:
        for b, c, E in [tuple(n)] if mode == 'one' else SMALL+([] if mode == 'small' else LARGE):
            t0 = time.time(); name, st = build(b, c, E); d, e = st.measure(); worst = max(worst, *e); assert 2*d == b*c-E
            print('%-7s 2 x %d x %d x %d  (E = %d, x = %d)  AD, AB, AC off by %s, cells %.0e  [%.0f s]' % (name, b, c, d, E, b*E-c, ' '.join('%.0e' % v for v in e[:3]), e[3], time.time()-t0), flush=True)
        print('largest deviation: %.0e' % worst)
