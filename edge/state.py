"""Real states for "The sliver", built from the text of the note and measured.  Lucy, 12-31.  Uses my own cut.py of edge-check (coloring) and the vectors of thin.py (Lemma 18 of the paper), nothing of the note's programs.
python state.py chain b E x [seed] | any b E x [seed] [thin] ...     groups separated by commas.   thin: an X whose a_r have a smaller rank where possible"""
import sys, random, numpy as np; sys.path[:0] = ['.', '../all']
from thin import vectors
import cut
from count import rule, good, column, chain, halves
H = lambda M: M.conj().T
def null(A, tol=1e-8): U, s, V = np.linalg.svd(A); r = int((s > tol).sum()); assert not ((s > 1e-11) & (s < tol)).any(), 'rank'; return H(V[r:])
def iso(v): return v/np.linalg.norm(v)
def measure(sets, b, c, d, Q):                    # sets: [list of (b x c arrays or (r, i) cells), weights].  Everything is tested here, whatever was said before
    W = np.zeros((2, d, b, c), complex); at = 0; tot = 0; seen = np.zeros((b, c), int); big = []; cache = {}
    for vs, w in sets:
        n = len(vs); assert good(round(sum(w))) or (n == 6 and min(w) == 1), 'sum'; cells = [v for v in vs if isinstance(v, tuple)]; dense = [v for v in vs if not isinstance(v, tuple)]
        assert len({r for r, _ in cells}) == len(cells) == len({i for _, i in cells}), 'single cells attack each other'
        for r, i in cells: seen[r, i] += 1
        for k, v in enumerate(dense):
            for r, i in cells: assert abs(v[r]).max() < 1e-9 and abs(v[:, i]).max() < 1e-9, 'a cell touches a vector'
            for u in dense[:k]: assert abs(H(u) @ v).max() < 1e-9 and abs(u @ H(v)).max() < 1e-9, 'two vectors touch'
            big.append(v.ravel())
        key = tuple(np.round(w, 12)); u = cache[key] if key in cache else cache.setdefault(key, vectors(list(w))); f = u.shape[2]
        for v, t in zip(vs, u):
            if isinstance(v, tuple): W[:, at:at+f, v[0], v[1]] += t
            else: r = np.where(abs(v).max(1) > 0)[0]; W[:, at:at+f, r] += np.einsum('af,rc->afrc', t, v[r])
        at += f; tot += n
    assert at == d and tot == b*c - Q.shape[1]*0 - (0 if Q.shape[1] == 0 else Q.shape[1]), (at, d, tot, b*c); assert seen.max() <= 1
    B = np.column_stack(big + ([Q] if Q.shape[1] else [])); assert abs(H(B) @ B - np.eye(B.shape[1])).max() < 1e-9 and abs(B[seen.ravel() > 0]).max(initial=0) < 1e-9 and B.shape[1] + seen.sum() == b*c, 'not an orthonormal basis'
    W /= (2*d)**.5; W = W.transpose(0, 2, 3, 1); dev = 0
    for M, n in ((W.reshape(2*b, -1), 2*b), (W.transpose(0, 2, 1, 3).reshape(2*c, -1), 2*c), (W.transpose(0, 3, 1, 2).reshape(2*d, -1), 2*d)): dev = max(dev, abs(M @ H(M) - np.eye(n)/n).max())
    return dev
def rest_in_fours(free, b, g, cls):               # free cells (r, i); cls[i]: all columns are single levels.  One six if needed, the rest in fours
    edges = [(r, i) for r in range(b) for i in range(g) if free[r, i]]; D = max(free.sum(1).max(), free.sum(0).max()); assert len(edges) % 2 == 0 and len(edges) >= 5*D + 1 and D >= 5, (len(edges), D); out = []
    if len(edges) % 4: six = sorted(max(cut.color(edges, int(D), b, g), key=len))[:6]; assert len(six) == 6; out.append(six); edges = [q for q in edges if q not in set(six)]
    four = cut.level(cut.color(edges, len(edges)//4, b, g), 4); assert four; return out + [sorted(s) for s in four], len(edges)/D
# ---------- Section 3
def chains(b, E, x, seed=1):
    rnd = random.Random(seed); p, q = min(b, x), max(b, x); c = b*E - x; d = (b*c - E)//2; assert (b*c - E) % 2 == 0 and c > b*b and 0 < x < E < 6*x; rho = x/E
    V = np.zeros((E, b)); own = []; share = []; cell = np.full((b, q), -1)       # V[e] = entries of the chain vector e in the rows; own[e] = diagonal; cell[r, j] = level of X (or -1)
    for j in range(q):
        A, u, z, m, P = column(p, q, E, j + 1); ks = chain(p, A, u, z, m, P); y = np.array([A] + [u]*(p-2) + [z])/P; s = np.concatenate([[0], np.cumsum(y)]); place = [(i, (i + j) % q) for i in range(p)]; rows = [pl[0] if x >= b else pl[1] for pl in place]
        for i, r in enumerate(rows): cell[r, j] = place[i][1] if x >= b else place[i][0]
        T = np.zeros((m, p)); cuts = [-2] + ks + [p]
        for i in range(m): T[i, cuts[i] + 2:cuts[i+1]] = np.sqrt(y[cuts[i] + 2:cuts[i+1]])
        for i, k in enumerate(ks, 1):                                            # v, v' on the pair (k, k+1): squared lengths i - s_k and s_{k+2} - i, orthogonal, squares add up to y_k, y_{k+1}
            w, w2, a, a2 = y[k], y[k+1], i - s[k], s[k+2] - i; o = -max(0, w*w2 - a*a2)**.5; l, U = np.linalg.eigh(np.array([[w, o], [o, w2]])); t = [0, 1] if abs(l[0] - a) < abs(l[1] - a) else [1, 0]; assert abs(l[t[0]] - a) < 1e-9 and abs(l[t[1]] - a2) < 1e-9
            T[i-1, k:k+2] = max(a, 0)**.5*U[:, t[0]]; T[i, k:k+2] = max(a2, 0)**.5*U[:, t[1]]
        assert abs(T @ T.T - np.eye(m)).max() < 1e-9 and abs((T**2).sum(0) - y).max() < 1e-9; e0 = len(own)
        for i in range(m):
            for k in range(p): V[e0 + i, rows[k]] = T[i, k]
            own.append(j); share.append([tuple(rows[k:k+2]) for k in ([ks[i-1]] if i else []) + ([ks[i]] if i < m - 1 else [])])
    assert len(own) == E
    X = np.zeros((b, E, x))
    for e in range(E):
        for r in range(b):
            if cell[r, own[e]] >= 0: X[r, e, cell[r, own[e]]] = rho**.5*V[e, r]
    G = X.reshape(b*E, x); assert abs(G.T @ G - np.eye(x)).max() < 1e-9 and abs(np.einsum('ren,sen->rs', X, X) - x/b*np.eye(b)).max() < 1e-9 and abs(np.einsum('ren,rfn->ef', X, X) - rho*np.eye(E)).max() < 1e-9, 'X is not uniform'
    blk = {}; C = []; ofs = {}; at = 0                                             # blocks of C: key ('x', xi) or ('o', r, j)
    for r in range(b):
        for j in range(q): blk.setdefault(('x', int(cell[r, j])) if cell[r, j] >= 0 else ('o', r, j), []).append((r, j))
    for k, L in sorted(blk.items()):
        I = [r*E + e for r, j in L for e in range(E) if own[e] == j]; B = np.zeros((b*E, len(I) - (k[0] == 'x')))
        if k[0] == 'x': v = G[I, k[1]]; assert abs(v @ v - 1) < 1e-9; B[I] = null(v[None])
        else: B[I, range(len(I))] = 1
        C.append(B); ofs[k] = (at, at + B.shape[1]); at += B.shape[1]
    C = np.hstack(C); assert C.shape == (b*E, c) and abs(C.T @ G).max() < 1e-9; A = C.reshape(b, E, c)          # A[r, e] = P(r x e) in the basis of C
    Q = ((E/c)**.5*A.transpose(1, 0, 2)); assert abs(Q.reshape(E, -1) @ Q.reshape(E, -1).T - np.eye(E)).max() < 1e-9
    gam = lambda r, j: ofs[('x', int(cell[r, j])) if cell[r, j] >= 0 else ('o', r, j)]
    # new basis of C in every row?  No: single cells are |r> x v with v from a basis that depends on the row.  Kept as vectors, with the block as its name
    names = sorted(ofs, key=lambda k: ofs[k]); num = {k: i for i, k in enumerate(names)}; pool = {}
    for r in range(b):
        j_at = {gam(r, j): j for j in range(q)}
        for k in names:
            lo, hi = ofs[k]; L = np.eye(hi - lo); j = j_at.get((lo, hi))
            if j is not None: L = null(np.array([A[r, e, lo:hi] for e in range(E) if own[e] == j]))
            lst = []
            for v in L.T: w = np.zeros((b, c)); w[r, lo:hi] = v; lst.append(w)
            pool[r, num[k]] = lst
    n = np.array([[len(pool[r, k]) for k in range(len(names))] for r in range(b)]); assert (n.sum(1) == c - E).all(); D = max(n.sum(0).max(), n.sum(1).max()); sets = []; second = []
    unit = lambda r, e: iso(np.where(np.arange(b)[:, None] == r, A[:, e], 0))
    full_L = []
    for e in range(E):
        sp = share[e]; used = {r for t in sp for r in t}; L = []
        for t in sp: w = np.zeros((b, c)); w[list(t)] = A[list(t), e]; L.append(iso(w))
        M = len(sp); others = [r for r in range(b) if r not in used]; rnd.shuffle(others)
        while not good(b - 1 - M):
            r, s = others.pop(), others.pop(); f, h = unit(r, e), unit(s, e); a, a2 = np.linalg.norm(A[r, e]), np.linalg.norm(A[s, e]); N = np.hypot(a, a2); L.append((a*f + a2*h)/N); second.append(((a2*f - a*h)/N, {r, s}, {num_of(gam(r, own[e]), ofs, num), num_of(gam(s, own[e]), ofs, num)})); M += 1
        L += [unit(r, e) for r in others]; w = [1 - float((v*Q[e]).sum())**2 for v in L]; assert len(L) == b - M and abs(sum(w) - (b - 1 - M)) < 1e-9; full_L.append((L, [min(1., v) for v in w]))
    for e in range(E - 1):
        for t in set(share[e]) & set(share[e+1]):
            if own[e] != own[e+1]: continue
            r, s = t; S = np.array([(np.where(np.arange(b)[:, None] == a, A[:, f], 0)).ravel() for a in t for f in (e, e+1)]); O = np.linalg.qr(S.T)[0]; assert O.shape[1] == 4
            K = np.array([iso(sum(np.where(np.arange(b)[:, None] == a, A[:, f], 0) for a in t).ravel()) for f in (e, e+1)]); assert abs(K @ K.T - np.eye(2)).max() < 1e-9; R = O @ null(K @ O); assert R.shape[1] == 2
            for v in R.T: second.append((v.reshape(b, c), {r, s}, {num_of(gam(r, own[e]), ofs, num), num_of(gam(s, own[e]), ofs, num)}))
    assert len(second) == sum(b - len(L) for L, _ in full_L); rnd.shuffle(second)
    for v, rr, kk in second:                                                     # three free places that do not touch: any, as long as there is one
        cand = [(r, k) for r in range(b) if r not in rr for k in range(len(names)) if k not in kk and n[r, k]]; rnd.shuffle(cand); pick = []
        for r, k in cand:
            if all(r != a and k != z for a, z in pick): pick.append((r, k))
            if len(pick) == 3: break
        assert len(pick) == 3, 'no partners'
        vs = [v]
        for r, k in pick: n[r, k] -= 1; vs.append(pool[r, k].pop())
        sets.append((vs, [1.]*4))
    edges = [(r, k) for r in range(b) for k in range(len(names)) for _ in range(n[r, k])]; assert len(edges) % 2 == 0 and len(edges) >= 5*D + 1; parts = []
    if len(edges) % 4:
        six = sorted(max(cut.color(edges, int(D), b, len(names)), key=len))[:6]; assert len(six) == 6; parts.append(six)
        for t in six: edges.remove(t)
    parts += [sorted(s) for s in cut.level(cut.color(edges, len(edges)//4, b, len(names)), 4)]
    for s in parts: sets.append(([pool[t].pop() for t in s], [1.]*len(s)))
    assert not any(pool.values()); sets += full_L; cnt = [sum(len(L) == b - M for L, _ in full_L) for M in range(4)]
    dev = measure(sets, b, c, d, np.zeros((b*c, 0)))
    print('chains b = %d, E = %d, x = %d: 2 x %d x %d x %d | e with 0, 1, 2, 3 merged pairs: %s, shared pairs %d, D %d, cells %d | largest deviation %.1e' % (b, E, x, b, c, d, cnt, sum(len(s) for s in share)//2, D, b*(c-E), dev), flush=True)
def num_of(t, ofs, num): return next(num[k] for k, v in ofs.items() if v == t)
# ---------- Section 4
def random_X(b, E, x, rng, thin):
    T = rng.normal(size=(b, E, x)) + 1j*rng.normal(size=(b, E, x))
    if thin and x > 2:                            # two blocks: X = X1 + X2 with X_i inside B_i x E_i, so every a_r has only half the rank
        assert b % 2 == E % 2 == x % 2 == 0 and rule(b//2, E//2, x//2); X = np.zeros((b, E, x), complex)
        for i in range(2): X[i*b//2:(i+1)*b//2, i*E//2:(i+1)*E//2, i*x//2:(i+1)*x//2] = random_X(b//2, E//2, x//2, rng, False)
        return X
    if thin:                                      # x = 2: two vectors on single cells, as in Proposition 6
        de = abs(E - b); N = b//de; assert b == N*de and E == (N + 1)*de; X = np.zeros((b, E, 2), complex)
        for s in range(de):
            for i in range(N): X[s*N + i, s*(N+1) + i, 0] = (N - i)**.5; X[s*N + i, s*(N+1) + i + 1, 1] = (i + 1)**.5
        return X/np.linalg.norm(X[:, :, 0])
    for it in range(50000):
        worst = 0
        for ax, n in enumerate((b, E, x)):
            M = np.moveaxis(T, ax, 0).reshape(n, -1); M = M/np.linalg.norm(M); w, V = np.linalg.eigh(M @ H(M)); worst = max(worst, abs(w*n - 1).max()); M = (V/np.sqrt(w*n)) @ H(V) @ M; T = np.moveaxis(M.reshape([n] + [m for a, m in enumerate((b, E, x)) if a != ax]), 0, ax)
        if worst < 1e-14: break
    assert worst < 1e-12, worst; return T*x**.5
def any_x(b, E, x, seed=1, thin=False):
    rng = np.random.default_rng(seed); rnd = random.Random(seed); c = b*E - x; d = (b*c - E)//2; n = E - x; assert (b*c - E) % 2 == 0 and c > b*b and E >= 6*x and rule(b, E, x)
    X = random_X(b, E, x, rng, thin); G = X.reshape(b*E, x); assert abs(H(G) @ G - np.eye(x)).max() < 1e-9 and abs(np.einsum('ren,sen->rs', X, X.conj()) - x/b*np.eye(b)).max() < 1e-9 and abs(np.einsum('ren,rfn->ef', X, X.conj()) - x/E*np.eye(E)).max() < 1e-9
    C = np.zeros((b*E, c), complex); ranks = []
    for r in range(b):                            # a_r u = X^dagger (r x u); N_r inside its kernel
        K = null(H(X[r])); ranks.append(E - K.shape[1]); O = np.linalg.qr(rng.normal(size=(K.shape[1],)*2) + 1j*rng.normal(size=(K.shape[1],)*2))[0]; C[r*E:(r+1)*E, r*n:(r+1)*n] = (K @ O)[:, :n]
    g = b*n; J = null(H(np.hstack([C[:, :g], G]))); assert J.shape[1] == (b-1)*x; C[:, g:] = J; assert abs(H(C) @ C - np.eye(c)).max() < 1e-9 and abs(H(C) @ G).max() < 1e-9
    A = C.reshape(b, E, c).conj()                 # P(r x e) = sum_i conj(C[(r,e), i]) c_i: row e of A[r]
    Q = (E/c)**.5*A.transpose(1, 0, 2); assert abs(np.einsum('erc,frc->ef', Q, Q.conj()) - np.eye(E)).max() < 1e-9
    who = lambda i: i//n                          # the row to which a column of the C_s belongs
    for r in range(b): assert all(abs(A[r][:, s*n:(s+1)*n]).max() < 1e-9 for s in range(b) if s != r), 'P(r x u) leaves C_r + J'
    rows = list(range(b)); rnd.shuffle(rows); R = [rows[:4]]; at = 4; qq, rr = divmod(b - 4, 4)
    for i in range(4): k = qq + (i < rr); R.append(rows[at:at+k]); at += k
    def phi(S, u):                                # u: E x k coefficients; returns b x c x k
        out = np.zeros((b, c, u.shape[1]), complex)
        for r in S: out[r] = np.einsum('ei,ek->ik', A[r], u)
        return out
    gr = [np.einsum('ei,fi->ef', A[r].conj(), A[r]) for r in range(b)]             # <P(r x e), P(r x f)> = 1 - G_r
    gS = lambda S: sum(gr[r] for r in S)
    flat = lambda T: T.reshape(b*c, -1)
    free = np.zeros((b, g), bool)
    for r in range(b): free[r] = [who(i) != r for i in range(g)]
    sets = []; used = np.zeros(b, int)
    # the top: Lemma H
    gk = [gS(S) for S in R]; beta = b - x/E; assert abs(sum(gk) - beta*np.eye(E)).max() < 1e-9; inv = [np.linalg.inv(m) for m in gk]; top = []; label = []
    s_ = lambda j, k: (gk[j] @ gk[k] + gk[k] @ gk[j])/(2*beta); k_ = lambda j, k: (gk[j] @ gk[k] - gk[k] @ gk[j])/(2*beta); low = 9
    for j in range(1, 5):
        for k in range(j + 1, 5):
            M = np.block([[s_(j, k) + s_(0, j)/3, -s_(j, k) - k_(j, k)], [-s_(j, k) - H(k_(j, k)), s_(j, k) + s_(0, k)/3]]); assert abs(M - H(M)).max() < 1e-9; w, U = np.linalg.eigh(M); low = min(low, w.min()); assert w.min() > 0, 'not positive'
            L = U*np.sqrt(w); uj, uk = L[:E], L[E:]                                 # the form of the square number t is <u_j, z> + <u_k, z'>
            top.append(phi(R[j], inv[j] @ uj) + phi(R[k], inv[k] @ uk) + phi(R[0], inv[0] @ -(uj + uk))); label += [(j, k)]*(2*E)
    W = np.concatenate([flat(t) for t in top], 1); Gm = H(W) @ W; assert abs(H(flat(Q.transpose(1, 2, 0))) @ W).max() < 1e-9, 'w is not orthogonal to Q'; assert abs(Gm @ Gm - Gm).max() < 1e-9 and abs(np.trace(Gm) - 4*E) < 1e-7, 'not a tight frame'
    w, U = np.linalg.eigh(np.eye(12*E) - Gm); z = H(U[:, w > .5]); assert z.shape == (8*E, 12*E); at = 0                # Naimark
    for r in R[0]:
        L = [i for i in range(g) if who(i) in R[0] and who(i) != r]; L = rnd.sample(L, 2*E)
        for i in L: W[r*c + i] = z[at]; at += 1; free[r, i] = False; used[r] += 1
    assert at == 8*E and abs(H(W) @ W - np.eye(12*E)).max() < 1e-9
    def partners(v, lst, allowed, own):           # v with the next three rows, any free column that is allowed
        cells = []
        for r in lst:
            L = [i for i in range(g) if free[r, i] and allowed(r, who(i)) and i not in [q[1] for q in cells]]; assert L, 'no free column'; i = rnd.choice(L); free[r, i] = False; used[r] += 1; cells.append((r, i))
        sets.append(([v] + cells, [1.]*4))
    turn = {}
    for t, (j, k) in enumerate(label):
        l, m = [i for i in range(1, 5) if i not in (j, k)]; lst = R[l] + R[m]; a = turn.get((j, k), 0); turn[j, k] = a + 3; partners(W[:, t].reshape(b, c), [lst[(a + i) % len(lst)] for i in range(3)], lambda r, s: s in (R[m] if r in R[l] else R[l]), None)
    top1 = used.copy()
    nodes = [S for S_ in R for S in halves(S_)]; assert len(nodes) == b - 5
    for S in nodes:
        k = (len(S) + 1)//2; S1, S2 = S[:k], S[k:]; i1, i2 = np.linalg.inv(gS(S1)), np.linalg.inv(gS(S2)); N = flat(phi(S1, i1) - phi(S2, i2)); N = N @ np.linalg.inv(np.linalg.cholesky(H(N) @ N)).conj().T; assert abs(H(N) @ N - np.eye(E)).max() < 1e-9
        out = [r for r in range(b) if r not in S]; a = 0
        for v in N.T: partners(v.reshape(b, c), [out[(a + i) % len(out)] for i in range(3)], lambda r, s: s not in S, None); a += 3
    f = b % 4; F = rows[:]; rnd.shuffle(F); four, lone = F[:b-f], F[b-f:]; JJ = A[:, :, g:]; Jr = lambda S: null(np.concatenate([A[r][:, g:].conj() for r in S])) if S else None                                    # coefficients of v in J with no part in r x E
    def vec(r, v): w = np.zeros((b, c), complex); w[r, g:] = v; return w
    m = (b - 5)*x; turn3 = 0
    for q in range(0, b - f, 4):
        S = four[q:q+4]; K = Jr(S); assert K.shape[1] >= m, 'dimension of the common part'; K = K[:, :m]
        for i in range(m): sets.append(([vec(r, K[:, (i + t) % m]) for t, r in enumerate(S)], [1.]*4))
        for r in S:
            T = Jr([r]); assert T.shape[1] == (b-2)*x; T = T @ null(H(K) @ T); assert T.shape[1] == 3*x; a = four.index(r)
            for v in T.T: partners(vec(r, v), [four[(a + i) % len(four)] for i in (1, 2, 3)], lambda r_, s: True, None)
    for r in lone:
        T = Jr([r]); out = [s for s in range(b) if s != r]; a = 0; assert T.shape[1] == (b-2)*x
        for v in T.T: partners(vec(r, v), [out[(a + i) % len(out)] for i in range(3)], lambda r_, s: True, None); a += 3
    assert free.sum() == b*(b-1)*n - 8*E - 36*E - 3*(b-5)*E - 3*((b-f)*3*x + f*(b-2)*x); rest, ratio = rest_in_fours(free, b, g, None); sets += [(s, [1.]*len(s)) for s in rest]
    dev = measure(sets, b, c, d, flat(Q.transpose(1, 2, 0)))
    print('any X  b = %d, E = %d, x = %d%s: 2 x %d x %d x %d | ranks of a_r %s, smallest eigenvalue of n_jk %.2f, cells used in a row %d to %d of %d, left %.1f D | largest deviation %.1e' % (b, E, x, ' (thin)' if thin else '', b, c, d, sorted(set(ranks)), low, used.min(), used.max(), (b-1)*n, ratio, dev), flush=True)
if __name__ == '__main__':
    for job in ' '.join(sys.argv[1:]).split(','):
        k, *a = job.split(); t = 'thin' in a; a = [int(v) for v in a if v != 'thin']
        if k == 'chain': chains(*a)
        else: any_x(*a, thin=t)
