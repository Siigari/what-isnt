"""Section 6 of "The edge", aligned rows, step by step from the text, with a random X: every claim about spaces and dimensions is checked on the way, the state is built and measured.  Lucy, 12-31.
python aligned_state.py b E x [seed] ...   groups of three or four numbers, separated by commas"""
import sys, numpy as np, random; sys.path.insert(0, '../all')
from thin import vectors
from edge2 import *
import cut
K_ = '../'; Zf = {(2, t): K_ + 'knots/z-2-2-%d-%d.npy' % (t, t) for t in (4, 5, 6, 7)}; Zf.update({(3, 4): K_ + 'knots/z-2-3-4-6.npy', (3, 6): K_ + 'all/seeds/z-2-3-6-9.npy'})
def null(A, tol=1e-9): U, s, V = np.linalg.svd(A); r = int((s > tol).sum()); assert r == len(s) or s[r:].max(initial=0) < 1e-10; return V[r:].conj().T          # orthonormal columns
def span(A, tol=1e-9):                            # orthonormal columns spanning the columns of A
    if A.size == 0: return A.reshape(A.shape[0], 0)
    U, s, V = np.linalg.svd(A, full_matrices=False); assert not ((s > 1e-11) & (s < tol)).any(); return U[:, s > tol]
def minus(A, B):                                  # orthonormal basis of span(A) minus span(B); A, B orthonormal columns, B inside A
    if B.shape[1] == 0: return A
    assert abs(B - A @ (A.conj().T @ B)).max() < 1e-9; return A @ null((A.conj().T @ B).conj().T)
def grow(S, A, n, rng):                           # S inside span(A), larger until dimension n
    R = minus(A, S); assert S.shape[1] <= n <= A.shape[1]; k = n - S.shape[1]
    if k == 0: return S
    M = rng.normal(size=(R.shape[1], R.shape[1])) + 1j*rng.normal(size=(R.shape[1], R.shape[1])); Q = np.linalg.qr(M)[0][:, :k]; return np.hstack([S, R @ Q])
def random_X(b, E, x, rng):
    T = rng.normal(size=(b, E, x)) + 1j*rng.normal(size=(b, E, x))
    for it in range(20000):
        worst = 0
        for ax, n in enumerate((b, E, x)):
            M = np.moveaxis(T, ax, 0).reshape(n, -1); M = M/np.linalg.norm(M); r = M @ M.conj().T; w, V = np.linalg.eigh(r); worst = max(worst, abs(w*n - 1).max()); M = (V/np.sqrt(w*n)) @ V.conj().T @ M; T = np.moveaxis(M.reshape([n] + [m for a, m in enumerate((b, E, x)) if a != ax]), 0, ax)
        if worst < 1e-14: break
    assert worst < 1e-12, worst; return T*x**.5   # orthonormal vectors in B x E
def build(b, E, x, seed=1):
    rng = np.random.default_rng(seed); h = x*E - b; c = b*E - x; d = (b*c - E)//2; parts, nu = choice(b, E, x)
    if not aligned(b, E, x, parts, nu)[0]: parts, nu = wider(b, E, x)
    assert aligned(b, E, x, parts, nu)[0] and rule(b, E, x) and (b*c - E) % 2 == 0; m = len(parts); pe = [l for l, p in enumerate(parts) for _ in range(p)]          # the part of every e
    X = random_X(b, E, x, rng); N = []
    for j in range(m):
        out = [e for e in range(E) if pe[e] != j]; A = X[:, out, :].conj().reshape(b, -1).T; n = null(A); assert n.shape[1] >= x*parts[j] - h, 'Lemma E'; Q = np.linalg.qr(rng.normal(size=(n.shape[1],)*2) + 0j)[0]; N.append((n @ Q)[:, :nu[j]]); 
    allN = np.hstack(N); assert abs(allN.conj().T @ allN - np.eye(allN.shape[1])).max() < 1e-9, 'the N_j are orthogonal'
    U = np.hstack([allN, null(allN.conj().T)]); X = np.einsum('br,ben->ren', U.conj(), X); own = [j for j in range(m) for _ in range(nu[j])] + [None]*(b - sum(nu)); b0 = b - sum(nu)
    hon = [(r, e) for r in range(b) if own[r] is not None for e in range(E) if pe[e] != own[r]]; g = len(hon); H = np.zeros((b*E, g), complex); H[[r*E + e for r, e in hon], range(g)] = 1; P = X.reshape(b*E, x); assert abs(H.conj().T @ P).max() < 1e-9, 'honest columns are in C'
    Cp = null(np.hstack([H, P]).conj().T); c1 = Cp.shape[1]; assert g + c1 == c; C = np.hstack([H, Cp]).reshape(b, E, c); q = (E/c)**.5*C.transpose(1, 0, 2)          # q[e, r, i]
    assert abs(np.einsum('eri,fri->ef', q.conj(), q) - np.eye(E)).max() < 1e-10; phi = q[:, :, g:].copy(); n_ = [sum(nu) - v for v in nu]
    for e in range(E):
        for r in range(b):
            if own[r] is not None and own[r] != pe[e]: assert abs(phi[e, r]).max(initial=0) < 1e-9; i = hon.index((r, e)); v = q[e, r].copy(); v[i] -= (E/c)**.5; assert abs(v).max() < 1e-9
        assert np.linalg.norm(phi[e]) > 1e-6
    groups = []; r0 = 0
    for j in range(m): groups += [(list(range(r0 + 2*i, r0 + 2*i + 2)), j) for i in range(nu[j]//2)]; r0 += nu[j]
    R = list(range(b - b0, b)); 
    if b0 % 2: groups.append((R[:3], None)); R = R[3:]
    groups += [(R[2*i:2*i+2], None) for i in range(len(R)//2)]
    first, rect, AN, AR = [], [], {j: [] for j in range(m)}, []; full = lambda rows, M: M          # vectors are kept as b x c1 matrices, flattened
    def put(rows, V, a):                          # a: columns in C^s x C^v -> columns in B x C'
        s = len(rows); v = V.shape[1]; a = a.reshape(s, v, -1); out = np.zeros((b, c1, a.shape[2]), complex); out[rows] = np.einsum('svk,iv->sik', a, V); return out.reshape(b*c1, -1)
    svsum = 0
    for rows, j in groups:
        s = len(rows); Es = [e for e in range(E) if j is None or pe[e] == j]; EI = len(Es); v = min(s*EI, c1)
        while not (c1 - v == 0 or (c1 - v >= 4 and (s == 2 or (c1 - v) % 2 == 0))): v += 1
        svsum += s*v; V = grow(span(np.vstack([phi[e][rows] for e in Es]).T), np.eye(c1) + 0j, v, rng); a = np.stack([(phi[e][rows] @ V.conj()).ravel() for e in Es], 1); assert abs(np.stack([phi[e][rows].ravel() for e in Es], 1) - np.stack([(a[:, k].reshape(s, v) @ V.T).ravel() for k in range(EI)], 1)).max() < 1e-9
        A = grow(span(a), np.eye(s*v) + 0j, EI, rng); K1 = minus(np.eye(s*v) + 0j, A); assert K1.shape[1] == s*v - EI
        first += [(rows, w) for w in put(rows, V, K1).T]; (AR if j is None else AN[j]).append(put(rows, V, A))
        if c1 - v: rect.append((rows, null(V.conj().T).conj() if False else minus(np.eye(c1) + 0j, V)))
    second, third, Z = [], [], {j: np.zeros((b*c1, 0), complex) for j in range(m)}; Rrows = [r for r in range(b) if own[r] is None]
    if AR:
        A = np.hstack(AR); S = []
        for l in range(m): M = np.zeros((b, c1, parts[l]), complex); M[Rrows] = np.stack([phi[e][Rrows] for e in range(E) if pe[e] == l], 2); S.append(span(M.reshape(b*c1, -1)))
        T = np.hstack(S); assert abs(T.conj().T @ T - np.eye(T.shape[1])).max() < 1e-9, 'the parts in R are orthogonal'
        rest = minus(A, T)
        for l in range(m): k = parts[l] - S[l].shape[1]; Z[l] = np.hstack([S[l], rest[:, :k]]); rest = rest[:, k:]
        assert rest.shape[1] == (len(AR) - 1)*E; second = [(Rrows, w) for w in rest.T]
    for l in range(m):
        A = np.hstack(AN[l] + [Z[l]]); F_ = np.stack([phi[e].ravel()/np.linalg.norm(phi[e]) for e in range(E) if pe[e] == l], 1); assert abs(F_.conj().T @ F_ - np.eye(parts[l])).max() < 1e-9; W_ = minus(A, F_); assert W_.shape[1] == (nu[l]//2 - (0 if AR else 1))*parts[l]; third += [(l, w) for w in W_.T]
    Delta = len(first) + len(second) + len(third); assert Delta == svsum - E
    # partners: rows first
    cnt = [0]*b; plan = []
    for rows, w in first: t = sorted((r for r in range(b) if r not in rows), key=lambda r: cnt[r])[:3]; plan.append((w, t)); [cnt.__setitem__(r, cnt[r] + 1) for r in t]
    u = 3*(len(first) - 1)//(b - 5) + 1; assert max(cnt) <= u, ('u', max(cnt), u); two = [r for r in range(b) if own[r] is not None]; p = 0; c2 = [0]*b
    for rows, w in second: t = [two[(p + i) % len(two)] for i in range(3)]; p += 3; plan.append((w, t)); [c2.__setitem__(r, c2[r] + 1) for r in t]
    c3 = {l: [0]*b for l in range(m)}; pt = [0]*m
    for l, w in third: lst = [r for r in two if own[r] != l]; t = [lst[(pt[l] + i) % len(lst)] for i in range(3)]; pt[l] += 3; plan.append((w, t)); [c3[l].__setitem__(r, c3[l][r] + 1) for r in t]
    assert all(max(c3[l]) <= up(3*sum(1 for q_ in third if q_[0] == l), n_[l]) for l in range(m)) and max(c2) <= (up(3*len(second), b - b0) if AR else 0)
    # then columns: any free one will do
    free = [[r != hon[i][0] for i in range(g)] for r in range(b)]; sets = []; pick = random.Random(seed)
    for w, t in plan:
        cells = []; used = set()
        for r in t: L = [i for i in range(g) if free[r][i] and i not in used]; assert L, 'no free column'; i = pick.choice(L); used.add(i); free[r][i] = False; cells.append((r, i))
        sets.append((w, cells))
    edges = [(r, i) for r in range(b) for i in range(g) if free[r][i]]; M = len(edges); assert M == g*(b - 1) - 3*Delta and M % 2 == 0 and M >= 5*max(g, b - 1) + 1; six = None
    if M % 4: cl = max(cut.color(edges, max(g, b - 1), b, g), key=len); six = sorted(cl)[:6]; assert len(six) == 6; edges = [q_ for q_ in edges if q_ not in set(six)]
    four = cut.level(cut.color(edges, len(edges)//4, b, g), 4); assert four and all(len(s) == 4 for s in four)
    # the state
    W = np.zeros((2, d, b, c), complex); at = 0; tot = 0; bell = vectors([1.]*4); hexa = vectors([1.]*6)
    def add(vs, U_):
        nonlocal at; W[:, at:at + U_.shape[2]] += np.einsum('nrc,naf->afrc', vs, U_); at += U_.shape[2]
    def cell(r, i): M_ = np.zeros((b, c), complex); M_[r, i] = 1; return M_
    for s in four: add(np.array([cell(*q_) for q_ in s]), bell); tot += 4
    if six: add(np.array([cell(*q_) for q_ in six]), hexa); tot += 6
    for w, cells in sets: M_ = np.zeros((b, c), complex); M_[:, g:] = w.reshape(b, c1); add(np.array([M_] + [cell(*q_) for q_ in cells]), bell); tot += 4
    for e in range(E):
        f = np.zeros((b, c), complex); f[:, g:] = phi[e]; nf = np.linalg.norm(f); vs = [f/nf] + [cell(r, hon.index((r, e))) for r in range(b) if own[r] is not None and own[r] != pe[e]]; w = [1 - abs((v.conj()*q[e]).sum())**2 for v in vs]; assert abs(sum(w) - n_[pe[e]]) < 1e-9; add(np.array(vs), vectors(w)); tot += len(vs)
    for rows, T in rect:
        s, t = len(rows), T.shape[1]; k = 0
        while k < t:
            a = 4 if t - k >= 8 or t - k == 4 else t - k; assert (s, a) in Zf, (s, a); z = np.load(Zf[s, a])*(s*a)**.5; U_ = np.einsum('astD,it->aDsi', z, T[:, k:k + a]); D = z.shape[3]; W[:, at:at + D][:, :, rows, g:] += U_.transpose(0, 1, 2, 3); at += D; k += a; tot += s*a
    assert at == d and tot == b*c, (at, d, tot, b*c); W /= (2*d)**.5; W = W.transpose(0, 2, 3, 1); r = lambda M, n: abs(M @ M.conj().T - np.eye(n)/n).max()
    dev = max(r(W.reshape(2*b, -1), 2*b), r(W.transpose(0, 2, 1, 3).reshape(2*c, -1), 2*c), r(W.transpose(0, 3, 1, 2).reshape(2*d, -1), 2*d))
    print('b = %d, E = %d, x = %d: 2 x %d x %d x %d | parts %s, nu %s, b0 %d, honest %d, rest %d, Delta %d = %d + %d + %d, rectangles %d | largest deviation %.1e' % (b, E, x, b, c, d, parts, nu, b0, g, c1, Delta, len(first), len(second), len(third), len(rect), dev), flush=True); return dev
if __name__ == '__main__':
    for a in ' '.join(sys.argv[1:]).split(','): build(*map(int, a.split()))
