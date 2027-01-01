"""The lemma for any weights: w_1, ..., w_n in [0,1] with sum 2f, f even or f >= 5.
There are vectors u_r in C^2 x C^f with |u_r|^2 = w_r, each maximally mixed on C^2, and sum |u_r><u_r| = 1.

    python frames.py 300          300 random lists of weights, f = 2, 4, 5, 6, 7, 8, 9, 11, also with zeros, ones and tiny numbers

f even: a real matrix with orthonormal columns and squared row lengths w (Horn), its rows read as quaternion vectors.
f odd >= 5: C^f = C^3 + C^(f-3).  C^2 x C^3 is the sum of three planes V_j = span(|0>e_j, |1>e_(j+1)); the real span of
p = (|0>e_j + |1>e_(j+1))/sqrt2 and q = i(|0>e_j - |1>e_(j+1))/sqrt2 has only maximally mixed vectors.  See lemma.pdf.
"""
import sys
import numpy as np


def schur_horn(nu, w):
    """real len(w) x len(nu) matrix T with orthonormal columns and sum_c T[r,c]^2 nu[c] = w[r]; needs w majorized by nu"""
    nu, w = np.asarray(nu, float), np.asarray(w, float); n, m = len(w), len(nu)
    if m > n: assert (np.sort(nu)[:m-n] < 1e-12).all() and False, "more eigenvalues than rows"
    order = np.argsort(-w, kind="stable"); goal = w[order]; col = np.argsort(-nu, kind="stable")
    T = np.zeros((n, m)); T[np.arange(m), col] = 1; x = np.concatenate([nu[col], np.zeros(n-m)])
    for _ in range(3*n+5):
        hi = np.nonzero(x > goal+1e-14)[0]
        if not len(hi): break
        i = hi[-1]; lo = np.nonzero((x < goal-1e-15) & (np.arange(n) > i))[0]
        if not len(lo): break
        j = lo[0]; t = x[i]-min(x[i]-goal[i], goal[j]-x[j])     # new diagonal entry in place i; the one in place j follows
        z = (T[i]*nu) @ T[j]; a, b = x[i], x[j]                  # c^2 a + s^2 b + 2 c s z = t
        A, B, C = b-t, 2*z, a-t; disc = max(B*B-4*A*C, 0.)**.5
        r = -C/B if abs(A) < 1e-300 else min(((-B+disc)/(2*A), (-B-disc)/(2*A)), key=abs)
        c = 1/np.hypot(1, r); s = r*c; T[i], T[j] = c*T[i]+s*T[j], -s*T[i]+c*T[j]
        x[i], x[j] = (T[i]**2) @ nu, (T[j]**2) @ nu
    out = np.empty_like(T); out[order] = T; return out


h = 2**-.5
# real coordinates (x0, x1, x2, x3) -> C^2 x C^2; every real vector is a multiple of a unitary matrix, so maximally mixed
QUAT = np.array([[[h, 0], [0, h]], [[1j*h, 0], [0, -1j*h]], [[0, 1j*h], [1j*h, 0]], [[0, h], [-h, 0]]])


def quaternion_rows(T):
    """rows of a real n x 4k matrix -> vectors in C^2 x C^(2k)"""
    n, m = T.shape; assert m % 4 == 0
    return np.einsum("rkx,xai->raki", T.reshape(n, m//4, 4), QUAT).reshape(n, 2, m//2)


def groups(w):
    """three disjoint groups of places with sums 2 + beta, 0 <= beta < 1, cut off one after the other; and the rest"""
    out, now, s = [], [], 0.
    for r, v in enumerate(w):
        if len(out) == 3: break
        now.append(r); s += v
        if s >= 2-1e-12: out.append((now, max(s-2, 0.))); now, s = [], 0.
    used = {r for g, _ in out for r in g}; return out, [r for r in range(len(w)) if r not in used]


def frame(w):
    """array u[r, a, i], r = place, a = qubit, i = level of C^f"""
    w = np.asarray(w, float); f = int(round(w.sum()/2)); assert abs(w.sum()-2*f) < 1e-9 and (w > -1e-12).all() and (w < 1+1e-12).all()
    w = np.clip(w, 0, 1); n = len(w)
    if f % 2 == 0: return quaternion_rows(schur_horn(np.ones(2*f), w)) if f else np.zeros((n, 2, 0))
    assert f >= 5, "f = 1 is impossible, f = 3 is not covered"
    K, rest = groups(w); assert len(K) == 3
    H = quaternion_rows(schur_horn(np.ones(2*(f-3)), np.concatenate([[b for _, b in K], w[rest]])))      # places: the three betas, then the rest
    u = np.zeros((n, 2, f), complex); u[rest, :, 3:] = H[3:]
    for j, (g, beta) in enumerate(K):
        p = np.zeros((2, f), complex); q = p.copy(); p[0, j] = p[1, (j+1) % 3] = h; q[0, j] = 1j*h; q[1, (j+1) % 3] = -1j*h
        if len(g) == 2: T = np.concatenate([schur_horn([1, 1], w[g]), np.zeros((2, 1))], 1)              # beta = 0
        else: T = schur_horn([1, 1, beta], w[g])
        z = np.zeros((2, f), complex); z[:, 3:] = H[j]
        for r, t in zip(g, T): u[r] = t[0]*p+t[1]*q+t[2]*z
        if len(g) == 2: assert beta < 1e-9
    return u


def errors(w, u):
    """largest errors: lengths, maximally mixed on the qubit, sum of the projectors"""
    n, _, f = u.shape; rho = np.einsum("rai,rbi->rab", u, u.conj()); S = np.einsum("rai,rbj->aibj", u, u.conj()).reshape(2*f, 2*f)
    return max(abs(np.einsum("raa->r", rho).real-np.asarray(w, float)).max(), abs(rho-np.einsum("raa->r", rho)[:, None, None]*np.eye(2)/2).max(), abs(S-np.eye(2*f)).max() if f else 0)


def random_weights(f, n, rng, kind):
    """n numbers in [0,1] with sum 2f"""
    for _ in range(10000):
        if kind == 0: w = rng.random(n)
        elif kind == 1: w = rng.random(n)**6
        elif kind == 2: w = 1-rng.random(n)**5
        else: w = np.where(rng.random(n) < .4, 1., rng.random(n)*(rng.random(n) < .7))
        for _ in range(200):                                    # move to the sum 2f inside the cube
            gap = 2*f-w.sum()
            if abs(gap) < 1e-13: break
            room = (1-w) if gap > 0 else w
            if room.sum() < abs(gap): break
            w = w+room*gap/room.sum()
        if abs(w.sum()-2*f) < 1e-11 and w.min() >= 0 and w.max() <= 1: return w
    raise RuntimeError


if __name__ == "__main__":
    rng = np.random.default_rng(1); N = int(sys.argv[1]) if len(sys.argv) > 1 else 300; worst = {}
    for k in range(N):
        f = int(rng.choice([2, 4, 5, 6, 7, 8, 9, 11])); n = int(rng.integers(2*f, 5*f+4)) if k % 3 else 2*f+int(rng.integers(0, 3))
        w = random_weights(f, n, rng, k % 4); e = errors(w, frame(w)); worst[f] = max(worst.get(f, 0), e); assert e < 1e-7, (f, n, e)
    print(N, "lists of weights; largest error for each f:", {f: "%.0e" % worst[f] for f in sorted(worst)})
