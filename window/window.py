# The whole window. P = projector of rank R on (2 answers) x (S answers), X = what the S side sees, mean r = R/S, u^2 = variance of X.
# Claim: least(r) <= u <= most(r), both half circles, and every point between really happens with the small one even too. Proof in PROOF.md, here the checks.
import numpy as np
rng = np.random.default_rng(5)
def near(r):
    m = r < 1; q = 2 - r if m else r
    if q < 1 + 1e-12: return 1, 1
    N = max(1, int(np.floor(1 / (q - 1) + 1e-9))); a, b = 1 + 1 / (N + 1), 1 + 1 / N
    return (2 - b, 2 - a) if m else (a, b)
low2 = lambda r: max(0, (r - near(r)[0]) * (near(r)[1] - r)); top2 = lambda r: r * (2 - r)
see = lambda P, S: np.einsum('iaib->ab', P.reshape(2, S, 2, S)); small = lambda P, S: np.einsum('iaja->ij', P.reshape(2, S, 2, S)); un2 = lambda P, S: float((np.linalg.eigvalsh(see(P, S)) ** 2).mean() - (np.trace(P).real / S) ** 2)
worst = 9; n = 0
for _ in range(30000):
    S = int(rng.integers(1, 9)); R = int(rng.integers(1, 2 * S + 1)); w = np.exp(rng.normal(size=(2 * S, 1)) * rng.uniform(0, 4)); Q = np.linalg.qr(w * (rng.normal(size=(2 * S, R)) + 1j * rng.normal(size=(2 * S, R))))[0]; v = un2(Q @ Q.conj().T, S); worst = min(worst, v - low2(R / S), top2(R / S) - v); n += 1
print(n, 'random knots, closest to the edge (below 0 would be outside):', worst)
# the chain of the proof: (2-x) F(N-1,k)(1/(2-x)) = c F(N,k-1)(x) with c > 0
q = lambda N, x: 2 - x if N == 1 else (x - (N + 1) / N) * (x - N / (N - 1)); F = lambda N, k, x: q(N, x) / (k * x - (k - 1))
bad = 0
for N in range(2, 14):
    for k in range(1, 14):
        x = np.linspace(max(0, (k - 2) / (k - 1) if k > 1 else 0) + .013, 1.987, 400); c = ((2 - x) * F(N - 1, k, 1 / (2 - x))) / F(N, k - 1, x); bad += not (np.ptp(c) < 1e-6 * abs(c).max() and c.min() > 0)
print('chain links that fail:', bad)
# a road from the bottom edge to the top edge with the small one even all the way
def spin(N):
    j = (N - 1) / 2; m = j - np.arange(N); up = np.diag(np.sqrt(j * (j + 1) - m[1:] * (m[1:] + 1)), 1); return (up + up.T) / 2, (up - up.T) / 2j, np.diag(m)
def flip(N):                              # e^{-i pi Jy}, real: time turned around for a spin
    w, v = np.linalg.eigh(spin(N)[1]); return (v * np.exp(-1j * np.pi * w)) @ v.conj().T
pau = [2 * s for s in spin(2)]
def road(S, R):
    d = R - S; N = -(-S // d); parts = [(N, S - (N - 1) * d), (N - 1, N * d - S)]; D = 4 * S; P = np.zeros((2, D, 2, D), complex); U = np.zeros((D, D), complex); o = 0
    for M, m in parts:
        m *= 4
        if M == 0 or m == 0: continue
        T = (sum(np.kron(a, b) for a, b in zip(pau, spin(M))) + (M + 1) / 2 * np.eye(2 * M)) / M; e = M * m; P[:, o:o + e, :, o:o + e] = np.einsum('iajb,mn->iamjbn', T.reshape(2, M, 2, M), np.eye(m)).reshape(2, e, 2, e); U[o:o + e, o:o + e] = np.kron(flip(M), np.kron(np.array([[0, 1], [-1, 0]]), np.eye(m // 2)) if M % 2 else np.eye(m)); o += e
    P = P.reshape(2 * D, 2 * D); assert abs(P @ P - P).max() < 1e-9 and abs(U @ U.conj() + np.eye(D)).max() < 1e-9; J = np.kron(flip(2), U); assert abs(J @ P.conj() @ J.conj().T - P).max() < 1e-9
    B = rng.normal(size=(D, 1 * D)) + 1j * rng.normal(size=(D, D)); h = B[:, :R] ; h = np.linalg.qr(np.hstack([h, U @ h.conj()]))[0]; Z = h @ h.conj().T; top = np.kron(np.eye(2), Z)       # the top edge: answers 0 or 2 only, 2R of them
    B = rng.normal(size=(2 * D, 2 * D)) + 1j * rng.normal(size=(2 * D, 2 * D)); B = B + J @ B.conj(); G = (B.conj().T @ B).real; w, v = np.linalg.eigh(G); W = B @ (v / np.sqrt(w)) @ v.T
    fr = lambda P: np.linalg.eigh((W.conj().T @ P @ W).real)[1][:, -4 * R:]; A, C = fr(P), fr(top); a, _, b = np.linalg.svd(C.T @ A); C = C @ a @ b; us, ev = [], 0
    for t in np.linspace(0, 1, 60): Q = W @ np.linalg.qr((1 - t) * A + t * C)[0]; X = Q @ Q.conj().T; us.append(un2(X, D)); ev = max(ev, abs(small(X, D) - 2 * R * np.eye(2)).max())
    return us, ev
for S, R in ((4, 7), (3, 4), (5, 7), (7, 9), (2, 3)):
    us, ev = road(S, R); print(f'{R}:{S} road from {us[0]:.9f} (edge {low2(R / S):.9f}) to {us[-1]:.9f} (edge {top2(R / S):.9f}), biggest step {np.abs(np.diff(us)).max():.3f}, small one uneven by at most {ev:.1e}')
