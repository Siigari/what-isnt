"""Reconstruct the four rays from locally scrambled states. Requires NumPy."""

import numpy as np
from itertools import combinations

rng = np.random.default_rng(988321)


def normal(shape):
    return rng.normal(size=shape) + 1j * rng.normal(size=shape)


def U(n):
    return np.linalg.qr(normal((n, n)))[0]


def err(x):
    return float(np.linalg.norm(x))


I = np.eye(2)
X = np.array([[0, 1], [1, 0]])
Y = np.array([[0, -1j], [1j, 0]])
Z = np.diag([1, -1])
Q = np.stack([op.reshape(4) for op in (I, 1j * X, 1j * Y, 1j * Z)], axis=1) / np.sqrt(2)


def frame(c):
    if c == 3:
        return np.array([[1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]) / np.sqrt(3)
    if c == 4:
        return np.eye(4)
    return np.hstack((I, U(2)))


def allcuts(psi):
    es = []
    for k in (1, 2):
        for cut in combinations(range(4), k):
            rest = tuple(i for i in range(4) if i not in cut)
            s = np.prod([psi.shape[i] for i in cut])
            A = psi.transpose(cut + rest).reshape(s, -1)
            if A.shape[0] > A.shape[1]:
                A = A.T
            es.append(err(A @ A.conj().T - np.eye(A.shape[0]) / A.shape[0]))
    return max(es)


def reconstruct(psi):
    c = psi.shape[2]
    M = 2 * np.einsum("ab,bcd->cad", Q.conj().T, psi.reshape(4, c, 4))
    assert max(err(m @ n.conj().T - (m @ n.conj().T).T) for m in M for n in M) < 1e-11
    H = max(
        (np.einsum("s,sad->ad", normal(c), M) for _ in range(12)),
        key=lambda h: abs(np.linalg.det(h)),
    )
    # Right change of basis with H real positive after the change.
    val, V = np.linalg.eigh((H @ H.conj().T).real)
    T = np.linalg.solve(H, (V * np.sqrt(val)) @ V.T)
    H = H @ T
    N = M @ T
    B = np.linalg.solve(H, N)
    G = np.einsum("s,sad->ad", normal(c), B).real
    _, O = np.linalg.eigh((G + G.T) / 2)
    E = H @ O
    scales = np.linalg.norm(E, axis=0)
    E = E / scales
    rays = np.diagonal(O.T @ B @ O, axis1=1, axis2=2) * scales
    deviation = max(
        err(E.imag),
        err(E.conj().T @ E - np.eye(4)),
        err(N - np.einsum("ai,si,ji->saj", E, rays, O)),
        err(np.linalg.norm(rays, axis=0) - 1),
        err(rays @ rays.conj().T - 4 * np.eye(c) / c),
    )
    gram = rays.conj().T @ rays
    if c == 3:
        phases = np.linalg.eigh(gram)[1][:, 0]
        phases /= np.abs(phases)
        gram = phases.conj()[:, None] * gram * phases[None, :]
        deviation = max(deviation, err(gram - (4 * np.eye(4) - np.ones((4, 4))) / 3))
    return deviation


worst = 0
for c in (2, 3, 4):
    for _ in range(100):
        E = np.kron(U(2), U(2)) @ Q
        psi = (
            np.einsum("ai,ci,di->acd", E, U(c) @ frame(c), U(4)).reshape(2, 2, c, 4) / 2
        )
        vals = (allcuts(psi), reconstruct(psi))
        # The last 4c-4 columns of the QR basis purify the complement.
        R = np.linalg.qr(psi.reshape(4 * c, 4), mode="complete")[0][:, 4:]
        mirror = R.reshape(2, 2, c, 4 * c - 4) / np.sqrt(4 * c - 4)
        worst = max(worst, *vals, allcuts(mirror))
assert worst < 1e-8
print("300 frame reconstructions and 300 complements passed, max deviation", worst)
