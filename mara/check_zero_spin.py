"""Zero-defect spin splittings with a qubit on one side.
Run with Python and NumPy, without -O. All matrices are written explicitly.
"""

import os

for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"
import numpy as np
from math import pi

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def generators(n):
    k = np.arange(1, n, dtype=float)
    plus = np.diag(np.sqrt(k * (n - k)), -1)
    return np.array(
        [
            (plus + plus.T) / 2,
            (plus - plus.T) / (2j),
            np.diag(np.arange(n) - (n - 1) / 2),
        ]
    )


def permuted(n):
    # Rows are the new qubit x partner labels. Columns are the original copy and level.
    if n % 2:
        dst = [
            ((i + t) % 2) * n + (i if t == 0 else n - 1 - i)
            for t in range(2)
            for i in range(n)
        ]
    else:
        dst = [(i % 2) * (n // 2) + min(i, n - 1 - i) for i in range(n)]
    assert sorted(dst) == list(range(len(dst)))
    ops = np.kron(np.eye(2 if n % 2 else 1), generators(n))
    inverse = np.argsort(dst)
    return ops[:, inverse, :][:, :, inverse]


def rotations(h):
    assert h >= 4
    # unit quaternion tight frame, including the even h=4 case
    if h == 4:
        q = np.eye(4)
    else:
        t = 2 * pi * np.arange(h) / h
        q = np.stack(
            [np.cos(t), np.sin(t), np.cos(2 * t), np.sin(2 * t)], axis=1
        ) / np.sqrt(2)
    assert np.linalg.norm(q.T @ q - h / 4 * np.eye(4)) < 1e-10
    w = q[:, 0]
    a = q[:, 1:]
    skew = np.zeros((h, 3, 3))
    for i in range(3):
        skew[:, (i + 2) % 3, (i + 1) % 3] = a[:, i]
        skew[:, (i + 1) % 3, (i + 2) % 3] = -a[:, i]
    R = (
        (2 * w * w - 1)[:, None, None] * np.eye(3)
        + 2 * a[:, :, None] * a[:, None, :]
        + 2 * w[:, None, None] * skew
    )
    assert np.allclose(R @ R.transpose(0, 2, 1), np.eye(3))
    assert np.allclose(np.linalg.det(R), 1)
    assert np.linalg.norm(R.sum(axis=0)) < 1e-10
    return R


def make(n, m):
    base = permuted(n)
    if n % 2:
        assert m % 2 == 0
        rot = np.broadcast_to(np.eye(3), (m // 2, 3, 3))
    else:
        rot = rotations(m)
    c = n * m // 2
    J = np.zeros((3, 2, c, 2, c), complex)
    k = base.shape[-1] // 2
    for t, r in enumerate(rot):
        sl = slice(k * t, k * (t + 1))
        J[:, :, sl, :, sl] = np.einsum("ab,bij->aij", r, base).reshape(3, 2, k, 2, k)
    return J


def check(n, m):
    J = make(n, m)
    b = J.trace(axis1=1, axis2=3)
    c = J.trace(axis1=2, axis2=4)
    d = np.vdot(b, b).real + np.vdot(c, c).real
    X, Y, Z = J.reshape(3, n * m, n * m)
    assert np.linalg.norm(X @ Y - Y @ X - 1j * Z) < 1e-9
    assert (
        np.linalg.norm(X @ X + Y @ Y + Z @ Z - (n * n - 1) / 4 * np.eye(n * m)) < 1e-9
    )
    assert d < 1e-19
    return d


results = [
    check(n, m)
    for n in range(2, 27)
    for m in (range(4, 11) if n % 2 == 0 else (2, 4, 6, 8, 10))
]
print(len(results), "splittings checked, largest numerical D", max(results))
