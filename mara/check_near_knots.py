"""Numerical checks of the explicit constructions in Near-perfect-knots.md.
Python 3.9+ and NumPy. Run without -O. No other inputs.
"""

import os

for name in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"
from functools import lru_cache
from math import sqrt
import numpy as np

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


@lru_cache(None)
def frames(n):
    """Four orthonormal frames of n-1 columns in 2n dimensions."""
    if n == 1:
        pieces = (np.zeros((2, 0)),) * 4
    elif n == 2:
        pieces = tuple(np.hsplit(np.eye(4), 4))
    else:
        m = n - 2
        prev = frames(m)
        pieces0 = [np.linalg.qr(p, mode="complete")[0][:, m - 1 :] for p in prev]
        lam = 2 + 2 / m
        V = np.hstack(pieces0) / sqrt(lam)
        U = np.linalg.qr(V.T, mode="complete")[0][:, 2 * m :].T
        pieces = tuple(np.hsplit(U / sqrt(1 - 1 / lam), 4))
    f = np.hstack(pieces)
    for p in pieces:
        assert p.shape == (2 * n, n - 1)
        assert np.linalg.norm(p.T @ p - np.eye(n - 1)) < 1e-10
    assert np.linalg.norm(f @ f.T - (2 - 2 / n) * np.eye(2 * n)) < 1e-10
    return pieces


BELL = np.array(
    [[1, 0, 0, 1], [1, 0, 0, -1], [0, 1, 1, 0], [0, 1, -1, 0]], float
).reshape(4, 2, 2) / sqrt(2)


def block(n):
    f = np.stack(frames(n))
    return np.einsum("xab,xck->abcxk", BELL, f).reshape(
        2, 2, 2 * n, 4 * (n - 1)
    ) / sqrt(4 * (n - 1))


def parameters(n, u, v):
    a, b = 1 - 1 / n, 1 - 1 / (n + 1)
    t = u * n / (u * n + v * (n + 1))
    r = t * a + (1 - t) * b
    p = t * sqrt(a) / (t * sqrt(a) + (1 - t) * sqrt(b))
    gap = sqrt((r - a) * (b - r)) / (r + sqrt(a * b))
    return a, b, t, r, p, gap


def state(n, u=1, v=1):
    a, b, t, r, p, gap = parameters(n, u, v)
    c = 2 * (u * n + v * (n + 1))
    d = 4 * (u * (n - 1) + v * n)
    psi = np.zeros((2, 2, c, d))
    i = j = 0
    for m, copies, mass in ((n, u, p), (n + 1, v, 1 - p)):
        z = block(m) * sqrt(mass / copies)
        for _ in range(copies):
            h, w = z.shape[2:]
            psi[:, :, i : i + h, j : j + w] = z
            i += h
            j += w
    assert (i, j) == (c, d) and abs(np.linalg.norm(psi) - 1) < 1e-10
    return psi, gap


def defects(psi):
    out = {}
    for name in ("A", "B", "C", "D", "AB", "AC", "BC"):
        axes = tuple("ABCD".index(x) for x in name)
        other = tuple(i for i in range(4) if i not in axes)
        k = int(np.prod([psi.shape[i] for i in axes]))
        mat = psi.transpose(axes + other).reshape(k, -1)
        assert mat.shape[0] <= mat.shape[1]
        rho = mat @ mat.conj().T
        out[name] = np.linalg.norm(k * rho - np.eye(k)) / sqrt(k)
    return out


def test(n, u=1, v=1):
    psi, gap = state(n, u, v)
    errors = defects(psi)
    for name, value in errors.items():
        expected = 0 if name in ("A", "B", "AB") else gap
        assert abs(value - expected) < 1e-11, (n, u, v, name, value, expected)
    print(psi.shape, "max error %.12g" % max(errors.values()), "predicted %.12g" % gap)


if __name__ == "__main__":
    for n in range(2, 31):
        test(n)
    for n, u, v in ((2, 1, 3), (3, 2, 1), (5, 3, 2), (8, 2, 3), (11, 4, 1)):
        test(n, u, v)
    # Check arithmetic of the all-ratios scaling corollary as well.
    count = 0
    for c in range(2, 101):
        for d in range(c, 2 * c):
            h = 2 * c - d
            if 2 * c % h == 0:
                continue
            n = 2 * c // h
            u = (n + 1) * h - 2 * c
            v = 2 * c - n * h
            assert u > 0 and v > 0
            assert 2 * (u * n + v * (n + 1)) == 4 * c
            assert 4 * (u * (n - 1) + v * n) == 4 * d
            count += 1
    print("34 four-party states checked on all seven cuts.")
    print(count, "non-endpoint scaling identities checked.")
