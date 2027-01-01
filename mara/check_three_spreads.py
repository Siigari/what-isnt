"""Numerical checks for Lucy and Dave. Run with Python 3 and NumPy."""

from math import sqrt, log
import numpy as np


def curve(t, H, flat=None):
    a, b, c = (1 if flat == name else t for name in "ABC")
    return (
        2 * b / (2 * b + 3)
        - 1 / (1 + 2 * a)
        - H * (4 - 3 * c) / (4 * H + (11 * H - 2) * c)
    )


def root(H, flat=None):
    lo, hi = 1.0, 4 / 3
    assert curve(lo, H, flat) < 0 < curve(hi, H, flat)
    for _ in range(60):
        mid = (lo + hi) / 2
        if curve(mid, H, flat) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def make(L, flat=None):
    H = L**2
    t = root(H, flat)
    a, b, c = (1 if flat == name else t for name in "ABC")
    low = 1 / (4 * H + (11 * H - 2) * c)
    high = c * low
    p = (5 * H - 1 / ((1 + 2 * a) * high)) / 2
    assert 0 < p < 1
    # Rows and columns are indexed by a base label and a shared L-level label.
    F = np.zeros((2, 3, 5))
    F[0, 1, 2] = F[1, 2, 4] = sqrt(2 / 3)
    F[0, 2, 3] = F[1, 1, 3] = sqrt(1 / 3)
    F *= sqrt(1 - p)
    F[0, 0, 0] = F[1, 0, 1] = sqrt(p)
    K = np.array([np.kron(f, np.eye(L) / sqrt(L)).ravel() for f in F]).T
    assert np.allclose(K.T @ K, np.eye(2))
    # Z is the coordinate sector A outside W, B inside V.
    z = np.zeros((3 * L, 5 * L), dtype=bool)
    z[L:, : 2 * L] = True
    z = z.ravel()
    assert np.linalg.norm(K[z]) == 0
    # Purify the two weighted subspaces directly.
    psi = np.zeros((15 * H, 15 * H - 2))
    psi[z, : 4 * H] = sqrt(low) * np.eye(4 * H)
    psi[~z, 4 * H :] = sqrt(high) * np.linalg.qr(K[~z], mode="complete")[0][:, 2:]
    return psi.reshape(3 * L, 5 * L, 15 * H - 2), (a, b, c), p


def check(L, flat=None):
    psi, targets, p = make(L, flat)
    assert abs(np.vdot(psi, psi) - 1) < 2e-13
    ratios = []
    for axis, d in enumerate(psi.shape):
        mat = np.moveaxis(psi, axis, 0).reshape(d, -1)
        eigs = np.linalg.eigvalsh(mat @ mat.T)
        ratios.append(eigs[-1] / eigs[0])
    err = max(abs(a - b) for a, b in zip(targets, ratios))
    assert err < 2e-12
    return ratios, p, err


if __name__ == "__main__":
    worst = 0
    for L in range(1, 7):
        for flat in (None, "A", "B", "C"):
            ratios, p, err = check(L, flat)
            worst = max(worst, err)
            if L == 1:
                print("flat", flat, "ratios", ratios, "p", p)
        t = root(L * L)
        assert (
            abs(
                (28 * L * L - 4) * t**3
                + 12 * L * L * t**2
                + (3 - 28 * L * L) * t
                - 12 * L * L
            )
            < 1e-10
        )
        print("L", L, "max log spread", log(t), "scaled", L * L * log(t))
    print("24 states / 72 marginal ratios. Largest absolute error", worst)
