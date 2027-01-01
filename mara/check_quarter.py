"""Numerical checks of the constructions in The quarter under test. Requires NumPy."""

import itertools
import math
import numpy as np
from functools import lru_cache

orders = (1, 1.5, 2, 3, 4, 10, math.inf)


@lru_cache(None)
def z(k, n):
    a, b = 0, 1
    for _ in range(n):
        a, b = b, k * b - a
    return a


def h(p, x):
    if math.isinf(p):
        return min(x, 1 - x)
    return (x ** (1 - p) + (1 - x) ** (1 - p)) ** (-1 / p)


def formulas(k, n, u, v, p):
    a, b = z(k, n - 1) / z(k, n), z(k, n) / z(k, n + 1)
    t = u * z(k, n) / (u * z(k, n) + v * z(k, n + 1))
    r = t * a + (1 - t) * b
    w = t * a / r
    e = (t - w) / (h(p, t) + h(p, w))
    mass = t - e * h(p, t)
    if p == 2:
        assert abs(e - math.sqrt((r - a) * (b - r)) / (r + math.sqrt(a * b))) < 1e-11
    return e, mass


def orthogonal_rest(V):
    return np.linalg.qr(V.T, mode="complete")[0][:, V.shape[0] :]


@lru_cache(None)
def triple(k, n):
    if n == 2:
        return np.eye(k).reshape(k, k, 1) / math.sqrt(k)
    old = triple(k, n - 1)

    v = old.transpose(2, 0, 1).reshape(old.shape[2], -1)
    return orthogonal_rest(v).reshape(k, z(k, n - 1), z(k, n)).transpose(
        0, 2, 1
    ) / math.sqrt(z(k, n))


@lru_cache(None)
def bases(k, n):
    if n == 1:
        return [np.empty((k, 0)) for _ in range(k * k)]
    if n == 2:
        return np.split(np.eye(k * k), k * k, axis=1)
    comps = [orthogonal_rest(b.T) for b in bases(k, n - 2)]
    V = np.hstack(comps)
    lam = k * z(k, n - 1) / z(k, n - 2)
    assert np.allclose(V @ V.T, lam * np.eye(V.shape[0]))
    U = orthogonal_rest(V).T / math.sqrt(1 - 1 / lam)
    return np.split(U, k * k, axis=1)


@lru_cache(None)
def four(k, n):
    c, d = k * z(k, n), k * k * z(k, n - 1)
    X = np.zeros((k, k, c, d), complex)
    for i, P in enumerate(bases(k, n)):
        assert np.allclose(P.T @ P, np.eye(z(k, n - 1)))
        shift, phase = divmod(i, k)
        indices = np.arange(k)
        sl = slice(i * z(k, n - 1), (i + 1) * z(k, n - 1))
        X[indices, (indices + shift) % k, :, sl] = (
            np.exp(2j * np.pi * phase * indices / k)[:, None, None]
            * P
            / math.sqrt(k * d)
        )
    return X


def compose(fn, k, n, u, v, p):
    e, mass = formulas(k, n, u, v, p)
    x, y = fn(k, n), fn(k, n + 1)
    dims = tuple(u * X + v * Y for X, Y in zip(x.shape[-2:], y.shape[-2:]))
    psi = np.zeros(x.shape[:-2] + dims, x.dtype)
    i = j = 0
    for block, count, weight in ((x, u, mass), (y, v, 1 - mass)):
        c, d = block.shape[-2:]
        for _ in range(count):
            psi[..., i : i + c, j : j + d] = block * math.sqrt(weight / count)
            i += c
            j += d
    return psi, e


def cut_errors(state, p):
    assert abs(np.vdot(state, state) - 1) < 1e-11
    # One representative from every complementary pair.
    for flags in itertools.product([0, 1], repeat=state.ndim - 1):
        left = [0] + [i + 1 for i, b in enumerate(flags) if b]
        right = [i for i in range(state.ndim) if i not in left]
        if not right:
            continue
        s = math.prod(state.shape[i] for i in left)
        X = state.transpose(left + right).reshape(s, -1)
        if X.shape[0] > X.shape[1]:
            X = X.T
        diff = np.abs(X.shape[0] * np.linalg.eigvalsh(X @ X.conj().T) - 1)
        yield diff.max() if math.isinf(p) else (diff**p).mean() ** (1 / p)


def check():
    states = cuts = 0
    worst = 0
    for fn, params in [
        (
            triple,
            [
                (2, 2, 1, 1),
                (2, 7, 1, 3),
                (3, 2, 2, 1),
                (3, 4, 1, 1),
                (4, 3, 3, 1),
                (5, 2, 1, 3),
            ],
        ),
        (
            four,
            [
                (2, 2, 1, 1),
                (2, 4, 1, 3),
                (2, 6, 3, 1),
                (3, 2, 1, 1),
                (3, 3, 1, 1),
                (4, 2, 1, 1),
            ],
        ),
    ]:
        for args in params:
            for p in orders:
                state, pred = compose(fn, *args, p)
                err = list(cut_errors(state, p))
                delta = abs(max(err) - pred)
                assert delta < 2e-11, (args, p, err, pred)
                worst = max(worst, delta)
                states += 1
                cuts += len(err)
    print(states, "states,", cuts, "cuts, largest difference", worst)
    count = 0
    for k in range(2, 11):
        for n in range(2, 22):
            assert z(k, n) ** 2 - z(k, n - 1) * z(k, n + 1) == 1
            for u, v in ((1, 1), (1, 3), (3, 1), (2, 5)):
                S = u * z(k, n) + v * z(k, n + 1)
                R = u * z(k, n - 1) + v * z(k, n)
                assert S * z(k, n) - R * z(k, n + 1) == u
                assert R * z(k, n) - S * z(k, n - 1) == v
                count += 1
    print(count, "integer identities checked exactly")
    for n in (10, 100, 1000):
        print("n =", n, "scaled errors, u:v = 1:3")
        print([(p, round(n * n * formulas(2, n, 1, 3, p)[0], 8)) for p in orders])


if __name__ == "__main__":
    check()
