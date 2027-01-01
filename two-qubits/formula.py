"""A formula for rho?  rho(mu) = polynomial in mu on the levels mu = 1/2, -3/2, 5/2, ...  Conditions: sum = 1, (C) m sum rho/(mu+1/2) = e, T_zz = 0, all positive,
(I) and (II): (m^2-s^2) Phi(s) Phi(-s) <= 1 for real s, >= 1 for imaginary s, the same for Psi."""
import sys, numpy as np
def levels(m): return np.array([(-1) ** (c - 1) * (c - .5) for c in range(1, m + 1)])
def margins(rho, m, N=4000):
    """smallest slack: real s: (1 - (m^2-s^2) Phi Phi-) / (s^2/m^2 ...), imaginary s: ((m^2+y) |Phi|^2 - 1)/..., scaled so that small s is judged fairly"""
    mu = levels(m); out = []
    for sh, name in ((.5, 'I'), (-.5, 'II')):
        nu = mu + sh          # Phi(s) = sum rho / (nu - s)
        s = np.concatenate([np.linspace(1e-3, m + 3, N), m + 3 + np.geomspace(.1, 100 * m, 300)]); s = s[np.min(abs(abs(s[:, None]) - abs(nu[None])), 1) > 1e-6]
        a = (rho / (nu[None] - s[:, None])).sum(1); b = (rho / (nu[None] + s[:, None])).sum(1); g = (m * m - s * s) * a * b; q = s * s / (1 + s * s); out.append(((1 - g) / q).min())
        y = np.geomspace(1e-3, 100 * m, 1500); c = (rho / (nu[None] - 1j * y[:, None])).sum(1); g = (m * m + y * y) * abs(c) ** 2 - 1; out.append((g * (1 + y * y / m ** 2) / (y * y / (1 + y * y))).min())
    return out
def fit(m, powers, e, extra=None):
    mu = levels(m); A = [np.ones(m), m / (mu + .5), mu]; rhs = [1, e, mu.sum() / 2]; B = np.array([[(r * (mu / m) ** p).sum() for p in powers] for r in A]); x = np.linalg.lstsq(B, np.array(rhs), rcond=None)[0]; return sum(c * (mu / m) ** p for c, p in zip(x, powers)), x * m
if __name__ == '__main__':
    for powers in ((0, 1, 3), (0, 1, 2), (0, 2, 3), (1, 2, 3), (0, 1, 2, 3), (0, 1, 2, 3, 4)):
        for e in (1, -1):
            ok = []; ms = [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 15, 16, 21, 24, 33, 40, 41, 60, 101, 200]
            for m in ms:
                sg = e * (1 if m % 2 else -1)
                rho, x = fit(m, powers, sg); M = margins(rho, m); ok.append((m, rho.min() > 0 and min(M) > -1e-9, round(rho.min() * m, 3), [round(float(v), 3) for v in M], x.round(3)))
            print('powers', powers, 'sign', e, 'works for m =', [q[0] for q in ok if q[1]]); q = ok[-1]; print('     m = 200:', q[1:])
