"""The zones outside 0 < T < m^2 (and T near 1 for even m): the elementary inequalities of the proof, evaluated for m = 3..3000 with floats, smallest slack printed; then the simple bounds for m >= 41."""
import numpy as np
def data(m):
    a = np.arange(2 if m % 2 else 1, m, 2).astype(float); M = m * (m + 2.)
    if m % 2: N = 16. * (m - 1) * m * (m + 1) * (m + 3); A = 3 * (7 * M - 16) / N; B = 15 / N; K = 0
    else: N = 16. * m * m * (m + 1) * (m + 2) * (m - 2) * (m + 4); A = 3 * (7 * M + 4) * (M - 4) / N; B = 15 * (M + 4) / N; K = (A + B * M) / (m + 1)
    g = lambda v: A - B * v * v - K * (v == 0); up = (m - a) * (m + a + 1) * g(a + 1); dn = (m + a) * (m - a + 1) * g(a - 1); return a, up + dn, a * (up - dn), A, B, K
rows = {}
def put(name, m, v):
    if name not in rows or v < rows[name][0]: rows[name] = (v, m)
def signs(d): s = np.sign(d); s = s[s != 0]; return len(s) == 0 or (s[0] > 0 and (np.diff(s) != 0).sum() <= 1)
for m in range(3, 3001):
    a, G, H, A, B, K = data(m); Gam = (3 * m + 2) / 4; hh = -H
    if m % 2:
        D = 21 / 16 * G - hh / 2; put('odd  T<0: sum of D_a', m, D.sum()); put('odd  T<0: one change of sign (1 = yes)', m, float(signs(D)))
        st = (hh * m * m / (m * m - a * a)).sum(); put('odd  T>m^2: Gamma^2 - 2 S* - S*^2/m^2, over m^2', m, (Gam ** 2 - 2 * st - st * st / m / m) / m / m)
    elif m >= 4:
        G1, H1 = G[0], H[0]; D = 2 * G1 * G[1:] - hh[1:]; put('even T<0: sum of D_a', m, D.sum()); put('even T<0: one change of sign (1 = yes)', m, float(signs(D)))
        put('even 0<T<1: G1^2 - 2 H1 - H1^2', m, G1 ** 2 - 2 * H1 - H1 ** 2); X = (G[1:] / (a[1:] ** 2 - 2)).sum(); Z = (hh[1:] / (a[1:] ** 2 - 2)).sum(); put('even 1<T<2: G1 - H1 - X(2) - Z(2)', m, G1 - H1 - X - Z)
        st = (hh[1:] * m * m / (m * m - a[1:] ** 2)).sum(); put('even T>m^2: Gamma^2 - 2 S* - S*^2/m^2, over m^2', m, (Gam ** 2 - 2 * st - st * st / m / m) / m / m); put('even H1 > 0', m, H1)
for k, (v, m) in sorted(rows.items()): print('%-52s smallest %.5f at m = %d' % (k, v, m))
for m in (4, 6, 8, 40, 42, 3000): a, G, H, *_ = data(m); print('m', m, 'G1 %.4f H1 %.5f (m H1 %.4f)' % (G[0], H[0], m * H[0]))
