"""From the family to a real state:  python state5.py m [dense]
Newton in (p1, p2) until both full sums are 0; phases of the vector u from the roots; then the conditions are checked directly on the vector (no closed forms):
|P| = |Q| at all zeros of F, 2 u^T B+ u = z_1/rho_1, 2 u^T B- u = Q(-1/2)/F(-1/2), sum rho = 1, 2<u|M|u> = tr M;  dense: the 2m x 2m splitting itself and all traces of J."""
import sys, time, numpy as np; from family import FAMILY; import cf; from cf import case, centres; from fam import complete
m = int(sys.argv[1]); par = m % 2; e = 1. / m; phi = np.array(FAMILY[par]) / 1000.; t0 = time.time(); PI = np.pi
def allroots(z):
    out = {}
    for s in ('I', 'II'):
        cs = case(par, s); c = centres(cs, e); k = min(12, len(c)); a, st = cf.roots(cs, z, e, c[:k], t0=c[:k] + .05 + .15j); x = c[k:] + 0j
        for _ in range(9): x = c[k:] + 2 / PI * np.arctan(cf.kappa(cs, z, x, e))
        out[s] = np.concatenate([a, x])
    return out
def F(p): z = complete(par, phi[0] + p[0] * phi[1] + p[1] * phi[2], e); r = allroots(z); a, b = cf.theta(r['I']), cf.theta(r['II']); return np.array([2 * a[0] - a.sum(), b.sum() - PI]), z, r
p = np.zeros(2)
for it in range(12):
    f, z, r = F(p)
    if abs(f).max() < 2e-14: break
    h = 1e-4; J = np.stack([(F(p + d)[0] - F(p - d)[0]) / (2 * h) for d in (np.array([h, 0]), np.array([0, h]))], 1); p = p - np.linalg.solve(J, f)
xi = np.arange(m, -m, -2.); nu = xi if par else 1 - xi; y = (1 + xi * e) * (z[0] - z[1] * xi * xi * e * e) + z[2] * nu / (nu * nu - 16)
for v, d in zip(cf.LOC, z[3:]): y[nu == v] += d
mu = nu - .5; want = np.array([(-1) ** c * (c + .5) for c in range(m)]); order = np.argsort(np.abs(mu)); mu, rho = mu[order], y[order] / m; assert np.allclose(mu, want) and rho.min() > 0
x1 = r['I'] ** 2; x1 = np.where(np.arange(len(x1)) == 0, x1, x1.conj()); x2 = r['II'] ** 2; kI = np.arange(1, m, 2); kII = np.arange(2, m, 2)
ang = lambda T, x: np.angle(T - x).sum(); zI = np.array([ang(k * k, x1) + PI * (kI < k).sum() for k in kI]); zII = np.array([ang(k * k, x2) + PI * ((kII < k).sum() + 1) for k in kII]); an = np.zeros(m); an[0] = ang(0., x2) / 2; ph = np.zeros(m); ph[kI] = zI; ph[kII] = zII
for k in range(1, m): an[k] = ph[k] - an[k - 1]
u = np.sqrt(rho) * np.exp(1j * an); w = np.sqrt(m * m - np.arange(1., m) ** 2); Bp = np.zeros(m, complex); Bm = np.zeros(m, complex)          # B+- u : levels k, k+1 joined, k odd: B+, k even: B-, and B-_11 = m
for k in range(1, m):
    B = Bp if k % 2 else Bm; B[k - 1] += w[k - 1] * u[k]; B[k] += w[k - 1] * u[k - 1]
Bm[0] += m * u[0]; s = np.sort(mu); lo, hi = s[:-1].copy(), s[1:].copy()
for _ in range(70):
    c = (lo + hi) / 2; v = np.concatenate([(rho / (mu - q[:, None])).sum(1) for q in np.array_split(c, 1 + m // 500)]); up = v < 0; lo = np.where(up, c, lo); hi = np.where(up, hi, c)
lam = (lo + hi) / 2; f = lambda b, q: np.concatenate([((b * u) / (mu - a[:, None])).sum(1) for a in np.array_split(np.atleast_1d(q), 1 + len(np.atleast_1d(q)) // 500)]); P, Q = f(Bp, lam), f(Bm, lam); pp, qq = u @ Bp, u @ Bm
X1 = 2 * pp - w[0] * u[0] * u[1] / rho[0]; X2 = 2 * qq - f(Bm, -.5)[0] / (rho / (mu + .5)).sum()
print('m %d: p = (%.10f, %.10f) sums %.0e %.0e | sum rho - 1 %.0e, 2<M> - tr M %.0e | max ||P|-1| %.1e, max ||Q|-1| %.1e | tr_C J+: %.1e, %.1e (size %.0f, %.0f)  %.0f s' % (m, *p, *abs(f if False else F(p)[0]), abs(rho.sum() - 1), abs(2 * (rho * mu).sum() - mu.sum()), abs(abs(P) - 1).max(), abs(abs(Q) - 1).max(), abs(X1), abs(X2), abs(2 * pp), abs(2 * qq), time.time() - t0), flush=True)
if len(sys.argv) > 2:
    sys.path.insert(0, '../two-qubits'); from build import splitting; from kernel import spin
    BP = np.zeros((m, m)); BM = np.zeros((m, m)); BM[0, 0] = m
    for k in range(1, m): B = BP if k % 2 else BM; B[k - 1, k] = B[k, k - 1] = w[k - 1]
    PR = np.eye(m) - np.outer(u, u.conj()); ev, V = np.linalg.eigh(PR @ np.diag(mu) @ PR + 1e6 * np.outer(u, u.conj())); V = V[:, :m - 1]; a, b = (u @ BP) @ V, (u @ BM) @ V; U = splitting(m, u, V, a, b); JJ = [U.conj().T @ X @ U for X in spin(2 * m)]; print('   the splitting itself: U unitary %.0e, tr_B J %.1e, tr_C J %.1e' % (abs(U.conj().T @ U - np.eye(2 * m)).max(), max(abs(X[:m, :m] + X[m:, m:]).max() for X in JJ), max(abs(np.einsum('ajbj->ab', X.reshape(2, m, 2, m))).max() for X in JJ)), '%.0f s' % (time.time() - t0), flush=True)
