# one small code: find it, look at the rank of its equations, prove it with integers (exact_cert.py's argument, finer grid)
import sys, os, time, numpy as np; os.chdir(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'seeds')); sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'knots'))
from lm import Knot; import exact_cert as X
def run(t):
    D = (2,) + t; f = 'z-%s.npy' % '-'.join(map(str, D)); K = Knot(D); t0 = time.time(); n = 0
    if os.path.exists(f): z = np.load(f)
    else:
        rng = np.random.default_rng(sum(t) * 1000 + t[0]); z = None
        while time.time() - t0 < 900:
            w = rng.normal(size=D) + 1j * rng.normal(size=D); w /= np.linalg.norm(w); w, e = K.solve(w, tmax=300); n += 1
            if e < 1e-22: z = w; break
        if z is None: print(*D, 'NOT FOUND in %d tries' % n, flush=True); return
        np.save(f, z)
    t1 = time.time(); z, _ = K.solve(z / np.linalg.norm(z), steps=8, tol=1e-32); Rr, Ri = X.rows((z.real * 2 ** 24).astype(np.int64), (z.imag * 2 ** 24).astype(np.int64), D); J = np.concatenate([Rr, Ri], 1) / 2 ** 23; J = np.vstack([J, 2 * np.concatenate([z.real.ravel(), z.imag.ravel()])[None]]); s = np.linalg.eigvalsh(J @ J.T) ** .5 if True else 0; low = float(s[0]); de = int((s < 1e-5 * s[-1]).sum())
    if de: print(*D, 'found after %d, %.0f s, DEPENDENT: %d of %d equations, next %.1e' % (n, t1 - t0, de, len(s), s[de]), flush=True); return
    for q in ((27, 31), (30, 33)):
        ok, M, N, f_, e, b, k = X.certify(D, *q)
        if ok: break
    print(*D, 'PROVEN' if ok else 'not decided', 'tries %d, %.0f s + %.0f s' % (n, t1 - t0, time.time() - t1), 'conditions', M, 'unknowns', N, 'smallest singular value %.1e' % low, 'contraction %.1e' % k, flush=True)
if __name__ == '__main__': [run(tuple(int(v) for v in a.split(','))) for a in sys.argv[1:]]
