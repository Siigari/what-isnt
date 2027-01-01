"""First certificate for single sizes: double precision with a bound for every rounding error, everything as direct sums over all poles (sizes.py; sizes_ext.py with corrections up to |nu| = 17).
python double.py first last [step]          the numbers come from numbers.npz"""
import sys, time, numpy as np, sizes, sizes_ext
a, b = int(sys.argv[1]), int(sys.argv[2]); step = int(sys.argv[3]) if len(sys.argv) > 3 else 1; D = np.load('numbers.npz'); t0 = time.time(); bad = []; w = 0; n = 0
for m, z in zip(D['m'], D['z']):
    m = int(m)
    if m < a or m > b or (b - m) % step: continue
    S, z = (sizes_ext, z) if z[11:].any() else (sizes, z[:11]); C = S.coeff(m); zz, ok, C, X = S.solve(m, z, C); c = S.certify(m, zz, C, X) if ok else (False, {}); n += 1
    if c[0]: w = max(w, c[1]['contraction'])
    else: bad.append(m)
print('%d..%d: %d sizes, %d proven, not proven %s; worst contraction %.1e, %.0f s' % (a, b, n, n - len(bad), bad, w, time.time() - t0))
