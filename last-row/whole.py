"""The proof for all sizes m >= 5000 (one parity):  python whole.py par threads d [seconds] [faces | cell | cell:k/n]
Square |p1|, |p2| <= 1, cut into (2d)^2 cells; a failing cell is cut into four.   Every cell: rig.cell (five numbers, y > 0, first J roots, far gaps).
Faces: p1 = -1: F1 < 0;  p1 = +1: F1 > S_I;  p2 = -1: F2 < -S_II;  p2 = +1: F2 > 0.   (F1, F2: sums over the first J roots.)   Poincare-Miranda gives a point with both full sums 0."""
import sys, time, os
os.environ['OPENBLAS_NUM_THREADS'] = '1'
from multiprocessing import Pool
def idle():
    if os.name != 'nt': return
    import ctypes; k = ctypes.WinDLL('kernel32'); k.GetCurrentProcess.restype = ctypes.c_void_p; k.SetPriorityClass.argtypes = [ctypes.c_void_p, ctypes.c_uint32]; k.SetPriorityClass(k.GetCurrentProcess(), 0x40)
def work(a):
    import rig; from ball import arb, hull
    kind, par, n1, n2, d = a          # cell = [n1, n1+1]/d x [n2, n2+1]/d  or an interval of a face
    t = time.time(); I = lambda n: hull(arb(n) / d, arb(n + 1) / d)
    if kind == 'cell':
        o = rig.cell(par, I(n1), I(n2)); ok = not isinstance(o, str); return a, ok, (float(o['im']), [(float(v.lower()), float(v.upper())) for v in o['box'][:2] + o['box'][3:6]]) if ok else o, time.time() - t
    P = {'p1-': (arb(-1), I(n1)), 'p1+': (arb(1), I(n1)), 'p2-': (I(n1), arb(-1)), 'p2+': (I(n1), arb(1))}[kind]; es = [hull(rig.E0 * k / 4, rig.E0 * (k + 1) / 4) for k in range(4)]; o = rig.cell(par, *P, es=es, tail=False)
    if isinstance(o, str): return a, False, o, time.time() - t
    if kind in ('p1+', 'p2-'):
        side = 'I' if kind == 'p1+' else 'II'; c = rig.far(par, side, o['box'])
        if isinstance(c, str): return a, False, c, time.time() - t
        S = rig.tail_sum(c)[0]
    m = {'p1-': lambda: min(float((-v).lower()) for v in o['FI']), 'p1+': lambda: min(float((v - S).lower()) for v in o['FI']), 'p2-': lambda: min(float((-v - S).lower()) for v in o['FII']), 'p2+': lambda: min(float(v.lower()) for v in o['FII'])}[kind](); return a, m > 0, m / 3.141592653589793, time.time() - t
if __name__ == '__main__':
    par, n, d = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 12; t0 = time.time(); todo = [(k, par, i, 0, d) for k in ('p1-', 'p1+', 'p2-', 'p2+') for i in range(-d, d)] + [('cell', par, i, j, d) for i in range(-d, d) for j in range(-d, d)]; good = []; low = {}; im = 9; box = None; why = {}; cpu = 0; lost = 0; limit = float(sys.argv[4]) if len(sys.argv) > 4 else 1e9; only = sys.argv[5] if len(sys.argv) > 5 else None
    if only: todo = [a for a in todo if (a[0] == 'cell') == only.startswith('cell')]          # faces | cell | cell:k/n = part k of n
    if only and ':' in only: k, parts = map(int, only[5:].split('/')); todo = todo[k - 1::parts]
    with Pool(n, initializer=idle) as P:
        while todo:
            nxt = []
            for a, ok, v, t in P.imap_unordered(work, todo, chunksize=1):
                cpu += t
                if ok:
                    good.append(a)
                    if a[0] == 'cell': im = min(im, v[0]); box = v[1] if box is None else [(min(p[0], q[0]), max(p[1], q[1])) for p, q in zip(box, v[1])]
                    else: low[a[0]] = min(low.get(a[0], 9), v)
                else:
                    w = v if isinstance(v, str) else 'sign'; key = a[0] + ' ' + ' '.join(w.split()[:3]); why[key] = why.get(key, 0) + 1
                    if a[4] >= 16 * d or time.time() - t0 > limit: print('GIVE UP', a, v, flush=True); lost += 1; continue
                    nxt += [(a[0], par, 2 * a[2] + i, (2 * a[3] + j) if a[0] == 'cell' else 0, 2 * a[4]) for i in (0, 1) for j in ((0, 1) if a[0] == 'cell' else (0,))]
            print('par %d: %d done, %d to cut, %.0f s, smallest Im t * t %.3f, margins/pi %s, reasons %s' % (par, len(good), len(nxt) // 4, time.time() - t0, im, {k: round(v, 5) for k, v in low.items()}, dict(sorted(why.items(), key=lambda q: -q[1])[:8])), flush=True); todo = nxt
    area = sum(1. / a[4] ** 2 for a in good if a[0] == 'cell'); faces = {k: sum(1. / a[4] for a in good if a[0] == k) for k in ('p1-', 'p1+', 'p2-', 'p2+')}; print('par %d: area %.6f of 4, faces %s of 2, box %s, cpu %.0f s' % (par, area, faces, [tuple(round(x, 4) for x in v) for v in box] if box else None, cpu)); print('par %d: %s' % (par, 'ALL PIECES PROVEN' if not lost else '%d PIECES NOT PROVEN' % lost)); import json; json.dump(dict(par=par, good=good, box=box, low=low, im=im), open('whole-%d.json' % par, 'w')) if not only else None
