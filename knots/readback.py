# reads the explicit states back out of the LaTeX file and tests them, so that no typo survives
import re, numpy as np, itertools, sys
sys.path.insert(0, __import__('os').path.join(__import__('os').path.dirname(__import__('os').path.abspath(__file__)), '..', 'knots')); from lm import Knot
s = open(sys.argv[1] if len(sys.argv) > 1 else '../what-isnt.tex', encoding='utf8').read().replace('\\ii', 'i'); r2, r3, r6 = 2 ** .5, 3 ** .5, 6 ** .5
def num(t): t = t.replace('{+}', '+').replace('{-}', '-').replace(' ', ''); t = re.sub(r'i\\sqrt(\d)', r'1j*(\1)**.5', t); t = re.sub(r'\\sqrt(\d)', r'(\1)**.5', t); t = re.sub(r'(\d)i(?!\d)', r'\1*1j', t); return complex(eval(t))
mats = [np.array([[num(x) for x in row.split('&')] for row in m.split('\\\\')]) for m in re.findall(r'\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}', s, re.S)]; print('matrices read', [m.shape for m in mats])
def even(z): z = z / np.linalg.norm(z); K = Knot(z.shape); return max(float(np.abs(m @ m.conj().T - e).max()) for m, e in zip(K.mats(z), K.eye))
def purify(P, D): w, v = np.linalg.eigh(P); assert np.allclose(np.sort(w)[-D[3]:], 1) and np.allclose(np.sort(w)[:-D[3]], 0), w; return v[:, w > .5].reshape(D)
def put(P, lab, M, D): ix = [int(t[0]) * D[1] * D[2] + int(t[1]) * D[2] + int(t[2]) for t in lab]; P[np.ix_(ix, ix)] += M
D = (2, 2, 4, 6); P = np.zeros((16, 16), complex); body = s[s.index('\\textit{2246}, rank 6'):s.index('\\textit{2247}, rank 7')]
for t in re.findall(r'\\frac12\((.*?)\)\$', body): v = {k: (-1 if a == '-' else 1) * (r2 if q else 1) for a, q, k in re.findall(r'([+-]?)(\\sqrt2)?\|(\d{3})\\rangle', t)}; L = list(v); x = np.array([v[k] for k in L]) / 2; put(P, L, np.outer(x, x), D)
put(P, '001 013 100 112'.split(), mats[0] / 4, D); print('2246 as printed: off by %.0e' % even(purify(P, D)))
D = (2, 2, 4, 7); P = np.zeros((16, 16), complex); labs = re.findall(r'on \$([\d,]+)\$', s[s.index('\\textit{2247}, rank 7'):]); [put(P, l.split(','), m / 8, D) for l, m in zip(labs, mats[1:5])]; print('2247 as printed: off by %.0e' % even(purify(P, D)), labs[:4])
z = np.zeros((2, 3, 3, 6), complex); T = re.findall(r'(\d{4}):(\d)', s); assert len(T) == 18; [z.__setitem__(tuple(map(int, t)), np.exp(1j * np.pi / 3 * int(k))) for t, k in T]; print('2336 as printed: off by %.0e' % even(z))
Lam = [np.diag([-1, -1, 2]) / r6, np.diag([1, -1, 0]) / r2]; u = np.array([[1.5 ** .5 * Lam[q][i, i] for q in range(2)] for i in range(3)]); v = np.array([[-u[i, 1], u[i, 0]] for i in range(3)]); sg = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]; z = np.zeros((2, 3, 3, 2, 2), complex)
for q in range(2):
    for b in range(3):
        for c in range(3):
            M = Lam[q][b, c] * np.eye(2, dtype=complex)
            for i in range(3): k, l = (i + 1) % 3, (i + 2) % 3; A = ((b, c) == (k, l)) * 1. - ((b, c) == (l, k)) * 1.; S = ((b, c) == (k, l)) * 1. + ((b, c) == (l, k)) * 1.; M = M + sg[i] * ((2 + 3j) / 13 ** .5 * u[i, q] * A + v[i, q] * S) / r2
            z[:, b, c, q, :] = M / 4
print('2334 as printed: norm %.6f, off by %.0e' % (np.linalg.norm(z), even(z.reshape(2, 3, 3, 4))))
for c in (4, 5, 6, 7): from pack import exact; print('22%d%d explicit: off by %.0e' % (c, c, even(exact((2, 2, c, c)))))
bell = np.array([np.eye(2), 1j * sg[0], 1j * sg[1], 1j * sg[2]]) / r2
for c in (2, 3):              # planes that are real in the magic basis: complex lines in C^2 = R^4
    w = [np.array([1, 0]), np.array([0, 1])] if c == 2 else [np.array([np.cos(t), np.sin(t)]) for t in (0, np.pi / 3, 2 * np.pi / 3)]; z = np.zeros((2, 2, c, 2 * c), complex)
    for k, x in enumerate(w):
        for h, y in enumerate((x, 1j * x)): R = [y[0].real, y[0].imag, y[1].real, y[1].imag]; z[:, :, k, 2 * k + h] = sum(R[m] * bell[m] for m in range(4))
    print('22%d%d with real planes: off by %.0e' % (c, 2 * c, even(z)))
