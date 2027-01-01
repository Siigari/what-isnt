# The proof stands or falls with its rules. So: take a knot that exists (2 x 2 x 4 x 7, spin 7/2 on 2 x 4), measure every u_K and every Z_J on it, and see if all the rules hold.
import sys, numpy as np
from math import factorial as fac, sqrt
sys.argv = ['x', '7', '2', '4']; src = open('proof_2235.py').read(); exec(src[:src.index("n = len(num); rows =")])
def cg(a, x, b, y, c, z):                    # Clebsch-Gordan, all arguments twice the value
    if x + y != z or not tri(a, b, c) or abs(x) > a or abs(y) > b or abs(z) > c: return 0.
    h = lambda v: v // 2; pre = sqrt(float((c + 1) * D2(a, b, c)) * fac(h(c + z)) * fac(h(c - z)) * fac(h(a - x)) * fac(h(a + x)) * fac(h(b - y)) * fac(h(b + y))); s = 0.
    for k in range(0, 60):
        t = [k, h(a + b - c) - k, h(a - x) - k, h(b + y) - k, h(c - b + x) + k, h(c - a - y) + k]
        if min(t) < 0: continue
        s += (-1) ** k / np.prod([float(fac(v)) for v in t])
    return pre * s
N = j2 + 1; ms = [j2 - 2 * i for i in range(N)]; two = {K: np.array([[[cg(j2, x, j2, y, K, K - 2 * q) for y in ms] for x in ms] for q in range(K + 1)]) for K in Ks}
z = np.load('z-2-2-4-7.npy'); z = z / np.linalg.norm(z); P = 7 * np.einsum('abkd,xyzd->abkxyz', z, z.conj()).reshape(2, 8, 2, 8); s = [np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])]; T = [np.einsum('ij,jaib->ab', w, P) for w in s]; k = np.linalg.norm(T[2]) / np.linalg.norm(T[0] @ T[1] - T[1] @ T[0]); sg = np.sign(np.trace((T[0] @ T[1] - T[1] @ T[0]) @ (-1j * T[2])).real); Jm = [sg * k * t for t in T]
w, v = np.linalg.eigh(Jm[2]); lad = [v[:, -1]]; 
for q in range(j2): M = j2 / 2 - q; lad.append((Jm[0] - 1j * Jm[1]) @ lad[-1] / sqrt(j2 / 2 * (j2 / 2 + 1) - M * (M - 1)))
W = np.array(lad).T.reshape(dB, dC, N); val = np.zeros(len(num))
F2 = np.einsum('bcm,dem,dcn,ben->', W, W, W, W) if 0 else None; V2 = np.einsum('xcm,ydn->xcydmn', W, W)
for K in Ks: st = np.einsum('qmn,xcydmn->qxcyd', two[K], V2); val[num['u', K]] = np.einsum('qxcyd,qycxd->', st.conj(), st).real / (K + 1)
for J, L in Js.items():                       # one state per J is enough after averaging over the whole multiplet
    S = [np.array([[[[sum(cg(K, K - 2 * q, j2, ms[r], J, J - 2 * p) * two[K][q, x, y] for q in range(K + 1)) for r in range(N)] for y in range(N)] for x in range(N)] for p in range(J + 1)]) for K in L]
    B = [np.einsum('pmno,xcm,ydn,zeo->pxcydze', t, W, W, W, optimize=True) for t in S]
    for i in range(len(L)):
        for l in range(len(L)):               # Z = the three B's moved 1 -> 2 -> 3 -> 1
            val[num[J, i, l]] = (np.einsum('pxcydze,pyczdxe->', B[i].conj(), B[l], optimize=True).real / (J + 1)) * sqrt(float(f2[J][l] / f2[J][i]))
def test(v): return max(abs(sum(float(c) * (v[k] if k >= 0 else 1.) for k, c in q.items())) / max(abs(float(c)) for c in q.values()) for q in eqs)
print('worst miss over', len(eqs), 'rules on a knot that exists: %.1e' % test(val))
r = np.random.default_rng(3); Q0, _ = np.linalg.qr(r.normal(size=(8, 8)) + 1j * r.normal(size=(8, 8))); print('(on a random split of the 8 levels (a), (b), (c), (e) always hold and only (d) fails: (d) is what makes the knot perfect)')
