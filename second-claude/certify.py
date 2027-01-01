"""Existence of AME states, proven in ball arithmetic.   Needs numpy and python-flint.

    python certify.py ladder              2 x 2 x m x (2m-1), m = 5 .. 12   (a few seconds)
    python certify.py ladder 5 20         all of them                       (a few minutes)
    python certify.py multiplicity        2 x 2 x 6 x 9,  2 x 2 x 6 x 10,  2 x 2 x 9 x 15
    python certify.py nine FOLDER         2345 2346 2355 2356 2367 2456 2457 2467 2567 from the z-*.npy and red-*.npz in FOLDER

The test is the one of the note.  F(x0+h) = F0 + J h + Q(h) with |Q(h)| <= sqrt(M) |h|^2, because each of the M components of Q is <h|O|h>
with an operator O of norm <= 1.  With f >= |F0|, e >= |J B - 1|, b >= |B| and r = 2f:  f + e r + sqrt(M) b^2 r^2 <= r  and
e + 2 sqrt(M) b^2 r < 1  give an exact zero within b r of x0.  Written independently of exact_cert.py; see notes.md for the mathematics."""
import itertools
import os
import sys
import time
from math import prod, sqrt

import numpy as np
from flint import arb, arb_mat, ctx

ctx.prec = 192
HERE = os.path.dirname(os.path.abspath(__file__))


def balls(M):
    return arb_mat(M.shape[0], M.shape[1], [arb(float(t)) for t in M.ravel()])


def norm(entries):
    s = arb(0)
    for t in entries:
        s += t*t
    return s.sqrt()


def newton(F0, Jball, Jfloat):
    """(proven?, radius b r, contraction, |F0|, |B|)"""
    M = Jfloat.shape[0]
    B = Jfloat.T @ np.linalg.inv(Jfloat @ Jfloat.T)
    E = Jball*balls(B)
    e = norm(E[i, k] - (1 if i == k else 0) for i in range(M) for k in range(M))
    f, b, c = norm(F0), norm(arb(float(t)) for t in B.ravel()), arb(M).sqrt()
    r = 2*f.upper()
    contr = e + 2*c*b*b*r
    ok = bool(f + e*r + c*b*b*r*r < r) and bool(contr < 1)
    return ok, float((b*r).upper()), float(contr.upper()), float(f.upper()), float(b.upper())


# ------------------------------------------------------------------ two qubits, real form
class Real22:
    """State x[mu, k, r]: mu = magic basis of the two qubits, k = C, r = D, all real.
    Conditions <x|O|x> = 0 with real symmetric integer O of norm <= 1, and <x|x> = 1.  Order of the equations:
    norm | AC and BC: blocks P_{mu nu} = P_{nu mu} | C even | AB even (9) | D even."""
    pairs4 = list(itertools.combinations(range(4), 2))

    def __init__(s, c, d):
        s.c, s.d, s.N = c, d, 4*c*d
        s.pc = np.array(list(itertools.combinations(range(c), 2)))
        s.pd = np.array(list(itertools.combinations(range(d), 2)))

    def rows(s, x):
        """O x for every O; each entry is one entry of x up to sign, so this is exact"""
        c, d = s.c, s.d
        X = x.reshape(4, c, d)
        out = [X[None]]
        k, l = s.pc.T
        I = np.arange(len(k))
        for m, v in s.pairs4:
            Y = np.zeros((len(k), 4, c, d))
            Y[I, m, k], Y[I, m, l], Y[I, v, k], Y[I, v, l] = X[v, l], -X[v, k], -X[m, l], X[m, k]
            out.append(Y)
        Y = np.zeros((len(k), 4, c, d))
        Y[I, :, k], Y[I, :, l] = X[:, l].transpose(1, 0, 2), X[:, k].transpose(1, 0, 2)
        out.append(Y)
        I = np.arange(c-1)
        Y = np.zeros((c-1, 4, c, d))
        Y[I, :, I], Y[I, :, c-1] = X[:, :c-1].transpose(1, 0, 2), -X[:, c-1][None]
        out.append(Y)
        Y = np.zeros((9, 4, c, d))
        for q, (m, v) in enumerate(s.pairs4):
            Y[q, m], Y[q, v] = X[v], X[m]
        for q in range(3):
            Y[6+q, q], Y[6+q, 3] = X[q], -X[3]
        out.append(Y)
        k, l = s.pd.T
        I = np.arange(len(k))
        Y = np.zeros((len(k), 4, c, d))
        Y[I, :, :, k], Y[I, :, :, l] = X[:, :, l].transpose(2, 0, 1), X[:, :, k].transpose(2, 0, 1)
        out.append(Y)
        I = np.arange(d-1)
        Y = np.zeros((d-1, 4, c, d))
        Y[I, :, :, I], Y[I, :, :, d-1] = X[:, :, :d-1].transpose(2, 0, 1), -X[:, :, d-1][None]
        out.append(Y)
        return np.concatenate(out).reshape(-1, s.N)


def residual(O, x):
    F = balls(O)*balls(x.reshape(-1, 1))
    return [F[i, 0] - (1 if i == 0 else 0) for i in range(len(O))]


def ladder(lo, hi):
    data = np.load(os.path.join(HERE, "starts.npz"), allow_pickle=False)
    for m in range(lo, hi+1):
        t0 = time.time()
        x = data[f"m{m}"]/2.0**30                      # integers / 2^30
        R = Real22(m, 2*m-1)
        O = R.rows(x)
        ok, rad, contr, f, b = newton(residual(O, x), balls(2*O), 2*O)
        print(f"2x2x{m}x{2*m-1}: {'PROVEN' if ok else 'not decided'}  equations {len(O)}, unknowns {R.N}, |F0| <= {f:.1e}, "
              f"|B| <= {b:.0f}, contraction <= {contr:.1e}  [{time.time()-t0:.0f}s]", flush=True)


MAGIC = np.array([[1, 0, 0, 1], [1j, 0, 0, -1j], [0, 1j, 1j, 0], [0, 1, -1, 0]]).T/sqrt(2)


def to_qubits(P, c):
    U = np.kron(MAGIC, np.eye(c))
    return (U @ P @ U.conj().T).reshape(2, 2, c, 2, 2, c)


def chain_map(P6, c, k, side):
    """eps -> f^+ sum_l q^l eps q^(n-1-l) e, which is exactly 0 for the deviation eps of an exact projector"""
    n = 2*c//k
    Q = P6 if side == "A" else P6.transpose(1, 0, 2, 4, 3, 5)
    Q = (np.eye(4*c) - Q.reshape(4*c, 4*c)).reshape(2, 2*c, 2, 2*c)
    p, s, q = Q[0, :, 0], Q[1, :, 1], Q[0, :, 1]
    w, v = np.linalg.eigh(p)
    w2, v2 = np.linalg.eigh(s)
    e, f = v[:, w > 1-0.5/n], v2[:, w2 > 1-0.5/n]
    assert e.shape[1] == k == f.shape[1]
    pw = [np.eye(2*c, dtype=complex)]
    for _ in range(n-1):
        pw.append(pw[-1] @ q)
    gap = 1 - max(np.sort(w)[-k-1], np.sort(w2)[-k-1])
    return (lambda eps: f.conj().T @ sum(pw[l] @ eps @ pw[n-1-l] for l in range(n)) @ e), n, gap


def multiplicity():
    data = np.load(os.path.join(HERE, "starts.npz"), allow_pickle=False)
    for c, d in ((6, 9), (6, 10), (9, 15)):
        k, R = 2*c-d, Real22(c, d)
        x = data[f"c{c}d{d}"]/2.0**36                  # integers / 2^36
        O = R.rows(x)
        M = len(O)
        u, sv, _ = np.linalg.svd(2*O, full_matrices=True)
        rank = int((sv > 1e-7).sum())
        null = u[:, rank:]                             # the dependent equations
        nq, nc = M-rank, len(R.pc)
        free = np.zeros(M, bool)
        free[1:1+7*nc+c-1] = True                      # slack only in the AC, BC and C equations: norm, AB and D stay exact
        Y = np.rint(np.where(free[:, None], null, 0)*2.0**20)/2.0**20
        assert np.linalg.svd(null.T @ Y, compute_uv=False)[-1] > 1e-2
        Je = np.concatenate([2*O, -Y], 1)
        ok, rad, contr, f, b = newton(residual(O, x), balls(Je), Je)
        # exact state x*, slack eta* with F(x*) = Y eta*.  Now show eta* = 0.
        X = x.reshape(4*c, d)
        P6 = to_qubits(d*X @ X.T, c)
        LA, n, gA = chain_map(P6, c, k, "A")
        LB, n, gB = chain_map(P6, c, k, "B")
        kk, ll = R.pc.T
        cols, size = [], []
        for t in range(nq):
            y = Y[:, t]
            anti = np.zeros((4, 4, c, c))              # P_{mu nu} - P_{nu mu}
            for g, (m_, v_) in enumerate(R.pairs4):
                z = np.zeros((c, c))
                z[kk, ll] = d/2*y[1+g*nc:1+(g+1)*nc]
                anti[m_, v_], anti[v_, m_] = z-z.T, z.T-z
            z = np.zeros((c, c))
            z[kk, ll] = d/2*y[1+6*nc:1+7*nc]
            diag = np.append(d*y[1+7*nc:1+7*nc+c-1], 0)
            R0 = z + z.T + np.diag(diag-diag.mean())   # Tr_AB P - (d/c) 1
            D4 = np.einsum("mn,kl->mknl", np.eye(4)/4, R0) + anti.transpose(0, 2, 1, 3)/2
            D6 = to_qubits(D4.reshape(4*c, 4*c), c)
            eA = np.einsum("abkacl->bkcl", D6).reshape(2*c, 2*c)
            eB = np.einsum("abkcbl->akcl", D6).reshape(2*c, 2*c)
            va, vb = LA(eA), LB(eB)
            cols.append(np.concatenate([va.real.ravel(), va.imag.ravel(), vb.real.ravel(), vb.imag.ravel()]))
            size.append(np.linalg.norm(eA) + np.linalg.norm(eB))
        sig = np.linalg.svd(np.array(cols).T, compute_uv=False)[-1]
        dP = d*(2*rad + rad*rad) + 1e-9                # |P* - P0|
        move = 2*sqrt(k)*dP/(min(gA, gB) - dP)         # how far the k-dimensional eigenspaces can move
        err = sqrt(nq)*max(size)*2*n*((1+move)**2*(1+dP)**n - 1 + 1e-9)
        print(f"2x2x{c}x{d}: {'PROVEN' if ok and sig > err else 'not decided'}  equations {M}, dependent {nq} = 2(k(k+1)/2-1) with k = {k}; "
              f"contraction <= {contr:.1e}; slack map: smallest singular value {sig:.2e} against error <= {err:.1e}", flush=True)


# ------------------------------------------------------------------ the nine cases, any four parties
def traceless(d):
    B = []
    for i in range(d):
        for k in range(i+1, d):
            m = np.zeros((d, d), complex)
            m[i, k] = m[k, i] = 1
            B.append(m)
            m = np.zeros((d, d), complex)
            m[i, k], m[k, i] = -1j, 1j
            B.append(m)
    for k in range(d-1):
        m = np.zeros((d, d), complex)
        m[k, k], m[d-1, d-1] = 1, -1
        B.append(m)
    return np.array(B)


class Four:
    def __init__(s, D, drop=()):
        a, b, c, d = s.D = D
        s.N, s.B = prod(D), [traceless(x) for x in D]
        cuts = [(0, 1) if a*b <= c*d else (2, 3), (0, 2) if a*c <= b*d else (1, 3), (0, 3) if a*d <= b*c else (1, 2)]
        s.blocks = [()] + [(i,) for i in range(4) if i not in drop] + cuts

    def rows(s, z):
        t, out = z.reshape(s.D), []
        for blk in s.blocks:
            x = t[None]
            for i in blk:
                y = np.tensordot(s.B[i], x, axes=(2, i+1))            # (operators, level of i, earlier rows, other parties)
                x = np.moveaxis(y, 1, i+2).swapaxes(0, 1).reshape((-1,) + s.D)
            out.append(x.reshape(-1, s.N))
        O = np.concatenate(out)
        return np.concatenate([O.real, O.imag], 1)

    def matrices(s):
        for blk in s.blocks:
            for combo in itertools.product(*[s.B[i] if i in blk else np.eye(s.D[i], dtype=complex)[None] for i in range(4)]):
                M = combo[0]
                for m in combo[1:]:
                    M = np.kron(M, m)
                yield M


def polish(s, v, L=None):
    for _ in range(5):
        full = v if L is None else L @ v
        O = s.rows(full[:s.N] + 1j*full[s.N:])
        F = O @ full
        F[0] -= 1
        J = 2*O if L is None else 2*O @ L
        v = v - J.T @ np.linalg.solve(J @ J.T, F)
    return np.rint(v*2.0**30)/2.0**30


def report(name, res, M, N):
    print(f"{name}: {'PROVEN' if res[0] else 'not decided'}  equations {M}, unknowns {N}, |F0| <= {res[3]:.1e}, |B| <= {res[4]:.0f}, contraction <= {res[2]:.1e}", flush=True)


def spin_basis_2345():
    """orthonormal basis of spins 3/2 and 5/2 in 1 x 3/2 (B: 1, 0, -1; C: 3/2 .. -3/2), as balls"""
    s2, s3, s6 = arb(2).sqrt(), arb(3).sqrt(), arb(6).sqrt()
    half = [{8: s3/s6, 5: -s2/s6, 2: 1/s6}, {9: 1/s6, 6: -s2/s6, 3: s3/s6}]       # the two spin-1/2 vectors, index 4 i + k
    used = {k for v in half for k in v}
    cols = [{k: arb(1)} for k in range(12) if k not in used]
    for v in half:
        (i, a), (j, b), (k, c) = sorted(v.items())
        n = (a*a + b*b).sqrt()
        cols += [{i: b/n, j: -a/n}, {i: a*c/n, j: b*c/n, k: -n}]
    V = [[arb(0)]*10 for _ in range(12)]
    for q, col in enumerate(cols):
        for k, x in col.items():
            V[k][q] = x
    return V


def nine(folder):
    for t in "2355 2356 2367 2456 2457 2467 2567".split():
        s = Four(tuple(map(int, t)))
        z = np.load(os.path.join(folder, "z-%s.npy" % "-".join(t)), allow_pickle=False).ravel()
        v = polish(s, np.concatenate([z.real, z.imag])/np.linalg.norm(z))
        O = s.rows(v[:s.N] + 1j*v[s.N:])
        report(t, newton(residual(O, v), balls(2*O), 2*O), len(O), 2*s.N)
    # 2346: AD (12 levels) is even exactly when BC (12 levels) is, so B and C need no equations of their own
    q = np.load(os.path.join(folder, "red-2346.npz"), allow_pickle=False)
    z = (q["L"] @ q["y"]).ravel()
    s = Four((2, 3, 4, 6), drop=(1, 2))
    v = polish(s, np.concatenate([z.real, z.imag])/np.linalg.norm(z))
    O = s.rows(v[:s.N] + 1j*v[s.N:])
    report("2346", newton(residual(O, v), balls(2*O), 2*O), len(O), 2*s.N)
    # 2345: rho_BC lives on spins 3/2 and 5/2 of 1 x 3/2.  AD (10 levels) even makes it the normalized projector there, so B and C are even.
    q = np.load(os.path.join(folder, "red-2345.npz"), allow_pickle=False)
    z = (q["L"] @ q["y"]).ravel()
    s = Four((2, 3, 4, 5), drop=(1, 2))
    V = spin_basis_2345()
    L = arb_mat(240, 200, [arb(0)]*48000)
    for a, i, k, d, m in itertools.product(range(2), range(3), range(4), range(5), range(10)):
        r, col = 60*a + 20*i + 5*k + d, 10*m + 5*a + d
        L[r, col] = L[r+120, col+100] = V[4*i+k][m]
    Lf = np.array([[float(L[i, j].mid()) for j in range(200)] for i in range(240)])
    y = polish(s, Lf.T @ np.concatenate([z.real, z.imag])/np.linalg.norm(z), Lf)
    full = L*balls(y.reshape(-1, 1))
    rows, F0 = [], []
    for n, O in enumerate(s.matrices()):
        W = np.block([[O.real, -O.imag], [O.imag, O.real]])
        v = [sum((full[j, 0]*int(W[i, j]) for j in np.nonzero(W[i])[0]), arb(0)) for i in range(240)]
        rows += v
        F0.append(sum((v[i]*full[i, 0] for i in range(240)), arb(0)) - (1 if n == 0 else 0))
    J = arb_mat(len(F0), 240, rows)*L*arb(2)
    Jf = np.array([[float(J[i, j].mid()) for j in range(200)] for i in range(len(F0))])
    report("2345", newton(F0, J, Jf), len(F0), 200)


if __name__ == "__main__":
    what = sys.argv[1] if len(sys.argv) > 1 else ""
    if what == "ladder":
        ladder(*(map(int, sys.argv[2:4]) if len(sys.argv) > 3 else (5, 12)))
    elif what == "multiplicity":
        multiplicity()
    elif what == "nine" and len(sys.argv) > 2:
        nine(sys.argv[2])
    else:
        print(__doc__)
