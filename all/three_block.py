"""THREE ROWS. Adding a block of columns to an even splitting of C^3 x C^c, again and again.
New weights come in groups x, x+1, x+2 (with both signs): +-x and +-(x+2) are single cells, all four in one row R; +-(x+1) are mixed on a domino with one cell in each of the other two rows, with diagonal entries e, -e (any |e| <= x+1 is possible).
A single cell of row R and the domino share no row; the next group has another row R. So J_+ has no partial traces if linked cells also differ in column. What is left: rows and columns of the diagonal of J_z add up to 0.
ONE: one spin, 9 groups, 27 new weights j+1 ... j+27 with both signs:  3 x n with N = 3n levels  ->  3 x (n + 18).
THREE: three spins, 2 groups each, 6 new weights each:                  3 x N with N levels      ->  3 x (N + 12).
The old |j> and |-j> have to have no component in the row R of the first group (of their spin); the new ones are single cells in the row of the last group. So the next block fits again. Starting pieces: three_base.py.
Columns of the tables: (group, +1 or -1) of the domino cell, then two single cells as (group, offset): value = sign(offset) (j + |offset|); the row of a single cell is the row R of its group."""
import numpy as np
ONE = (1, [0, 1, 0, 2, 1, 2, 0, 1, 2], [(0, 1, (8, -25), (6, 21)), (0, -1, (4, -15), (6, 19)), (1, 1, (5, -18), (7, 22)), (1, -1, (2, 9), (4, -13)), (2, 1, (5, 18), (6, -21)), (2, -1, (1, 4), (0, -1)), (3, 1, (7, -22), (5, 16)), (3, -1, (6, -19), (8, 25)), (4, 1, (8, 27), (7, -24)), (4, -1, (0, 1), (1, -4)), (5, 1, (7, 24), (8, -27)), (5, -1, (2, -7), (3, 10)), (6, 1, (3, 12), (2, -9)), (6, -1, (1, -6), (0, 3)), (7, 1, (5, -16), (4, 13)), (7, -1, (0, -3), (1, 6)), (8, 1, (4, 15), (3, -10)), (8, -1, (2, 7), (3, -12))])
THREE = (3, [0, 1, 1, 2, 2, 0], [(0, 1, (4, -1), (5, 4)), (0, -1, (2, 1), (5, -4)), (1, 1, (4, 3), (2, -3)), (1, -1, (0, 1), (2, -1)), (2, 1, (3, 4), (1, -4)), (2, -1, (5, 6), (1, -6)), (3, 1, (2, 3), (4, -3)), (3, -1, (0, -1), (4, 1)), (4, 1, (1, 4), (3, -4)), (4, -1, (5, -6), (3, 6)), (5, 1, (3, -6), (0, 3)), (5, -1, (1, 6), (0, -3))])
def cells(block, j):                                                      # {(row, column): value}, {(spin, weight): cell}, {(spin, weight x+1): (cell, cell, e)}
    kind, order, T = block; copy = lambda g: g // 2 if kind == 3 else 0; off = lambda g: 3 * (g % 2 if kind == 3 else g); val, at, mix = {}, {}, {}
    for c, (g, s, p, q) in enumerate(T):
        free = {0, 1, 2}
        for h, v in (p, q): r = order[h]; w = (1 if v > 0 else -1) * j + v; assert (r, c) not in val; val[r, c] = w; at[copy(h), w] = (r, c); free.discard(r)
        assert len(free) == 1; r = free.pop(); val[r, c] = -sum(val[x, c] for x in (0, 1, 2) if x != r); mix.setdefault((copy(g), j + off(g) + 2), {})[s] = ((r, c), val[r, c])
    return val, at, mix, [(copy(g), off(g), order[g]) for g in range(len(order))]
def test(block, j):
    val, at, mix, G = cells(block, j); w = len(block[2]); f = lambda a, b: a[0] != b[0] and a[1] != b[1]; ok = len(val) == 3 * w and all(abs(sum(val[r, c] for c in range(w))) < 1e-9 for r in range(3)) and all(abs(sum(val[r, c] for r in range(3))) < 1e-9 for c in range(w))
    for u, o, R in G:
        (P, e), (Q, e2) = mix[u, j + o + 2][1], mix[u, j + o + 2][-1]; ok &= f(P, Q) and abs(e + e2) < 1e-9 and abs(e) <= j + o + 2 and R not in (P[0], Q[0])
        for s in (1, -1):
            ok &= all(at[u, s * (j + o + d)][0] == R and f(at[u, s * (j + o + d)], z) for d in (1, 3) for z in (P, Q))
            if (u, s * (j + o + 4)) in at: ok &= f(at[u, s * (j + o + 3)], at[u, s * (j + o + 4)])
    return bool(ok)
def add(V, kind, c, N, block):                                            # V: columns (spin u, weight) in the order level i, copy u; rows (row, column). Returns the bigger splitting
    k, (kd, order, T) = 3 * c // N, block; j = (N - 1) / 2; w = len(T); more = 27 if kd == 1 else 6; N2 = N + 2 * more; c2 = c + w; val, at, mix, G = cells(block, j); W = np.zeros((3 * c2, N2 * k), complex); col = lambda u, m: int(round((N2 - 1) / 2 - m)) * k + u
    for r in range(3):
        for s in range(c): W[r * c2 + s, more * k:(more + N) * k] = V[r * c + s]
    for (u, m), (r, s) in at.items(): W[r * c2 + c + s, col(u, m)] = 1
    for (u, m), D in mix.items():
        (P, e), (Q, _) = D[1], D[-1]; t = np.arccos(e / m) / 2; p, q = P[0] * c2 + c + P[1], Q[0] * c2 + c + Q[1]; W[p, col(u, m)], W[q, col(u, m)], W[p, col(u, -m)], W[q, col(u, -m)] = np.cos(t), np.sin(t), -np.sin(t), np.cos(t)
    return W, c2, N2
def miss(V, c, N):
    k = 3 * c // N; m = (N - 1) / 2 - np.arange(N); up = np.diag(np.sqrt((N - 1) / 2 * (N + 1) / 2 - m[1:] * (m[1:] + 1)), 1); w = abs(V @ V.conj().T - np.eye(3 * c)).max()
    for M in (up, np.diag(m)): X = (V @ np.kron(M, np.eye(k)) @ V.conj().T).reshape(3, c, 3, c); w = max(w, abs(np.einsum('acbc->ab', X)).max() / N, abs(np.einsum('cacb->ab', X)).max() / N)
    return w
if __name__ == '__main__':
    for b, name, lo in ((ONE, 'one spin, + 18 columns', 4), (THREE, 'three spins, + 12 columns', 1.5)): J = [lo + h / 2 for h in range(400)]; print(name, '| rows, columns and links right for all j from %g to %g:' % (J[0], J[-1]), all(test(b, j) for j in J), '| largest |e|', max(abs(e) for D in cells(b, 50)[2].values() for _, e in D.values()))
    # building with real pieces: three_rows.py. (The pieces of three_base.py are even, but not link by link, so a block cannot be added to them.)
