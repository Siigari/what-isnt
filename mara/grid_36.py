"""Exact construction for b<=c and 36*c<=b*E< b*c. Python 3.9+, stdlib only."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import argparse


def edges(N, q):
    """List of (left endpoint,right endpoint,bias toward left)."""
    rounds = [(2 * i * N + q) // (2 * q) for i in range(q + 1)]
    err = [r - F(i * N, q) for i, r in enumerate(rounds)]
    result = []
    for i in range(q):
        count = rounds[i + 1] - rounds[i]
        bias = -(err[i] + err[i + 1]) / (2 * count)
        assert count >= 2 and abs(bias) < F(1, 4)
        result.extend([(i, (i + 1) % q, bias)] * count)
    return result


def graph(labels):
    where = defaultdict(list)
    for i, lab in enumerate(labels):
        for x in lab:
            where[x].append(i)
    return [
        set(j for x in lab for j in where[x] if i != j) for i, lab in enumerate(labels)
    ]


def pack(G, H):
    """Map vertices of G to vertices of H so no G edge hits an H edge."""
    size = len(G)
    assert len(H) == size and 2 * max(map(len, G)) * max(map(len, H)) < size
    pi = list(range(size))
    inv = list(pi)
    for i in range(size):
        while True:
            j = next((j for j in sorted(G[i]) if pi[j] in H[pi[i]]), None)
            if j is None:
                break
            bad = {j}
            for k in G[i]:
                bad.update(inv[t] for t in H[pi[k]])
            for t in H[pi[i]]:
                bad.update(G[inv[t]])
            x = next(x for x in range(size) if x not in bad)
            pi[x], pi[i] = pi[i], pi[x]
            inv[pi[x]], inv[pi[i]] = x, i
    assert all(pi[j] not in H[pi[i]] for i in range(size) for j in G[i])
    return pi


def complete(remainder, b, c):
    """Partition leftover cells into disjoint matchings of size four."""
    assert len(remainder) % 4 == 0 and len(remainder) >= 4 * c
    groups = [set() for _ in range(len(remainder) // 4)]
    for i, j in remainder:
        groups[(j - i) % c].add((i, j))
    short = [g for g in groups if len(g) < 4]
    for g in groups:
        while len(g) > 4:
            other = short[-1]
            links = defaultdict(set)
            for i, j in g | other:
                links[i].add(b + j)
                links[b + j].add(i)
            unused = g | other
            while unused:
                comp = set()
                stack = [min(unused)[0]]
                while stack:
                    v = stack.pop()
                    for w in links[v]:
                        e = (min(v, w), max(v, w) - b)
                        if e in unused:
                            unused.remove(e)
                            comp.add(e)
                            stack.append(w)
                if len(comp & g) > len(comp & other):
                    assert len(comp & g) == len(comp & other) + 1
                    g.symmetric_difference_update(comp)
                    other.symmetric_difference_update(comp)
                    break
            else:
                raise AssertionError("Missing alternating path")
            if len(other) == 4:
                short.pop()
    assert not short and all(
        len(g) == len({i for i, j in g}) == len({j for i, j in g}) == 4 for g in groups
    )
    assert set.union(*groups) == remainder
    return groups


def build(b, c, E, full=False):
    """Output list of unit dictionaries {(row,col): empty weight} and optional full fours."""
    if not (0 < b <= c and 36 * c <= b * E and E < c):
        raise ValueError("Need 0 < b <= c, 36*c <= b*E, E < c")
    N = 2 * c
    rows = edges(N, b)
    units = edges(N, E)
    perm = pack(graph([x[:2] for x in rows]), graph([x[:2] for x in units]))
    units = [units[i] for i in perm]
    labels = [(r[0], r[1], b + u[0], b + u[1]) for r, u in zip(rows, units)]
    copygraph = graph([lab for lab in labels for _ in range(2)])
    colgraph = graph([(i // 4,) for i in range(4 * c)])
    dest = pack(copygraph, colgraph)
    out = [{} for _ in range(E)]
    taken = set()
    for i, (r, u) in enumerate(zip(rows, units)):
        for a, h in product(range(2), repeat=2):
            cell = r[a], dest[2 * i + (a ^ h)] // 4
            value = (F(1, 4) + ((-1) ** a * r[2] + (-1) ** h * u[2]) / 2) * E / N
            assert cell not in taken and 0 < value <= 1
            out[u[h]][cell] = value
            taken.add(cell)
    M = 2 * ((4 * c + E - 1) // E)
    m = M + (1 - M) % 4
    assert m <= b and m * E <= 13 * c
    for group in out:
        rs = {i for i, j in group}
        cs = {j for i, j in group}
        assert len(rs) == len(cs) == len(group) <= m
        for _ in range(m - len(group)):
            i, j = next(
                (i, j)
                for i in range(b)
                if i not in rs
                for j in range(c)
                if j not in cs and (i, j) not in taken
            )
            rs.add(i)
            cs.add(j)
            taken.add((i, j))
            group[i, j] = F(0)
    rs, cs = [F(0)] * b, [F(0)] * c
    for group in out:
        assert sum(group.values()) == 1
        assert (
            len({i for i, j in group}) == len({j for i, j in group}) == len(group) == m
        )
        for (i, j), weight in group.items():
            rs[i] += weight
            cs[j] += weight
    assert rs == [F(E, b)] * b and cs == [F(E, c)] * c
    assert len(taken) == m * E and m % 4 == 1
    fours = None
    if full:
        if (b * c - E) % 4:
            raise ValueError("Full fours need bc-E divisible by 4.")
        fours = complete(set(product(range(b), range(c))) - taken, b, c)
    return out, fours


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("b", "c", "E"):
        parser.add_argument(key, type=int)
    parser.add_argument(
        "--full", action="store_true", help="also construct all leftover fours"
    )
    parser.add_argument(
        "--dump", action="store_true", help="print cells with their empty weights"
    )
    opts = parser.parse_args()
    out, fours = build(opts.b, opts.c, opts.E, opts.full)
    print(
        "Exact checks passed:",
        len(out),
        "units, padded length",
        len(out[0]),
        "leftover fours",
        len(fours) if fours else "not requested",
    )
    if opts.dump:
        for i, d in enumerate(out):
            print("unit", i, *(f"{r},{s}:{w}" for (r, s), w in sorted(d.items())))
        for i, g in enumerate(fours or []):
            print("four", i, sorted(g))
