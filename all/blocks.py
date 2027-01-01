"""Mara's construction near the edge (from-mara/Grid-36.md): 2c blocks of 2 x 2 cells, for 36 c/b <= bc - 2d < c.  Her program gives the rook sets in fractions; here the state is built from them and measured.
    python blocks.py b c E"""
import sys, os; H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [p for p in (H + '/../mara', H + '/../from-mara') if os.path.exists(p)]
from grid_36 import build as grid; from sliding import finish, build, miss
b, c, E = map(int, sys.argv[1:4]); d = (b * c - E) // 2; assert (b * c - E) % 2 == 0; units, _ = grid(b, c, E)
parts = finish(b, c, d, [(list(u), [1 - v for v in u.values()]) for u in units]); print('2 x %d x %d x %d   empty %d of %d cells   %d rook sets   AB, AC, AD off by %.0e' % (b, c, d, E, b * c, len(parts), miss(build(b, c, d, parts))))
