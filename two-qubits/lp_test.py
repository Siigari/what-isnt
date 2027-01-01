"""Does the linear-programming test see the holes?  Own derivation, exact fractions (Lucy, 12-31).
For a perfect state every bipartition is as mixed as it can be: tr rho_S^2 = 1/min(d_S, d_rest).  Then nothing is free any more, and all known quadratic inequalities are just numbers:
 weights  A_S = sum_{T in S} (-1)^{|S|-|T|} d_T tr rho_T^2 >= 0      (sum of |tr(E rho)|^2 over operators E that live exactly on S)
 shadows  Sh_T = sum_S (-1)^{|S and T|} tr rho_S^2 >= 0               (Rains; Huber, Eltschka, Siewert, Guehne)
MacWilliams (tr rho_S^2 = tr rho_rest^2) is built in.  Any grouping of the parties with equal dimensions only adds such numbers up, so a coarser linear program can never see more than this."""
import sys, itertools
from fractions import Fraction as Q
from math import prod
def test(dim):
    n = len(dim); D = prod(dim); sub = [frozenset(s) for r in range(n + 1) for s in itertools.combinations(range(n), r)]; d = {s: prod(dim[i] for i in s) for s in sub}
    p = {s: Q(1, min(d[s], D // d[s])) for s in sub}; A = {s: sum((-1) ** (len(s) - len(t)) * d[t] * p[t] for t in sub if t <= s) for s in sub}; Sh = {t: sum((-1) ** len(s & t) * p[s] for s in sub) for t in sub}
    return min(A.values()), min(Sh.values()), [''.join('ABCDEFG'[i] for i in sorted(t)) or '-' for t in sub if Sh[t] < 0 or A[t] < 0]
if __name__ == '__main__':
    print('size            smallest weight   smallest shadow   verdict')
    for dim in ((2, 2, 2, 2), (2, 2, 2, 3), (2, 2, 3, 3), (2, 2, 2, 5), (2, 2, 2, 6), (2, 2, 3, 9), (2, 2, 2, 7), (2, 2, 3, 10), (2, 2, 3, 11), (2, 2, 3, 5), (2, 2, 3, 7), (2, 2, 2, 4), (2, 2, 3, 4)):
        a, s, w = test(dim); print('%-14s %12s %17s      %s' % ('x'.join(map(str, dim)), a, s, 'impossible, seen at ' + ', '.join(w) if a < 0 or s < 0 else 'test says maybe'))
    seen = [(b, c, d) for b in range(2, 9) for c in range(b, 13) for d in range(c, 2 * b * c + 1) if min(test((2, b, c, d))[:2]) < 0]; print('all sizes 2 x b x c x d with b <= 8, c <= 12, d <= 2bc that the test rules out:', seen)
    print('seven qubits: weight, shadow =', test((2,) * 7)[:2], '(known: the test says maybe, still impossible)'); print('a few others with a negative number:', [(x, str(min(test(x)[:2]))) for x in ((2, 2, 2, 2), (2, 2, 2, 3), (2, 2, 3, 3), (2, 3, 3, 3), (2, 2, 2, 2, 3), (2, 2, 2, 3, 3), (2, 2, 3, 3, 3), (2, 2, 2, 2, 2, 3)) if min(test(x)[:2]) < 0])
