# THE RULE. Merge the things of a perfect knot into three groups: each group is still evenly mixed, so a locally maximally entangled (LME) state of those three sizes must exist.
# When LME states exist is a theorem: Bryan, Reichstein, Van Raamsdonk 2017 (arXiv 1708.01645). For a two-answer thing and groups S <= R <= 2S it says: R = S or (R - S) divides S.
from math import prod
import itertools
def lme(d):
    d = sorted(x for x in d if x > 1)
    if not d: return True
    P = prod(d[:-1]); n = d[-1]
    if n > P: return False
    if n == P: return True
    if 2 * n > P: return lme(d[:-1] + [P - n])
    return True
def merges(D):                       # every way to put the things into three or more groups
    def parts(L):
        if not L: yield []; return
        for p in parts(L[1:]):
            yield [[L[0]]] + p
            for i in range(len(p)): yield p[:i] + [[L[0]] + p[i]] + p[i + 1:]
    for p in parts(list(D)):
        if len(p) >= 3: yield sorted(prod(g) for g in p)
def allowed(D):
    for g in merges(D):
        if g[-1] <= prod(g[:-1]) and not lme(g): return False, g
    return True, None
if __name__ == '__main__':
    import sys
    known3 = {(2,2,3):1,(2,3,3):1,(2,3,4):1,(2,3,5):0,(2,4,4):1,(2,4,6):1,(3,3,4):1,(3,4,4):1}      # the public table, three things
    print('three things, public table against the rule:', all(lme(k) == bool(v) for k, v in known3.items()), len(known3))
