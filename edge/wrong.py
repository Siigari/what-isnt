"""Does measure() notice mistakes?  Three wrong states on purpose."""
import state, numpy as np
m = state.measure
def spoil(kind):
    def f(sets, b, c, d, Q):
        i = [k for k, (vs, w) in enumerate(sets) if all(isinstance(v, tuple) for v in vs) and len(vs) == 4]; j = [k for k, (vs, w) in enumerate(sets) if any(not isinstance(v, tuple) for v in vs) and any(isinstance(v, tuple) for v in vs)]
        if kind == 'two cells swapped':                    # two cells trade places, so that two sets are no rook sets
            for a in i:
                for e in i:
                    p, q = sets[a][0], sets[e][0]
                    if a != e and p[0][0] != q[0][0] and any(p[0][0] == r for r, _ in q[1:]): p[0], q[0] = q[0], p[0]; return m(sets, b, c, d, Q)
        if kind == 'partner inside':                       # a partner goes into one of the rows of its vector
            vs = sets[j[0]][0]; k = next(t for t, v in enumerate(vs) if isinstance(v, tuple)); r = int(np.argmax(abs(vs[0]).max(1))); vs[k] = (r, vs[k][1]); return m(sets, b, c, d, Q)
        if kind == 'vector bent':
            v = sets[j[0]][0][0]; v *= 1.001; return m(sets, b, c, d, Q)
    return f
for kind in ('two cells swapped', 'partner inside', 'vector bent'):
    state.measure = spoil(kind)
    try: state.any_x(12, 14, 2); print(kind, ': NOT NOTICED')
    except AssertionError as e: print(kind, ': refused (%s)' % e)
