"""Ball arithmetic helpers on python-flint (Arb): Dual numbers with n derivatives."""
from flint import arb, acb, ctx
ctx.prec = 64
def hull(a, b): return arb(a).union(arb(b))
def up(x): return x.upper()
def lo(x): return x.lower()
def mag(x): return x.abs_upper() if isinstance(x, acb) else abs(x).upper()
def low(x): return x.abs_lower() if isinstance(x, acb) else abs(x).lower()
class D:
    __slots__ = ('v', 'd')
    def __init__(s, v, d): s.v = v; s.d = d
    def __add__(s, o): return D(s.v + o.v, [a + b for a, b in zip(s.d, o.d)]) if isinstance(o, D) else D(s.v + o, s.d)
    __radd__ = __add__
    def __neg__(s): return D(-s.v, [-a for a in s.d])
    def __sub__(s, o): return D(s.v - o.v, [a - b for a, b in zip(s.d, o.d)]) if isinstance(o, D) else D(s.v - o, s.d)
    def __rsub__(s, o): return D(o - s.v, [-a for a in s.d])
    def __mul__(s, o): return D(s.v * o.v, [a * o.v + s.v * b for a, b in zip(s.d, o.d)]) if isinstance(o, D) else D(s.v * o, [a * o for a in s.d])
    __rmul__ = __mul__
    def inv(s): i = 1 / s.v; j = -(i * i); return D(i, [a * j for a in s.d])
    def __truediv__(s, o): return s * o.inv() if isinstance(o, D) else D(s.v / o, [a / o for a in s.d])
    def __rtruediv__(s, o): return s.inv() * o
class T1:
    """value and derivative with respect to t (inner level: the entries of a D may be T1)"""
    __slots__ = ('v', 'd')
    def __init__(s, v, d): s.v = v; s.d = d
    def __add__(s, o): return T1(s.v + o.v, s.d + o.d) if isinstance(o, T1) else (NotImplemented if isinstance(o, D) else T1(s.v + o, s.d))
    __radd__ = __add__
    def __neg__(s): return T1(-s.v, -s.d)
    def __sub__(s, o): return T1(s.v - o.v, s.d - o.d) if isinstance(o, T1) else (NotImplemented if isinstance(o, D) else T1(s.v - o, s.d))
    def __rsub__(s, o): return T1(o - s.v, -s.d)
    def __mul__(s, o): return T1(s.v * o.v, s.d * o.v + s.v * o.d) if isinstance(o, T1) else (NotImplemented if isinstance(o, D) else T1(s.v * o, s.d * o))
    __rmul__ = __mul__
    def inv(s): i = 1 / s.v; return T1(i, -(i * i) * s.d)
    def __truediv__(s, o): return s * o.inv() if isinstance(o, T1) else (NotImplemented if isinstance(o, D) else T1(s.v / o, s.d / o))
    def __rtruediv__(s, o): return s.inv() * o
