// Interval arithmetic with directed rounding.  An interval [a,b] is stored as (-a, b) and everything is computed with rounding UP,
// so that both ends move outwards.  Call round_up() first in every thread.  Compile with -frounding-math.
#pragma once
#include <cmath>
#include <cfenv>
#include <cfloat>
#include <algorithm>
#include <cstdio>
#include <cstdlib>
inline void round_up() { fesetround(FE_UPWARD); }
extern thread_local long g_bad;                      // counts forbidden operations (division by an interval with 0, root of a negative number)
struct I { double m, u; };                           // the interval [-m, u]
static inline I iv(double x) { return {-x, x}; }
static inline I iv(double a, double b) { return {-a, b}; }
static inline double lo(I a) { return -a.m; }
static inline double hi(I a) { return a.u; }
static inline double mx(double a, double b) { return a > b ? a : b; }
static inline double mn(double a, double b) { return a < b ? a : b; }
static inline I operator+(I a, I b) { return {a.m + b.m, a.u + b.u}; }
static inline I operator-(I a) { return {a.u, a.m}; }
static inline I operator-(I a, I b) { return {a.m + b.u, a.u + b.m}; }
static inline I operator*(I a, I b) {
  double p1 = a.m * b.m, p2 = (-a.m) * b.u, p3 = a.u * (-b.m), p4 = a.u * b.u;
  double q1 = (-a.m) * b.m, q2 = a.m * b.u, q3 = a.u * b.m, q4 = (-a.u) * b.u;
  return {mx(mx(q1, q2), mx(q3, q4)), mx(mx(p1, p2), mx(p3, p4))};
}
static inline I operator+(I a, double b) { return a + iv(b); }
static inline I operator+(double b, I a) { return a + iv(b); }
static inline I operator-(I a, double b) { return a - iv(b); }
static inline I operator-(double b, I a) { return iv(b) - a; }
static inline I operator*(I a, double b) { return b >= 0 ? I{a.m * b, a.u * b} : I{a.u * (-b), a.m * (-b)}; }
static inline I operator*(double b, I a) { return a * b; }
static inline I inv(I b) {
  if (!(-b.m > 0 || b.u < 0)) { g_bad++; return {INFINITY, INFINITY}; }
  return {(-1.) / b.u, 1. / (-b.m)};
}
static inline I operator/(I a, I b) { return a * inv(b); }
static inline I operator/(double a, I b) { return iv(a) * inv(b); }
static inline I operator/(I a, double b) { return a * inv(iv(b)); }
static inline I ratio(double a, double b) { return iv(a) * inv(iv(b)); }      // the exact quotient of two doubles
static inline double mag(I a) { return mx(a.m, a.u); }                        // largest |x|
static inline double mig(I a) { return -a.m > 0 ? -a.m : (a.u < 0 ? -a.u : 0.); }
static inline I sqr(I a) { double g = mag(a), s = mig(a); return {(-s) * s, g * g}; }
static inline I hull(I a, I b) { return {mx(a.m, b.m), mx(a.u, b.u)}; }
static inline I meet(I a, I b) { return {mn(a.m, b.m), mn(a.u, b.u)}; }
static inline double wid(I a) { return a.u + a.m; }
static inline double mid(I a) { return .5 * (a.u - a.m); }
static inline I ball(double r) { return {r, r}; }                             // [-r, r]
static inline I sqrti(I a) {
  if (!(-a.m >= 0)) { g_bad++; return {0, INFINITY}; }
  double u = std::sqrt(a.u), l = std::sqrt(-a.m);
  l = l > 0 ? std::nextafter(l, 0.) : 0.; if (l > 0) l = std::nextafter(l, 0.);
  return {-l, u};
}
// elementary functions: libm value in round-to-nearest, widened by 1e-14 relative (its real errors are below 4e-16)
typedef double (*fun1)(double);
__attribute__((noinline)) inline double near1(fun1 volatile f, double x) { fesetround(FE_TONEAREST); volatile double y = f(x); fesetround(FE_UPWARD); return y; }
static inline I widen(double y) { double e = std::fabs(y) * 1e-14 + 1e-300; return {-y + e, y + e}; }
static inline I incr(fun1 f, I a) { I p = widen(near1(f, lo(a))), q = widen(near1(f, hi(a))); return {p.m, q.u}; }
static inline I atani(I a) { return incr(atan, a); }
static inline I logi(I a) { if (!(lo(a) > 0)) { g_bad++; return {INFINITY, INFINITY}; } return incr(log, a); }
static inline I atanhi(I a) { if (!(lo(a) > -1 && hi(a) < 1)) { g_bad++; return {INFINITY, INFINITY}; } return incr(atanh, a); }
static inline I sinhi(I a) { return incr(sinh, a); }
static inline I coshi(I a) { double g = mag(a), s = mig(a); return {widen(near1(cosh, s)).m, widen(near1(cosh, g)).u}; }
static const I PIi = {-3.141592653589793, 3.1415926535897936};
// sin(pi x), cos(pi x) for x inside [-1, 1]
static inline I sinpi(I x) {
  if (!(lo(x) >= -1.0000001 && hi(x) <= 1.0000001)) { g_bad++; return iv(-1, 1); }
  I a = widen(near1(sin, lo(x) * 3.141592653589793)), b = widen(near1(sin, hi(x) * 3.141592653589793)); I r = hull(a, b);
  r.m += 1e-14; r.u += 1e-14;                                                 // the rounding of pi x
  if (lo(x) <= .5 && hi(x) >= .5) r.u = mx(r.u, 1.);
  if (lo(x) <= -.5 && hi(x) >= -.5) r.m = mx(r.m, 1.);
  return r;
}
static inline I cospi(I x) {
  if (!(lo(x) >= -1.0000001 && hi(x) <= 1.0000001)) { g_bad++; return iv(-1, 1); }
  I a = widen(near1(cos, lo(x) * 3.141592653589793)), b = widen(near1(cos, hi(x) * 3.141592653589793)); I r = hull(a, b);
  r.m += 1e-14; r.u += 1e-14;
  if (lo(x) <= 0 && hi(x) >= 0) r.u = mx(r.u, 1.);
  if (hi(x) >= 1 || lo(x) <= -1) r.m = mx(r.m, 1.);
  return r;
}
struct C { I re, im; };
static inline C cx(I a) { return {a, iv(0)}; }
static inline C cx(double a, double b) { return {iv(a), iv(b)}; }
static inline C operator+(C a, C b) { return {a.re + b.re, a.im + b.im}; }
static inline C operator-(C a, C b) { return {a.re - b.re, a.im - b.im}; }
static inline C operator-(C a) { return {-a.re, -a.im}; }
static inline C operator*(C a, C b) { return {a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re}; }
static inline C operator*(C a, I b) { return {a.re * b, a.im * b}; }
static inline C operator*(I b, C a) { return a * b; }
static inline C operator*(C a, double b) { return {a.re * b, a.im * b}; }
static inline C operator*(double b, C a) { return a * b; }
static inline C operator+(C a, I b) { return {a.re + b, a.im}; }
static inline C operator+(I b, C a) { return a + b; }
static inline C operator+(C a, double b) { return {a.re + iv(b), a.im}; }
static inline C operator+(double b, C a) { return a + b; }
static inline C operator-(C a, I b) { return {a.re - b, a.im}; }
static inline C operator-(I b, C a) { return {b - a.re, -a.im}; }
static inline C operator-(C a, double b) { return {a.re - iv(b), a.im}; }
static inline C operator-(double b, C a) { return {iv(b) - a.re, -a.im}; }
static inline C sqr(C a) { return {sqr(a.re) - sqr(a.im), 2. * (a.re * a.im)}; }
static inline I norm(C a) { return sqr(a.re) + sqr(a.im); }
static inline C inv(C a) { I n = inv(norm(a)); return {a.re * n, -(a.im * n)}; }
static inline C operator/(C a, C b) { return a * inv(b); }
static inline C operator/(C a, I b) { I i = inv(b); return {a.re * i, a.im * i}; }
static inline double cmag(C a) { return sqrti(norm(a)).u; }
static inline double cmig(C a) { return lo(sqrti(norm(a))); }
// argument of a complex interval in the open upper half plane, in (0, pi)
static inline I arg_up(C a) {
  if (!(lo(a.im) > 0)) { g_bad++; return iv(0, 4); }
  // pi/2 - atan(re/im): falls with re/im
  I q = a.re / a.im; I r = PIi * iv(.5) - atani(q); return r;
}
