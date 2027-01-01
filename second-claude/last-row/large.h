// All sizes m >= 5000 at once, eps = 1/m in (0, 1/5000]: the functions with rigorous bounds.  Written from the text and from my own derivation, not from rig.py.
//   y(nu) = m rho = (1 + xi eps)(a0 - b0 xi^2 eps^2) + beta nu/(nu^2-16) + delta_nu,   nu = xi (m odd) or 1 - xi (m even)
//   Lam(t) = 1 + sum_s (1 - s eps) y/(s - t),  f = 1 - Lam(t) Lam(-t),  poles s = xi (type E) or xi - 1 (type O)
#pragma once
#include "iv.h"
#include <complex>
#include <vector>
#include <cstring>
#include <ctime>
typedef std::complex<double> cd;
using std::vector;
static const int LOC[8] = {1, -1, 3, -3, 5, -5, 7, -7};
// the family, in thousandths: beta, d-3, d5, d-5, d7, d-7   [parity][P0, P1, P2]
static int FAM[2][3][6] = {{{3011, -537, -1112, 718, -569, 173}, {-72, 157, 21, -43, -12, -11}, {111, -10, 90, 126, -257, 6}}, {{-3080, 3213, 3035, 309, 901, -438}, {144, 76, -81, 207, -21, 33}, {-421, 289, 29, -518, 187, -125}}};
static const int KNOWN[6] = {2, 6, 7, 8, 9, 10}, FREE[5] = {0, 1, 3, 4, 5};      // order of the numbers: a0, b0, beta, d1, d-1, d3, d-3, d5, d-5, d7, d-7
// ------------------------------------------------------------------------------------------------ the five conditions E1..E5
struct DI { I v, d; };                                                             // a function of eps and its derivative
static inline DI operator+(DI a, DI b) { return {a.v + b.v, a.d + b.d}; }
static inline DI operator-(DI a, DI b) { return {a.v - b.v, a.d - b.d}; }
static inline DI operator-(DI a) { return {-a.v, -a.d}; }
static inline DI operator*(DI a, DI b) { return {a.v * b.v, a.d * b.v + a.v * b.d}; }
static inline DI operator*(DI a, double b) { return {a.v * b, a.d * b}; }
static inline DI operator*(double b, DI a) { return a * b; }
static inline DI operator/(DI a, double b) { return {a.v / b, a.d / b}; }
static inline DI operator+(DI a, double b) { return {a.v + b, a.d}; }
static inline DI operator+(double b, DI a) { return a + b; }
static inline DI operator-(DI a, double b) { return {a.v - b, a.d}; }
static inline DI operator-(double b, DI a) { return {b - a.v, -a.d}; }
static inline DI inv(DI a) { I i = inv(a.v); return {i, -(a.d * sqr(i))}; }
static inline DI operator/(DI a, DI b) { return a * inv(b); }
static inline DI sqr(DI a) { return {sqr(a.v), 2. * (a.v * a.d)}; }
static inline void setc(I &a, I c) { a = c; }
static inline void setc(DI &a, I c) { a = {c, iv(0)}; }
template <class T> struct RowsT { T r[5][11], y1[11], ym[11]; };                    // E1, E2, E3, E5, K2 = eps^3 sum nu^2 y;  y(1), y(-1)
typedef RowsT<I> Rows;
template <class T> static RowsT<T> rows(int odd, T e) {
  RowsT<T> R; T e2 = sqr(e), e3 = e2 * e, e4 = sqr(e2), z; setc(z, iv(0)); T a = 1. + e, b = 1. + 2. * e;
  if (odd) {
    T i4 = inv(1. - 4. * e2), i16 = inv(1. - 16. * e2); T S1 = -(e * .125) * (2. + 4. * i4 + 2. * i16), P = -e * (1. + 2. * i4), Q = e * (1. + 2. * i4 + 2. * i16);
    T r0[3] = {a, -(a * b) / 3., e2 * i16}, r1[3] = {a * b / 3., -(a * b * (3. + 6. * e - 4. * e2)) / 15., e + 16. * (e2 * S1)}, r2[3] = {a, -(e + (1. + 2. * e2) / 3.), S1};
    T r3[3] = {1. - e * b, -((1. + 2. * e2) / 3. + 3. * (e * b) - 4. * (e3 * b)), P * .25 - Q / 12. + e / 6.}, r4[3] = {r1[0], r1[1], e2 + 16. * (e4 * i16)};
    for (int k = 0; k < 3; k++) { R.r[0][k] = r0[k]; R.r[1][k] = r1[k]; R.r[2][k] = r2[k]; R.r[3][k] = r3[k]; R.r[4][k] = r4[k]; }
  } else {
    T i1 = inv(1. - e2), i9 = inv(1. - 9. * e2), one; setc(one, iv(-1)); T S1 = -(e * .5) * (i9 + i1), H = -2. * (e * i1), P = -2. * (e * (i9 + i1)), c = 1. - e2;
    T r0[3] = {a, -(a * b) / 3., z}, r1[3] = {a * b / 3., -(a * b * (3. + 6. * e - 4. * e2)) / 15., -e - 16. * (e2 * S1)}, r2[3] = {one, e * (2. + 3. * e) + c / 3., S1};
    T r3[3] = {-1. - 2. * (e / a), c / 3. + e2 + 2. * (e3 / a), P / 3. - H / 6.}, r4[3] = {a * c / 3., -((1. + 3. * e) * c * (3. - 7. * e2) / 15. + e2 * a * c / 3.), z};
    for (int k = 0; k < 3; k++) { R.r[0][k] = r0[k]; R.r[1][k] = r1[k]; R.r[2][k] = r2[k]; R.r[3][k] = r3[k]; R.r[4][k] = r4[k]; }
  }
  for (int i = 0; i < 8; i++) { double v = LOC[i], xi = odd ? v : 1 - v; R.r[0][3 + i] = e; R.r[1][3 + i] = xi * e2; setc(R.r[2][3 + i], ratio(1, v)); setc(R.r[3][3 + i], ratio(1, v - 2)); R.r[4][3 + i] = (v * v) * e3; }
  for (int k = 0; k < 11; k++) R.y1[k] = R.ym[k] = z;
  if (odd) { R.y1[0] = a; R.y1[1] = -(a * e2); R.ym[0] = 1. - e; R.ym[1] = -((1. - e) * e2); } else { setc(R.y1[0], iv(1)); R.ym[0] = b; R.ym[1] = -4. * (b * e2); }
  setc(R.y1[2], ratio(-1, 15)); setc(R.ym[2], ratio(1, 15)); setc(R.y1[3], iv(1)); setc(R.ym[4], iv(1)); return R;
}
// M W = R for K right hand sides, verified:  |W - W0| <= |Y (R - M W0)| / (1 - |1 - Y M|)
template <int K> static bool solve5(const I M[5][5], const I R[5][K], I W[5][K]) {
  double A[5][10]; for (int i = 0; i < 5; i++) for (int k = 0; k < 5; k++) { A[i][k] = mid(M[i][k]); A[i][5 + k] = i == k; }
  for (int i = 0; i < 5; i++) { int b = i; for (int k = i; k < 5; k++) if (std::fabs(A[k][i]) > std::fabs(A[b][i])) b = k; for (int k = 0; k < 10; k++) std::swap(A[i][k], A[b][k]); double v = A[i][i]; for (int k = 0; k < 10; k++) A[i][k] /= v; for (int l = 0; l < 5; l++) if (l != i) { double w = A[l][i]; for (int k = 0; k < 10; k++) A[l][k] -= w * A[i][k]; } }
  double q = 0, qq[5]; for (int i = 0; i < 5; i++) { double s = 0; for (int k = 0; k < 5; k++) { I v = iv(i == k); for (int l = 0; l < 5; l++) v = v - iv(A[i][5 + l]) * M[l][k]; s += mag(v); } qq[i] = s; q = mx(q, s); }
  if (!(q < .9)) return false;
  double g = 1. / -(q - 1.);
  for (int c = 0; c < K; c++) {
    double w0[5]; for (int i = 0; i < 5; i++) { w0[i] = 0; for (int l = 0; l < 5; l++) w0[i] += A[i][5 + l] * mid(R[l][c]); }
    I res[5]; for (int l = 0; l < 5; l++) { res[l] = R[l][c]; for (int k = 0; k < 5; k++) res[l] = res[l] - M[l][k] * w0[k]; }
    double er = 0, ei[5]; for (int i = 0; i < 5; i++) { I v = iv(0); for (int l = 0; l < 5; l++) v = v + iv(A[i][5 + l]) * res[l]; ei[i] = mag(v); er = mx(er, ei[i]); }
    for (int i = 0; i < 5; i++) W[i][c] = iv(w0[i]) + ball(ei[i] + qq[i] * (er * g));           // each number with its own error:  e_i <= |Y res|_i + |(1 - Y M)_i| max e
  }
  return true;
}
// every number is z[k][0] + p1 z[k][1] + p2 z[k][2] for (p1, p2, eps) in the cell;  lam is the fixed point
struct Con { I z[11][3], lam, lamnew, dphi; bool ok; I at(int k, I p1, I p2) const { return z[k][0] + p1 * z[k][1] + p2 * z[k][2]; } };
static const I LAM0 = {-2.2, 2.3};
static Con constants(int odd, I p1, I p2, I e, int it = 4) {
  Con c; c.ok = false; Rows R = rows<I>(odd, e); double sg = odd ? 1 : -1; I c2 = inv(1. - sqr(e)); c.lam = LAM0; for (int j = 0; j < 6; j++) for (int h = 0; h < 3; h++) c.z[KNOWN[j]][h] = ratio(FAM[odd][h][j], 1000);
  for (int n = 0; n < it; n++) {
    const I *row[5] = {R.r[0], R.r[1], R.r[2], nullptr, R.r[3]}; I r4[11]; for (int k = 0; k < 11; k++) r4[k] = R.ym[k] - c.lam * R.y1[k]; row[3] = r4;
    I M[5][5], B[5][3], W[5][3]; I right[5] = {iv(1), (1. + 2. * e) * .25, iv(-1), iv(0), c.lam - (1. - (2 * sg) * e) * c2};
    for (int i = 0; i < 5; i++) { for (int k = 0; k < 5; k++) M[i][k] = row[i][FREE[k]]; for (int h = 0; h < 3; h++) { B[i][h] = h ? iv(0) : right[i]; for (int j = 0; j < 6; j++) B[i][h] = B[i][h] - row[i][KNOWN[j]] * c.z[KNOWN[j]][h]; } }
    if (!solve5<3>(M, B, W)) return c;
    for (int k = 0; k < 5; k++) for (int h = 0; h < 3; h++) c.z[FREE[k]][h] = W[k][h];
    I K2[3]; for (int h = 0; h < 3; h++) { K2[h] = iv(0); for (int k = 0; k < 11; k++) K2[h] = K2[h] + R.r[4][k] * c.z[k][h]; }
    c.lamnew = 4. * (1. + sqr(iv(sg * .25) + e * .5) - 2. * (K2[0] + p1 * K2[1] + p2 * K2[2])) * c2;
    if (n == 0) {                                                                // d Phi / d lam over LAM0:  M w' = (0, 0, 0, y(1), 1)
      I y1 = iv(0); for (int k = 0; k < 11; k++) y1 = y1 + R.y1[k] * c.at(k, p1, p2); I B1[5][1] = {{iv(0)}, {iv(0)}, {iv(0)}, {y1}, {iv(1)}}, W1[5][1]; if (!solve5<1>(M, B1, W1)) return c;
      I s = iv(0); for (int k = 0; k < 5; k++) s = s + R.r[4][FREE[k]] * W1[k][0]; c.dphi = -8. * (s * c2);
    }
    c.lam = meet(c.lam, c.lamnew); if (!(lo(c.lam) <= hi(c.lam))) return c;
  }
  c.ok = true; return c;
}
// the eleven numbers over a cell as  z0 + dz1 (p1 - m1) + dz2 (p2 - m2) + dze (eps - me):  z0 at the middle, derivatives enclosed over the whole cell (implicit differentiation)
struct Lin { I z0[11], dz[11][3]; bool ok; };
static Lin linear(int odd, I p1, I p2, I e, const Con &c) {                         // c = constants(odd, p1, p2, e)
  Lin L; L.ok = false; if (!c.ok) return L; double m1 = mid(p1), m2 = mid(p2), me = mid(e); Con t = constants(odd, iv(m1), iv(m2), iv(me)); if (!t.ok) return L; for (int k = 0; k < 11; k++) L.z0[k] = t.at(k, iv(m1), iv(m2));
  RowsT<DI> R = rows<DI>(odd, DI{e, iv(1)}); double sg = odd ? 1 : -1; I z[11], c2 = inv(1. - sqr(e)); for (int k = 0; k < 11; k++) z[k] = c.at(k, p1, p2);
  I M[5][5], B[5][4], X[5][4]; const DI *row[5] = {R.r[0], R.r[1], R.r[2], nullptr, R.r[3]}; DI r4[11]; for (int k = 0; k < 11; k++) r4[k] = R.ym[k] - DI{c.lam, iv(0)} * R.y1[k]; row[3] = r4;     // lam held fixed here
  DI right[5] = {{iv(1), iv(0)}, {(1. + 2. * e) * .25, iv(.5)}, {iv(-1), iv(0)}, {iv(0), iv(0)}, DI{iv(0), iv(0)} - (1. - (2 * sg) * DI{e, iv(1)}) * inv(1. - sqr(DI{e, iv(1)}))};
  I y1 = iv(0); for (int k = 0; k < 11; k++) y1 = y1 + R.y1[k].v * z[k];
  for (int i = 0; i < 5; i++) {
    for (int k = 0; k < 5; k++) M[i][k] = row[i][FREE[k]].v;
    for (int h = 0; h < 2; h++) { B[i][h] = iv(0); for (int j = 0; j < 6; j++) B[i][h] = B[i][h] - row[i][KNOWN[j]].v * ratio(FAM[odd][h + 1][j], 1000); }          // p1, p2
    B[i][2] = right[i].d; for (int k = 0; k < 11; k++) B[i][2] = B[i][2] - row[i][k].d * z[k];                                                                     // eps
    B[i][3] = i == 3 ? y1 : iv(i == 4);                                                                                                                              // lam
  }
  if (!solve5<4>(M, B, X)) return L;
  auto K = [&](int h) { I v = iv(0); for (int k = 0; k < 5; k++) v = v + R.r[4][FREE[k]].v * X[k][h]; return v; };                                                   // K2 along X[.][h]
  I den = 1. + 8. * (K(3) * c2), g[3];                                               // 1 - Phi_w X_lam
  for (int h = 0; h < 2; h++) { I v = K(h); for (int j = 0; j < 6; j++) v = v + R.r[4][KNOWN[j]].v * ratio(FAM[odd][h + 1][j], 1000); g[h] = -8. * (v * c2); }
  I v = K(2); for (int k = 0; k < 11; k++) v = v + R.r[4][k].d * z[k]; g[2] = (4. * (iv(sg * .25) + e * .5) - 8. * v) * c2 + c.lam * (2. * e * c2);
  if (!(lo(den) > 0)) return L;
  for (int h = 0; h < 3; h++) { I dl = g[h] / den; for (int k = 0; k < 11; k++) L.dz[k][h] = iv(0); for (int k = 0; k < 5; k++) L.dz[FREE[k]][h] = X[k][h] + dl * X[k][3]; if (h < 2) for (int j = 0; j < 6; j++) L.dz[KNOWN[j]][h] = ratio(FAM[odd][h + 1][j], 1000); }
  L.ok = true; return L;
}
// ------------------------------------------------------------------------------------------------ the two sides
struct Side { bool E; int two; double sg; int q[2], s[8]; };                       // two = 0: side I (gaps 2,4,..), 1: side II (gaps 1,3,..)
static Side side(int odd, int two) {
  Side S; S.two = two; S.E = (two == 0) == (odd == 1); S.sg = odd ? 1 : -1;
  if (two == 0) { S.q[0] = 4; S.q[1] = -4; } else if (odd) { S.q[0] = 3; S.q[1] = -5; } else { S.q[0] = -3; S.q[1] = 5; }
  for (int i = 0; i < 8; i++) { int v = LOC[i]; S.s[i] = S.E ? (odd ? v : 1 - v) : (odd ? v - 1 : -v); } return S;
}
static inline I S2of(const Side &S, I e) {                                         // sum over s > M of 2/s^2, s = M+2, M+4, ..;   M+2 = m (E) or m+1 (O)
  if (S.E) return {(e + sqr(e)).m, (e / (1. - e)).u}; I f = e / (1. + e); return {(f + sqr(f)).m, e.u};
}
// ------------------------------------------------------------------------------------------------ jets: a function of t with its first and second derivative
struct J { C v, d, h; };
static const C C0 = {iv(0), iv(0)};
static inline J jc(I a) { return {cx(a), C0, C0}; }
static inline J operator+(J a, J b) { return {a.v + b.v, a.d + b.d, a.h + b.h}; }
static inline J operator-(J a, J b) { return {a.v - b.v, a.d - b.d, a.h - b.h}; }
static inline J operator-(J a) { return {-a.v, -a.d, -a.h}; }
static inline J operator*(J a, J b) { return {a.v * b.v, a.d * b.v + a.v * b.d, a.h * b.v + 2. * (a.d * b.d) + a.v * b.h}; }
static inline J operator*(J a, I b) { return {a.v * b, a.d * b, a.h * b}; }
static inline J operator+(J a, I b) { return {a.v + b, a.d, a.h}; }
static inline J operator+(J a, double b) { return {a.v + b, a.d, a.h}; }
static inline J operator-(J a, double b) { return {a.v - b, a.d, a.h}; }
static inline J operator-(double b, J a) { return {b - a.v, -a.d, -a.h}; }
static inline J inv(J a) { C i = inv(a.v), i2 = sqr(i), d = -(a.d * i2); return {i, d, -(a.h * i2) + 2. * (sqr(a.d) * i2 * i)}; }
static inline C cball(double r) { return {ball(r), ball(r)}; }
// T(z) = (pi/2) tan(pi z/2)/z = 2/(1-z^2) + 2 sum over odd n >= 3 of 1/(n^2 - z^2)
static const int KT = 14; static I CK[KT + 1];
__attribute__((noinline)) static void init_T() {
  for (int k = 0; k <= KT; k++) {
    if (k == 0) { CK[0] = sqr(PIi) * .25 - 2.; continue; }
    int s = 2 * k + 2; const int N = 201; I a = iv(0); for (int n = 3; n < N; n += 2) { I w = ratio(1, n), p = iv(1); for (int j = 0; j < s; j++) p = p * w; a = a + p; }
    I w = ratio(1, N), v = ratio(1, N - 1), p = iv(1), r = iv(1); for (int j = 0; j < s - 1; j++) { p = p * w; r = r * v; }                    // the rest lies between half of the integrals from N and from N-1
    a = a + I{(p / (2. * (s - 1))).m, (r / (2. * (s - 1))).u}; CK[k] = 2. * a;
  }
}
static J tanq(J z) {                                                                // only for dz/dt = 1
  J w = z * z; double W = cmag(w.v); if (!(W < 2)) { g_bad++; C q = cball(INFINITY); return {q, q, q}; }
  J s = jc(CK[KT - 1]); for (int k = KT - 2; k >= 0; k--) s = s * w + CK[k];
  // the terms k >= KT:  c_k <= c_KT/9^(k-KT);  derivatives 2 k z^(2k-1), 2 k (2k-1) z^(2k-2)
  double x = W / 9, g = 1. / -(x - 1.), p = 1; for (int j = 0; j < KT - 1; j++) p *= W; double c = hi(CK[KT]); double r0 = c * p * W * g, r1 = 2 * cmag(z.v) * KT * c * p * g * g, r2 = 8. * KT * KT * c * p * g * g * g;
  s.v = s.v + cball(r0); s.d = s.d + cball(r1); s.h = s.h + cball(r2); return s + inv(1. - w) * iv(2);
}
// ------------------------------------------------------------------------------------------------ the 11 functions that multiply a0, b0, beta, delta in Lam, near the gap with centre c (c may be negative)
static void basis(const Side &S, int c, C t, I e, J b[11]) {
  J T = {t, cx(iv(1)), C0}, y = T * e, z = T - (double)c, TZ = tanq(z), L = z * TZ, y2 = y * y; I e2 = sqr(e), s2 = S2of(S, e), e3 = e2 * e / ((1. - e) * sqr(1. - e)); double s4 = hi(e3 / 6.);      // s4 >= sum over s > M of 1/s^4
  double w = hi(norm(t) * e2), g = 1. / -(w - 1.); C b0 = cball(w * g) + 1., b1 = cball((3 * w + w * w) * g * g) + 1.; J om = {t * s2 * b0, s2 * b1, cball(4 * cmag(t) * (3 + w) * g * g * g * s4)}; J l = L - om;
  J Ba, Bb, Aa, Ab; I th = (1. - e2) / 3.;
  if (S.E) { Ba = 1. - y2; Bb = -(Ba * y2); Aa = -(y * (1. - e)); Ab = y * (1. - e) * (y2 + ((1. - 2. * e) / 3. - 1.)); }
  else { J ye = y + e; Ba = (1. - y) * (ye + 1.); Bb = -(Ba * (ye * ye)); Aa = -ye; Ab = jc(e * (e2 - 2. - 2. * e)) + y * (3. * e2 - 1. - e) + (y + 3. * e) * (y2 + th); }
  b[0] = Aa + Ba * l; b[1] = Ab + Bb * l; J sum = jc(iv(0));
  for (int q : S.q) {
    J Tq = q == c ? TZ : L * inv(T - (double)q);
    C zz = {hull(t.re, iv(q)), hull(t.im, iv(0))}; double zm = cmag(zz), w1 = hi(norm(zz) * e2), h = 1. / -(w1 - 1.); C o0 = zz * s2 * (cball(w1 * h) + 1.), o1 = s2 * (cball((3 * w1 + w1 * w1) * h * h) + 1.);
    // divided difference of phi(z) = (1 - z eps) om(z) between q and t: a mean of the first derivative of phi;  its own derivatives are at most sup|phi_2|/2 and sup|phi_3|/3 (phi_n: n-th derivative)
    double u = zm * hi(e), v = 1. / -(u - 1.), o2 = 4 * zm * (3 + w1) * h * h * h * s4, o3 = 12 * s4 * v * v * v * v, d2 = 2 * hi(e) * cmag(o1) + (1 + u) * o2, d3 = 3 * hi(e) * o2 + (1 + u) * o3; J DD = {(1. - zz * e) * o1 - o0 * e, cball(.5 * d2), cball(d3 / 3)};
    sum = sum + (1. - y) * Tq - DD;
  }
  b[2] = sum * iv(.5 * S.sg);
  for (int i = 0; i < 8; i++) b[3 + i] = inv((double)S.s[i] - T) * (1. - (double)S.s[i] * e);
}
// ------------------------------------------------------------------------------------------------ a cell and the root in one of the first gaps
struct Cell { I p1, p2, e; Con c; Lin l; double m[3]; I d[3]; bool ok; I at(int k) const { return meet(l.z0[k] + l.dz[k][0] * d[0] + l.dz[k][1] * d[1] + l.dz[k][2] * d[2], c.at(k, p1, p2)); } };
static Cell cell(int odd, I p1, I p2, I e) {
  Cell k; k.p1 = p1; k.p2 = p2; k.e = e; k.c = constants(odd, p1, p2, e); k.l = linear(odd, p1, p2, e, k.c); k.m[0] = mid(p1); k.m[1] = mid(p2); k.m[2] = mid(e); k.d[0] = p1 - k.m[0]; k.d[1] = p2 - k.m[1]; k.d[2] = e - k.m[2]; k.ok = k.c.ok && k.l.ok; return k;
}
static void lamj(const Side &S, const Cell &k, int c, C t, J L[4]) { J b[11]; basis(S, c, t, k.e, b); L[0] = jc(iv(1)); for (int i = 0; i < 11; i++) L[0] = L[0] + b[i] * k.l.z0[i]; for (int h = 0; h < 3; h++) { L[h + 1] = jc(iv(0)); for (int i = 0; i < 11; i++) L[h + 1] = L[h + 1] + b[i] * k.l.dz[i][h]; } }
static C fval(const Side &S, const Cell &k, int c, C t) {                           // f at t for the whole cell, centred form
  J P[4], Q[4]; lamj(S, k, c, t, P); lamj(S, k, -c, -t, Q); C p = P[0].v, q = Q[0].v, r = 1. - p * q, dp = C0, dq = C0; for (int h = 1; h < 4; h++) { r = r - (P[h].v * q + Q[h].v * p) * k.d[h - 1]; dp = dp + P[h].v * k.d[h - 1]; dq = dq + Q[h].v * k.d[h - 1]; } return r - dp * dq;
}
static void full(const Side &S, const Cell &k, int c, C t, J &p, J &q) { J P[4], Q[4]; lamj(S, k, c, t, P); lamj(S, k, -c, -t, Q); p = P[0]; q = Q[0]; for (int h = 1; h < 4; h++) { p = p + P[h] * k.d[h - 1]; q = q + Q[h] * k.d[h - 1]; } }
static C fder(const Side &S, const Cell &k, int c, C t) { J p, q; full(S, k, c, t, p, q); return p.v * q.d - p.d * q.v; }                       // f' on the box t for the whole cell
static C fder2(const Side &S, const Cell &k, int c, C t) { J p, q; full(S, k, c, t, p, q); return 2. * (p.d * q.d) - p.v * q.h - p.h * q.v; }     // the second derivative of f
static cd cmid(C a) { return cd(mid(a.re), mid(a.im)); }
// ordinary Newton iteration at the middle of the cell, only for a starting point
static cd rough(const Side &S, const Cell &k0, int c, cd t, bool &ok) {
  ok = false; for (int n = 0; n < 40; n++) {
    C T = cx(t.real(), t.imag()); J p, q; full(S, k0, c, T, p, q);
    cd f = cmid(1. - p.v * q.v), d = cmid(p.v * q.d - p.d * q.v), s = f / d; if (!std::isfinite(s.real() + s.imag())) return t; double l = .4 * mx(std::fabs(t.imag()), 1e-6); if (std::abs(s) > l) s *= l / std::abs(s); t -= s;
    if (std::abs(s) < 1e-13 * c) { ok = t.imag() * c > 1e-3 && std::fabs(t.real() - c) < 1; return t; }
    if (std::fabs(t.real() - c) > 1.3 || std::fabs(t.imag()) > 1.2) return t;
  }
  return t;
}
static cd start(const Side &S, const Cell &k0, int c, bool &ok) {
  const cd st[] = {{.3, .3}, {.1, .2}, {0, .1}, {.3, .1}, {-.3, .1}, {.6, .05}, {-.6, .05}, {0, .4}, {.05, .02}, {.3, .01}, {-.3, .02}, {.8, .02}, {-.8, .1}, {.5, .3}, {.1, .005}, {.2, .005}};
  for (cd s : st) { cd t = rough(S, k0, c, (double)c + s, ok); if (ok) return t; } return NAN;
}
struct Root { bool ok; C T; };
// for every (p1, p2, eps) in the cell there is exactly one root in the box T (contraction of T into itself), and T lies in the gap, above the real line
static Root root(const Side &S, const Cell &k, int c, cd t0) {
  Root r; r.ok = false; if (!k.ok || !std::isfinite(t0.real() + t0.imag())) return r; long bad = g_bad; C T0 = cx(t0.real(), t0.imag()); C F0 = fval(S, k, c, T0), D0 = fder(S, k, c, T0); cd d = cmid(D0), yy = 1. / d; C Y = cx(yy.real(), yy.imag()), st = Y * F0, E0 = 1. - Y * D0; double rad = 1.15 * cmag(st) + 1e-13 * c;
  for (int n = 0; n < 5; n++, rad *= 1.3) {
    if (g_bad != bad || !(rad < .5)) break;
    C B = cball(rad), T = T0 + B; if (!(lo(T.re) > c - 1 && hi(T.re) < c + 1)) break;
    C H = fder2(S, k, c, T), N = T0 - st + (E0 - Y * H * B) * B;                       // f'(t) = f'(t0) + a mean of f'' times (t - t0)
    if (lo(N.re) > lo(T.re) && hi(N.re) < hi(T.re) && lo(N.im) > lo(T.im) && hi(N.im) < hi(T.im)) { r.T = N; r.ok = g_bad == bad && lo(N.im) > 0 && lo(N.re) > c - 1 && hi(N.re) < c + 1; if (r.ok) return r; break; }
  }
  g_bad = bad; return r;
}
static inline I theta(C t) { return arg_up(sqr(t) - 1.); }                          // the angle of t^2 - 1
// ------------------------------------------------------------------------------------------------ the far gaps
// numbers with a scaled imaginary part: the number is re + i del im with 0 <= del^2 <= DD2 (DD2 = [1,1]: ordinary complex intervals)
struct Z { I re, im; };
static thread_local I DD2 = {-1, 1};
static inline Z zr(I a) { return {a, iv(0)}; }
static inline Z operator+(Z a, Z b) { return {a.re + b.re, a.im + b.im}; }
static inline Z operator-(Z a, Z b) { return {a.re - b.re, a.im - b.im}; }
static inline Z operator-(Z a) { return {-a.re, -a.im}; }
static inline Z operator*(Z a, Z b) { return {a.re * b.re - DD2 * (a.im * b.im), a.re * b.im + a.im * b.re}; }
static inline Z operator*(Z a, I b) { return {a.re * b, a.im * b}; }
static inline Z operator+(Z a, I b) { return {a.re + b, a.im}; }
static inline Z operator+(double b, Z a) { return {a.re + b, a.im}; }
static inline Z operator-(double b, Z a) { return {b - a.re, -a.im}; }
static inline Z zsqr(Z a) { return {sqr(a.re) - DD2 * sqr(a.im), 2. * (a.re * a.im)}; }
static inline I zn(Z a) { return sqr(a.re) + DD2 * sqr(a.im); }
static inline Z zinv(Z a) { I n = inv(zn(a)); return {a.re * n, -(a.im * n)}; }
static inline double zmag(Z a) { return sqrti(zn(a)).u; }
static inline double zmig(Z a) { return lo(sqrti(zn(a))); }
struct Num { I a0, b0, bh, d[8]; };                                                 // the numbers over a cell in p; bh = +-beta
static Num numbers(const Side &S, const Cell &k) { Num n; n.a0 = k.at(0); n.b0 = k.at(1); n.bh = k.at(2) * S.sg; for (int i = 0; i < 8; i++) n.d[i] = k.at(3 + i); return n; }
struct Far { bool ok; double q; I kr; double kb; };                                 // q: bound for |Im t*|;  kr, kb: the real part of kappa and a bound for its imaginary part
static double height(double a, double b, double eta0, double eta1) {                // sup of (1/pi) atanh(2 eta b/(eta^2 + a^2 + b^2)), a = smallest |real part|, b = largest imaginary part
  double r2 = -((-eta0) * eta0 + (-a) * a), de = -(((-eta0) * eta0 + (-a) * a) + (-b) * b), x;    // r2 <= eta^2 + a^2,  de <= eta^2 + a^2 + b^2
  if (b * b <= r2) x = 2 * eta1 * b / de;                                            // grows with b as long as b^2 <= eta^2 + a^2
  else { double l = lo(sqrti(iv(r2))); if (!(l > 0)) return INFINITY; x = eta1 / l; }   // otherwise at most eta/sqrt(eta^2 + a^2) for every b
  if (!(x < 1)) return INFINITY;
  return hi(atanhi(iv(0, x)) / PIi);
}
static void shared(const Num &n, const Side &S, Z u, Z y, I e, Z &hh, Z &Eo, Z &Ee, Z &R2, Z &Sq) {
  Z su = zr(iv(0)), sm = zr(iv(0)); I e2 = sqr(e), s2 = S2of(S, e); double w = hi(25. * e2), g = 1. / -(w - 1.); Z y2 = zsqr(y), u2 = zsqr(u); R2 = Sq = zr(iv(0));
  for (int q : S.q) { su = su + zinv(1. - u * iv(q)); sm = sm + zinv(1. + u * iv(q)); I oq = (1. - (double)q * e) * (double)q * s2 * (1. + ball(w * g)); Z i = zinv(1. - u2 * iv(q * q)) * (n.bh * .5 * oq); R2 = R2 + i; Sq = Sq + i * iv(q); }
  for (int i = 0; i < 8; i++) { double s = S.s[i]; Z v = zinv(1. - u2 * iv(s * s)) * (n.d[i] * (1. - s * e)); R2 = R2 - v; Sq = Sq - v * iv(s); }
  hh = ((1. - y) * su + (1. + y) * sm) * (n.bh * .25); I th = (1. - e2) / 3.;
  if (S.E) { Eo = (y2 * n.b0 + (n.b0 * (1. - 2. * e) / 3. - n.a0 - n.b0)) * (1. - e); Ee = zr(iv(0)); }
  else { I a1 = n.a0 - n.b0 * e2, g1 = -(a1 + 2. * n.b0 * (1. + e)), g2 = -a1 - n.b0 * (1. + e) + 2. * n.b0 * e2; hh = hh + y2 * (y2 * (3. * n.b0) + g1); Eo = y2 * n.b0 + (g2 + n.b0 * th); Ee = y2 * (3. * n.b0) + (g1 + n.b0 * (1. - e2)); }
}
static const I TWOPI = {-0.6366197723675813, 0.6366197723675814};                    // 2/pi = 0.63661977236758134...  (a literal, because constants are set before the rounding mode)
// two charts for the far gaps (the numbers 1 and 3 as in last-row.md; chart 3 here begins at t eps = 0.299, so no chart 2 is needed)
// chart 1:  1/x = ur (0 allowed), x eps = yr <= about 0.3,  t = x + i tau with |tau| <= q0.   del = tau (ur^2 + eps)
static Far far1(const Num &n, const Side &S, I ur, I yr, I e, double q0) {
  Far F; F.ok = false; F.q = INFINITY; long bad = g_bad; I ur2 = sqr(ur), sc = ur2 + e; double d1 = q0 * hi(sc); DD2 = {0, d1 * d1}; I sh = inv(1. + I{0, q0 * q0} * ur2);
  I iu = iv(0, 1), iy = iv(0, 1); if (lo(ur) > 0) { iu = meet(iu, inv(1. + e / ur2)); } if (lo(e) > 0) iy = meet(iy, inv(1. + ur2 / e));   // ur^2/(ur^2+eps), eps/(ur^2+eps)
  Z u = {ur * sh, -(iu * sh)}, y = {yr, iy}, hh, Eo, Ee, R2, Sq; shared(n, S, u, y, e, hh, Eo, Ee, R2, Sq); Z y2 = zsqr(y);
  Z su = zr(iv(0)), sm = su; for (int q : S.q) { su = su + zinv(1. - u * iv(q)); sm = sm + zinv(1. + u * iv(q)); }
  Z ge; if (S.E) ge = (1. - y2) * (zr(n.a0) - y2 * n.b0); else { I a1 = n.a0 - n.b0 * sqr(e); ge = (zr(1. + e) - y2) * (zr(a1) - y2 * n.b0) + y2 * (2. * n.b0 * sqr(e)); }
  Z G = ge + u * ((1. - y) * su - (1. + y) * sm) * (n.bh * .25), h = u * hh, k1 = hh * Eo - G * Ee, k2 = hh * R2 - G * Sq, W = G * iv(2) - u * (y * k1 + u * k2), E1 = k1 * W, E2 = k2 * W - zsqr(hh);
  Z r = y * Eo + u * R2, s = u * (y * Ee + u * Sq), BB = (G - h) * (G + h), N = ((1. + s) * h - r * G) * zinv(BB);
  // om:  real part between atanh(y/(1+eps)) and atanh(y/(1-eps)), and |om(x+i tau) - om(x)| <= |tau| eps/((1-eps)(1 - (y/(1-eps))^2))
  I y0 = yr / (1. + e), y1 = yr / (1. - e); I or_ = {atanhi(y0).m, atanhi(y1).u}; double w1 = hi(iy * inv((1. - e) * (1. - sqr(y1)))); Z om = {or_ + ball(d1 * w1), ball(w1)};
  I tu = I{0, q0} * ur; double e1r = lo(E1.re), e2r = lo((1. - sqr(tu)) * E2.re + 2. * tu * I{d1, d1} * E2.im); if (!(e1r > 0 && e2r > 0 && lo(G.re) > mag(h.re) && lo(BB.re) > 0) || g_bad != bad) { g_bad = bad; return F; }
  I D = e * zmag(E1) + ur2 * zmag(E2); double root = hi(sqrti(I{mn(D.m, 0), D.u}) / iv(zmig(BB))); Z t = om + N; F.kr = TWOPI * t.re; F.kb = hi(TWOPI * iv(d1 * mag(t.im) + root)); double a = mx(0, -(hi(TWOPI * iv(root)) - mig(F.kr)));
  if (g_bad != bad) { g_bad = bad; return F; } if (!(F.kb < 1)) return F; F.q = height(a, F.kb, 1, 1); F.ok = true; return F;
}
static inline I xlogx(I h) {                                                        // -h log h on [h0, h1] inside [0, 1]
  double a = lo(h), b = hi(h); I p = a > 0 ? -(iv(a) * logi(iv(a))) : iv(0), q = b > 0 ? -(iv(b) * logi(iv(b))) : iv(0); I r = hull(p, q); if (a < .3679 && b > .3678) r.u = mx(r.u, .36787944117144245); return r;
}
static Z zsqrt(Z a, bool &ok) { if (!(lo(a.re) > 0)) { ok = false; return a; } I n = sqrti(zn(a)); I p = sqrti((n + a.re) * .5); return {p, a.im * inv(2. * p)}; }
// chart 3:  eta = 1 - x eps, k = eps/eta <= 1/2 (E) or 1 (O),  everything with the factor eta taken out
static Far far3(const Num &n, const Side &S, I et, I kr, I e, double q0) {
  Far F; F.ok = false; F.q = INFINITY; long bad = g_bad; DD2 = iv(1); et = meet(et, iv(0, 1)); I tau = ball(q0), yr = 1. - et; Z ze = {iv(1), tau * kr}, k = zinv(ze) * kr, eta = ze * et, y = {yr, tau * e}, iy = zinv(y), u = iy * e, hh, Eo, Ee, R2, Sq;
  shared(n, S, u, y, e, hh, Eo, Ee, R2, Sq); Z su = zr(iv(0)), sm = su; for (int q : S.q) { su = su + zinv(1. - u * iv(q)); sm = sm + zinv(1. + u * iv(q)); }
  Z koy = k * iy, P, Q; if (S.E) { Z g = zr(n.a0) - zsqr(y) * n.b0; P = (1. + y) * g; Q = P; } else { Z yp = y + e, ym = y + (-e); P = (1. + yp) * (zr(n.a0) - zsqr(yp) * n.b0); Q = (1. + y) * (1. + k) * (zr(n.a0) - zsqr(ym) * n.b0); }
  P = P + u * su * (n.bh * .5); Q = Q - (1. + y) * koy * sm * (n.bh * .5);
  Z G = (P + Q) * iv(.5), G0 = eta * G, k1 = hh * Eo - G0 * Ee, k2 = hh * R2 - G0 * Sq, W = G * iv(2) - k * k1 - koy * u * k2, E = k1 * W + koy * iy * (k2 * (eta * W) - zsqr(hh));
  Z r = y * Eo + u * R2, s = u * (y * Ee + u * Sq), BB = P * Q, iz = zinv(ze), N = ((1. + s) * koy * hh - r * G) * zinv(BB) * iz; bool ok = true; Z w = zsqrt(E * iz, ok); if (!ok || !(lo(P.re) > 0 && lo(Q.re) > 0) || g_bad != bad) { g_bad = bad; return F; }
  w = w * sqrti(I{mn(kr.m, 0), kr.u}) * zinv(BB) * iz;
  // eta om (eta real here), om between the two atanh, plus the part from tau
  I z = {(yr / (1. + e)).m, mn(1., (yr / (1. - e)).u)}, cor; if (S.E) cor = iv(0); else cor = {logi(1. + iv(hi(kr))).u, 0};
  if (S.E) cor = {0, hi(-logi(iv(lo(1. - kr))))}; double w1 = S.E ? hi(kr / ((1. - kr) * (1. + z))) : hi(kr / (1. + z)); I eo = .5 * (et * logi(1. + z) + xlogx(et) + et * cor); Z om = {eo + ball(q0 * w1 * hi(et)), ball(q0 * w1 * hi(et))};
  Z t = om + N; I re = t.re - w.im, im = t.im + w.re; if (g_bad != bad) { g_bad = bad; return F; }
  I A = TWOPI * re; double B = hi(TWOPI * iv(mag(im))); if (!(lo(A) > 0 || B < lo(et))) return F;
  F.kr = A; F.kb = B; F.q = height(mig(A), B, lo(et), hi(et)); F.ok = F.q < INFINITY; return F;
}
// ------------------------------------------------------------------------------------------------ kappa on a box of complex t, and the root as a fixed point of c + (2/pi) arctan kappa(t)
static C atanc(C k, bool &ok) {                                                     // arctan(a + i b), |b| < 1:  Re = (atan(a/(1-b)) + atan(a/(1+b)))/2,  Im = atanh(2b/(1+a^2+b^2))/2
  if (!(mag(k.im) < 1)) { ok = false; return k; } I b = k.im; I x = 2. * b / (1. + sqr(k.re) + sqr(b)); if (!(mag(x) < 1)) { ok = false; return k; } return {.5 * (atani(k.re / (1. - b)) + atani(k.re / (1. + b))), .5 * atanhi(x)};
}
static C kappa(const Num &n, const Side &S, C T, I e, bool &ok) {
  DD2 = iv(1); Z t = {T.re, T.im}, u = zinv(t), y = t * e, hh, Eo, Ee, R2, Sq; shared(n, S, u, y, e, hh, Eo, Ee, R2, Sq); Z y2 = zsqr(y), su = zr(iv(0)), sm = su; for (int q : S.q) { su = su + zinv(1. - u * iv(q)); sm = sm + zinv(1. + u * iv(q)); }
  Z ge; if (S.E) ge = (1. - y2) * (zr(n.a0) - y2 * n.b0); else { I a1 = n.a0 - n.b0 * sqr(e); ge = (zr(1. + e) - y2) * (zr(a1) - y2 * n.b0) + y2 * (2. * n.b0 * sqr(e)); }
  Z G = ge + u * ((1. - y) * su - (1. + y) * sm) * (n.bh * .25), h = u * hh, k1 = hh * Eo - G * Ee, k2 = hh * R2 - G * Sq, W = G * iv(2) - u * (y * k1 + u * k2), D = k1 * W * e + zsqr(u) * (k2 * W - zsqr(hh));
  Z r = y * Eo + u * R2, s = u * (y * Ee + u * Sq), ib = zinv((G - h) * (G + h)), N = ((1. + s) * h - r * G) * ib, w = zsqrt(D, ok) * ib; if (!ok) return T;
  I s2 = S2of(S, e); double m = hi(norm(T) * sqr(e)), g = 1. / -(m - 1.); C om = T * s2 * (cball(m * g) + 1.); return {TWOPI * (om.re + N.re - w.im), TWOPI * (om.im + N.im + w.re)};
}
static Root rootk(const Num &n, const Side &S, I e, int c, C T0) {                  // T0: a first guess (any box)
  Root r; r.ok = false; long bad = g_bad; C T = T0;
  for (int it = 0; it < 14; it++) {
    double rr = 1e-12 * c + .1 * mx(wid(T.re), wid(T.im)); C B = {T.re + ball(rr), T.im + ball(rr)}; if (!(lo(B.re) > c - 1.001 && hi(B.re) < c + 1.001)) break; bool ok = true; C k = kappa(n, S, B, e, ok); if (!ok || g_bad != bad) break; C a = atanc(k, ok); if (!ok || g_bad != bad) break; C N = {TWOPI * a.re + (double)c, TWOPI * a.im};
    if (it > 1 && lo(N.re) > lo(B.re) && hi(N.re) < hi(B.re) && lo(N.im) > lo(B.im) && hi(N.im) < hi(B.im)) { r.T = N; r.ok = lo(N.im) > 0 && lo(N.re) > c - 1 && hi(N.re) < c + 1; break; }
    T = it < 3 ? N : C{hull(N.re, T.re), hull(N.im, T.im)};
  }
  g_bad = bad; return r;
}
