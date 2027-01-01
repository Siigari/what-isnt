// Certificate for single sizes m: 2 x 2 x m x (2m-1) has an AME state.    ./single numbers.bin first last out.csv
// numbers.bin: for every size 22 doubles, m and the numbers a0, b0, beta, d1, d-1, d3, d-3, ... of numbers.npz (make_numbers.py).
//
// Everything rigorous is done with the ORIGINAL sums, no closed forms:
//   Phi(t) = sum rho_nu/(nu - t),  f(t) = 1 - (m^2 - t^2) Phi(t) Phi(-t),  poles nu (side I) or nu - 1 (side II).
// Unknowns X = (a0, b0, d1, d-1, d3 and two more delta), the other numbers are fixed.  Seven equations: E1..E5, F1 = 0, F2 = 0.
// The two more: d-3 and d5;  for the even sizes 300..316 and the even sizes from 4834 on the equations are nearly dependent in these, then another pair is taken.
// For every X in the box |X - X0| <= r: rho > 0, and every gap between two neighbouring poles holds exactly one root t_j with Im > 0
// (contraction on a small square).  Then Krawczyk's test for the seven equations.  Closed forms only produce the starting points.
#include "iv.h"
#include <complex>
#include <vector>
#include <cstring>
#include <ctime>
thread_local long g_bad = 0;
typedef std::complex<double> cd;
using std::vector;
// ---------------------------------------------------------------- starting points (ordinary arithmetic, nothing rigorous)
static cd psi(cd z) { cd r = 0; while (z.real() < 14) { r -= 1. / z; z += 1.; } cd w = 1. / (z * z); return r + std::log(z) - .5 / z - w * (1. / 12 - w * (1. / 120 - w * (1. / 252 - w * (1. / 240 - w * (1. / 132))))); }
struct Rough {
  int m; bool E; int sg, M; double e, a0, b0, bh, q[2]; vector<double> d, pole; bool one;
  cd om(cd t) const { return .5 * (psi((M + 2. + t) * .5) - psi((M + 2. - t) * .5)); }
  void AB(cd t, cd &A, cd &B) const {
    if (E) { cd y2 = t * t * e * e; B = (1. - y2) * (a0 - b0 * y2); A = 1. + t * e * (1 - e) * (-(a0 + b0) + b0 * (1 - 2 * e) / 3 + b0 * y2); }
    else { double a1 = a0 - b0 * e * e, g1 = -(a1 + 2 * b0 * (1 + e)), g2 = -a1 - b0 * (1 + e) + 2 * b0 * e * e; cd s = (t + 1.) * e; B = (1. - t * e) * (1. + s) * (a0 - b0 * s * s);
      A = 1. + e * (g1 + g2 * t + 3 * b0 * (t * t * e * e + (1 - e * e) / 3.) + b0 * (t * t * t * e * e + t * (1 - e * e) / 3.)); }
    for (double k : q) { A += bh / 2 * (1 - k * e) * om(k) / (t - k); B += bh / 2 * (1. - t * e) / (t - k); }
    for (size_t i = 0; i < d.size(); i++) A += d[i] * (1 - pole[i] * e) / (pole[i] - t);
  }
  cd f(cd t) const { cd A, B, A2, B2, w = om(t); AB(t, A, B); AB(-t, A2, B2); cd T = std::tan(t * M_PI_2); cd L = (one ? M_PI_2 * T : -M_PI_2 / T) - w; return 1. - (A + B * L) * (A2 - B2 * L); }
  cd kap(cd t) const { cd A, B, A2, B2, w = om(t); AB(t, A, B); AB(-t, A2, B2); cd s = .5 * (A2 * B - A * B2), P = B * B2, D = P * (1. - A * A2) - s * s; return (w + s / P + cd(0, 1) * std::sqrt(D) / P) * M_2_PI; }
  cd root(double c) const {
    cd best = NAN; cd x = c + cd(0, .02); for (int k = 0; k < 25; k++) x = c + M_2_PI * std::atan(kap(x));
    const cd st[] = {x - c, {.05, .15}, {.3, .1}, {-.3, .1}, {.6, .05}, {-.6, .05}, {0, .4}, {.8, .02}, {-.8, .1}, {.5, .3}, {.9, .01}, {-.1, .02}};
    for (cd s0 : st) {
      if (!std::isfinite(s0.real() + s0.imag())) continue;
      cd t = c + s0; double st1 = 1;
      for (int k = 0; k < 60; k++) { double h = 1e-6; cd F = f(t), D = (f(t + h) - f(t - h)) / (2 * h), s = F / D; double lim = .3 * mx(std::fabs(t.imag()), 1e-9); if (std::abs(s) > lim) s *= lim / std::abs(s); t -= s; st1 = std::abs(s); if (st1 < 1e-15 * c) break; }
      if (st1 < 1e-9 && t.imag() * c > 1e-3 && std::fabs(t.real() - c) < 1) return t;
    }
    return best;
  }
};
// ---------------------------------------------------------------- the rigorous sums over all poles
struct W { vector<double> m, u; void put(I a) { m.push_back(a.m); u.push_back(a.u); } };          // nonnegative weights
struct Sums { I S[2], D[2], A[2], B[2]; double M2, M2a, M2b, P2; };                                // S = sum rho/(p-t) etc. (real and imaginary part, imaginary part for Im t > 0)
__attribute__((noinline)) static void poles(const double *__restrict p, const W &rho, const W &ya, const W &yb, int n, double X, double y, Sums &o) {
  const double *__restrict rm = rho.m.data(), *__restrict ru = rho.u.data(), *__restrict am = ya.m.data(), *__restrict au = ya.u.data(), *__restrict bm = yb.m.data(), *__restrict bu = yb.u.data();
  double yyu = y * y, yym = (-y) * y; double s0 = 0, s1 = 0, s2 = 0, s3 = 0, d0 = 0, d1 = 0, d2 = 0, d3 = 0, a0 = 0, a1 = 0, a2 = 0, a3 = 0, b0 = 0, b1 = 0, b2 = 0, b3 = 0, m2 = 0, ma = 0, mb = 0, pm = 0;
#pragma omp simd reduction(+ : s0, s1, s2, s3, d0, d1, d2, d3, a0, a1, a2, a3, b0, b1, b2, b3, m2, ma, mb) reduction(max : pm)
  for (int i = 0; i < n; i++) {
    double du = p[i] - X, dm = X - p[i], ah = dm > du ? dm : du, al = dm > du ? du : dm;           // d = p - X in [-dm, du],  |d| in [-al, ah]
    double qu = ah * ah + yyu, qm = (-al) * al + yym, nu = 1. / (-qm), nm = (-1.) / qu;             // n = 1/(d^2+y^2) in [-nm, nu]
    double xu = du * (du >= 0 ? nu : -nm), xm = dm * (dm >= 0 ? nu : -nm), iu = y * nu, im = y * nm; // 1/(p-t) = x + i i
    double rh = xu > xm ? xu : xm, rl = xu > xm ? xm : xu, eu = rh * rh + (-im) * im, em = (-rl) * rl + iu * iu; // x^2 - i^2
    double cu = 2 * (xu * (xu >= 0 ? iu : -im)), cm = 2 * (xm * (xm >= 0 ? iu : -im));                // 2 x i
    double Ru = ru[i], Rl = -rm[i], Au = au[i], Al = -am[i], Bu = bu[i], Bl = -bm[i];
    s0 += xm * (xm >= 0 ? Ru : Rl); s1 += xu * (xu >= 0 ? Ru : Rl); s2 += im * Rl; s3 += iu * Ru;
    d0 += em * (em >= 0 ? Ru : Rl); d1 += eu * (eu >= 0 ? Ru : Rl); d2 += cm * (cm >= 0 ? Ru : Rl); d3 += cu * (cu >= 0 ? Ru : Rl);
    a0 += xm * (xm >= 0 ? Au : Al); a1 += xu * (xu >= 0 ? Au : Al); a2 += im * Al; a3 += iu * Au;
    b0 += xm * (xm >= 0 ? Bu : Bl); b1 += xu * (xu >= 0 ? Bu : Bl); b2 += im * Bl; b3 += iu * Bu;
    m2 += Ru * nu; ma += Au * nu; mb += Bu * nu; pm = pm > nu ? pm : nu;
  }
  o.S[0] = {s0, s1}; o.S[1] = {s2, s3}; o.D[0] = {d0, d1}; o.D[1] = {d2, d3}; o.A[0] = {a0, a1}; o.A[1] = {a2, a3}; o.B[0] = {b0, b1}; o.B[1] = {b2, b3}; o.M2 = m2; o.M2a = ma; o.M2b = mb; o.P2 = pm;
}
static C fat(C a, double r) { return {a.re + ball(r), a.im + ball(r)}; }
struct Out { bool ok = false; const char *why = ""; int where = 0; double r = 0, res = 0, con = 0, ymin = 0, imc = 0, F1 = 0, F2 = 0, step[7] = {0}; int roots = 0; };
static int ACT[7] = {0, 1, 3, 4, 5, 6, 7};                    // which of the numbers a0,b0,beta,d1,d-1,d3,d-3,d5,d-5,d7,d-7 are the unknowns
__attribute__((noinline)) static Out certify(int m, const double *z, int K, double r) {
  Out o; o.r = r; long bad0 = g_bad; const bool odd = m % 2; const double sg = odd ? 1 : -1; const I e = ratio(1, m), im_ = e; const int nd = K - 3; vector<int> loc; for (int k = 1; (int)loc.size() < nd; k += 2) { loc.push_back(k); loc.push_back(-k); }
  auto fail = [&](const char *w, int j) { o.ok = false; o.why = w; o.where = j; return o; };
  // levels nu, xi and y(nu) = (1 + xi e)(a0 - b0 xi^2 e^2) + beta nu/(nu^2-16) + delta
  vector<double> nu(m); W rho, ya, yb; vector<I> Y(m), Ya(m), Yb(m); double R = 0, ymin = INFINITY; vector<int> at(nd);
  for (int i = 0; i < m; i++) nu[i] = (odd ? -m + 2 : -m + 1) + 2. * i;
  for (int i = 0; i < m; i++) {
    double v = nu[i], xi = odd ? v : 1 - v; I x = xi * e; Ya[i] = 1. + x; if (xi == -m + 2) Ya[i] = 2. * e; Yb[i] = Ya[i] * sqr(x); I y = Ya[i] * z[0] - Yb[i] * z[1] + ratio(v, v * v - 16) * z[2]; double add = 0;
    for (int k = 0; k < nd; k++) if (loc[k] == v) { y = y + z[3 + k]; at[k] = i; for (int a : ACT) if (a == 3 + k) add = 1; }
    if (!(lo(Ya[i]) > 0)) return fail("weight", i);
    double q = hi(Ya[i] + Yb[i]) + add, low = lo(y - iv(r) * iv(q)); if (!(low > 0)) return fail("y", (int)v);          // positive for every X in the box
    ymin = mn(ymin, low); R = mx(R, q / low); Y[i] = y; rho.put(y * im_); ya.put(Ya[i] * im_); yb.put(Yb[i] * im_);
  }
  o.ymin = ymin; const double rR = r * R * 1.0000001;                       // |change of rho_nu| <= rR rho_nu in the box
  // E1..E5 and their derivatives
  const I B = ball(r); I k1 = iv(.5) + iv(sg * m / 4.), q = ratio(1, (double)m * m - 1.); I G[7], J[7][7]; I s1 = iv(0), s2 = iv(0), s3 = iv(0), s5 = iv(0), k2 = iv(0), c1[2] = {iv(0), iv(0)}, c2[2] = {iv(0), iv(0)}, c3[2] = {iv(0), iv(0)}, c5[2] = {iv(0), iv(0)}, ck[2] = {iv(0), iv(0)};
  for (int i = 0; i < m; i++) {
    double v = nu[i]; I w[2] = {Ya[i], -Yb[i]}, iv1 = ratio(1, v), iv2 = ratio(1, v - 2); s1 = s1 + Y[i]; s2 = s2 + v * Y[i]; s3 = s3 + iv1 * Y[i]; s5 = s5 + iv2 * Y[i]; k2 = k2 + (v * v) * Y[i];
    for (int a = 0; a < 2; a++) { c1[a] = c1[a] + w[a]; c2[a] = c2[a] + v * w[a]; c3[a] = c3[a] + iv1 * w[a]; c5[a] = c5[a] + iv2 * w[a]; ck[a] = ck[a] + (v * v) * w[a]; }
  }
  k2 = k2 * e; I lam = 4. * ((double)m * m + sqr(k1) - 2. * k2) * q; int ip = at[0], in = at[1];
  G[0] = s1 * e - 1.; G[1] = (s2 * e - k1) * e; G[2] = s3 + 1.; G[3] = s5 - lam + ((double)m * m - 8. * k1 + 4.) * q; G[4] = Y[in] - lam * Y[ip];
  I dlam[7], lamB = lam; for (int a = 0; a < 7; a++) { int k = ACT[a]; I c; if (k < 2) c = ck[k]; else { double v = loc[k - 3]; c = iv(v * v); } dlam[a] = -8. * (c * e) * q; lamB = lamB + dlam[a] * B; }
  I ypB = Y[ip] + (Ya[ip] + Yb[ip] + 1.) * B;
  for (int a = 0; a < 7; a++) {
    int k = ACT[a]; I y1, ym;
    if (k < 2) { J[0][a] = c1[k] * e; J[1][a] = c2[k] * e * e; J[2][a] = c3[k]; J[3][a] = c5[k] - dlam[a]; y1 = k ? -Yb[ip] : Ya[ip]; ym = k ? -Yb[in] : Ya[in]; }
    else { double v = loc[k - 3]; J[0][a] = e; J[1][a] = v * e * e; J[2][a] = ratio(1, v); J[3][a] = ratio(1, v - 2) - dlam[a]; y1 = iv(v == 1); ym = iv(v == -1); }
    J[4][a] = ym - lamB * y1 - ypB * dlam[a];
  }
  // the roots
  double imc = INFINITY; int count = 0;
  for (int side = 0; side < 2; side++) {
    vector<double> p(m); for (int i = 0; i < m; i++) p[i] = nu[i] - side;
    Rough g; g.m = m; g.E = (side == 0) == odd; g.sg = (int)sg; g.M = g.E ? m - 2 : m - 1; g.e = 1. / m; g.a0 = z[0]; g.b0 = z[1]; g.bh = sg * z[2]; g.one = side == 0;
    if (g.E == odd) { if (odd) { g.q[0] = 4; g.q[1] = -4; } else { g.q[0] = 4; g.q[1] = -4; } } else { if (odd) { g.q[0] = 3; g.q[1] = -5; } else { g.q[0] = -3; g.q[1] = 5; } }
    for (int k = 0; k < nd; k++) { double v = loc[k]; g.d.push_back(z[3 + k]); g.pole.push_back(g.E ? (odd ? v : 1 - v) : (odd ? v - 1 : -v)); }
    // gaps between the poles 1,3,5,.. (side I) or 0,2,4,.. (side II) of f;  the largest pole is m-2 or m-1
    int top = side == 0 ? (odd ? m - 2 : m - 1) : (odd ? m - 1 : m - 2); I F = side ? -PIi : iv(0), row[7]; for (I &v : row) v = iv(0); int j = 0;
    for (double c = side == 0 ? 2 : 1; c < top; c += 2, j++) {
      cd t = g.root(c); if (!std::isfinite(t.real() + t.imag())) return fail(side ? "start II" : "start I", (int)c);
      double x = t.real(), y = t.imag(); Sums s[2]; poles(p.data(), rho, ya, yb, m, x, y, s[0]); poles(p.data(), rho, ya, yb, m, -x, y, s[1]); C T0 = cx(x, y), mm = (double)m * m - sqr(T0);
      // S[0] = Phi(t0), S[1] = Phi(-t0) = sum rho/(p+t0): the same sums at -x with the sign of the imaginary part turned
      C Ph = {s[0].S[0], s[0].S[1]}, Pm = {s[1].S[0], -s[1].S[1]}, D = {s[0].D[0], s[0].D[1]}, Dm = {s[1].D[0], -s[1].D[1]}; C f0 = 1. - mm * Ph * Pm;
      double M2 = mx(s[0].M2, s[1].M2), P = hi(sqrti(iv(mx(s[0].P2, s[1].P2)))), M1 = hi(sqrti(iv(M2) * iv(1.001))); C bk[7], bm[7]; double Mk[7];
      for (int a = 0; a < 7; a++) { int k = ACT[a]; if (k == 0) { bk[a] = {s[0].A[0], s[0].A[1]}; bm[a] = {s[1].A[0], -s[1].A[1]}; Mk[a] = mx(s[0].M2a, s[1].M2a); } else if (k == 1) { bk[a] = -C{s[0].B[0], s[0].B[1]}; bm[a] = -C{s[1].B[0], -s[1].B[1]}; Mk[a] = mx(s[0].M2b, s[1].M2b); }
        else { double pv = p[at[k - 3]]; bk[a] = inv(pv - T0) * e; bm[a] = inv(pv + T0) * e; Mk[a] = hi(e) * P * P; } }
      C PhB = fat(Ph, rR * M1), PmB = fat(Pm, rR * M1), fk[7], mv = f0; for (int a = 0; a < 7; a++) { fk[a] = -(mm * (bk[a] * PmB + PhB * bm[a])); mv = mv + fk[a] * B; }          // derivative with respect to X at t0, for every X in the box
      C ft0 = 2. * T0 * Ph * Pm - mm * (D * Pm - Ph * Dm); cd ap(mid(ft0.re), mid(ft0.im)), ci = 1. / ap; C Ci = cx(ci.real(), ci.imag());
      double rad = 1.5 * cmag(Ci * mv) + 1e-14 * c; bool ok = false; C T, FT, N; double dT = 0, fac = 0;
      for (int tr = 0; tr < 6; tr++, rad *= 2) {
        dT = 1.41421357 * rad; double h = dT * P; if (!(h < .5)) return fail(side ? "wide II" : "wide I", (int)c); fac = 1. / -(h - 1.);          // |t - t0| <= dT;  fac >= 1/(1 - dT P)
        C PT = fat(Ph, dT * fac * M2 * (1 + rR) + rR * M1), PmT = fat(Pm, dT * fac * M2 * (1 + rR) + rR * M1); double dd = 2 * dT * fac * fac * fac * P * M2 * (1 + rR) + rR * M2; C DT = fat(D, dd), DmT = fat(Dm, dd); T = {iv(x) + ball(rad), iv(y) + ball(rad)};
        FT = 2. * T * PT * PmT - ((double)m * m - sqr(T)) * (DT * PmT - PT * DmT); N = T0 - Ci * mv + (1. - Ci * FT) * C{ball(rad), ball(rad)};
        if (lo(N.re) > lo(T.re) && hi(N.re) < hi(T.re) && lo(N.im) > lo(T.im) && hi(N.im) < hi(T.im)) { ok = true; break; }
      }
      if (!ok) return fail(side ? "root II" : "root I", (int)c);
      if (!(lo(T.re) > c - 1 && hi(T.re) < c + 1 && lo(T.im) > 0)) return fail(side ? "place II" : "place I", (int)c);
      // the angle at X0, and its derivatives over the box
      C t1 = T0 - f0 / FT; t1 = {meet(t1.re, T.re), meet(t1.im, T.im)}; double sn = side == 0 && j ? -1 : 1; F = F + sn * arg_up(sqr(t1) - 1.); C lg = 2. * T / ((sqr(T) - 1.) * FT), mT = (double)m * m - sqr(T); double w1 = dT * fac * M2 * (1 + rR) + rR * M1; C PT = fat(Ph, w1), PmT = fat(Pm, w1);
      for (int a = 0; a < 7; a++) { double w = dT * fac * Mk[a]; C fkT = -(mT * (fat(bk[a], w) * PmT + PT * fat(bm[a], w))); row[a] = row[a] - sn * (lg * fkT).im; }
      imc = mn(imc, lo(T.im) * c); count++;
    }
    // the count of Section 3: as many gaps as pairs of roots
    int need = side == 0 ? (odd ? (m - 3) / 2 : m / 2 - 1) : (odd ? (m - 1) / 2 : m / 2 - 1); if (j != need) return fail("count", j);
    G[5 + side] = F; for (int a = 0; a < 7; a++) J[5 + side][a] = row[a];
    (side ? o.F2 : o.F1) = mid(F);
  }
  o.imc = imc; o.roots = count;
  // Krawczyk's test for the seven equations
  double M[7][14]; for (int i = 0; i < 7; i++) for (int k = 0; k < 7; k++) { M[i][k] = mid(J[i][k]); M[i][7 + k] = i == k; }
  for (int i = 0; i < 7; i++) { int b = i; for (int k = i; k < 7; k++) if (std::fabs(M[k][i]) > std::fabs(M[b][i])) b = k; for (int k = 0; k < 14; k++) std::swap(M[i][k], M[b][k]); double v = M[i][i]; for (int k = 0; k < 14; k++) M[i][k] /= v; for (int l = 0; l < 7; l++) if (l != i) { double w = M[l][i]; for (int k = 0; k < 14; k++) M[l][k] -= w * M[i][k]; } }
  bool good = true;
  for (int i = 0; i < 7; i++) {
    I g = iv(0); double con = 0; for (int k = 0; k < 7; k++) g = g + iv(M[i][7 + k]) * G[k];
    for (int k = 0; k < 7; k++) { I s = iv(i == k); for (int l = 0; l < 7; l++) s = s - iv(M[i][7 + l]) * J[l][k]; con += mag(s); }
    double res = mag(g); o.step[i] = mid(g); if (!(res + con * r < r)) good = false; o.res = mx(o.res, res); o.con = mx(o.con, con);
  }
  if (g_bad != bad0) return fail("forbidden operation", 0);
  o.ok = good; if (!good) o.why = "krawczyk"; return o;
}
__attribute__((noinline)) static double run(const vector<double> &D, int first, int last, const char *out) {
  FILE *f = fopen(out, "w"); fprintf(f, "m,ok,r,residual,contraction,ymin,min_Im_t_c,roots,F1,F2,why,where,unknowns\n"); clock_t t0 = clock(); int good = 0, n = 0, alt = 0, start = 0;
  static const int pair[8][2] = {{6, 7}, {6, 9}, {6, 10}, {6, 8}, {7, 8}, {7, 9}, {8, 9}, {9, 10}}; static const char *name[8] = {"d-3 d5", "d-3 d7", "d-3 d-7", "d-3 d-5", "d5 d-5", "d5 d7", "d-5 d7", "d7 d-7"};
  for (size_t i = 0; i + 22 <= D.size(); i += 22) {
    int m = (int)D[i]; if (m < first || m > last) continue; const double *z = &D[i + 1]; int K = 11; for (int k = 11; k < 21; k++) if (z[k] != 0) K = 21; Out o; int used = 0; if (m % 2) start = 0;
    for (int kk = 0; kk < 8 && !o.ok; kk++) { int k = kk == 0 ? (m % 2 ? 0 : start) : (kk <= start && !(m % 2) ? kk - 1 : kk); used = k; ACT[5] = pair[k][0]; ACT[6] = pair[k][1]; for (double r : {1e-8, 3e-9, 1e-7}) { o = certify(m, z, K, r); if (o.ok) break; } }
    n++; good += o.ok; alt += used != 0; if (!(m % 2) && o.ok) start = used; fprintf(f, "%d,%d,%a,%.2e,%.2e,%.5f,%.4f,%d,%.1e,%.1e,%s,%d,%s\n", m, o.ok, o.r, o.res, o.con, o.ymin, o.imc, o.roots, o.F1, o.F2, o.why, o.where, name[used]); fflush(f);
    if (!o.ok) { printf("NOT PROVEN %d: %s %d\n", m, o.why, o.where); fflush(stdout); }
  }
  fclose(f); printf("%d..%d: %d sizes, %d proven (%d with another pair of unknowns)\n", first, last, n, good, alt); return (double)(clock() - t0) / CLOCKS_PER_SEC;
}
int main(int c, char **v) {
  if (c < 5) { printf("./single numbers.bin first last out.csv\n"); return 1; }
  FILE *f = fopen(v[1], "rb"); fseek(f, 0, SEEK_END); long n = ftell(f) / 8; rewind(f); vector<double> D(n); if (fread(D.data(), 8, n, f) != (size_t)n) return 1; fclose(f);
  round_up(); double t = run(D, atoi(v[2]), atoi(v[3]), v[4]); printf("%.1f s\n", t);
}
