// 2 x 2 x m x (2m-1), all m >= 5000 at once (eps = 1/m in (0, 1/5000]).     ./large odd what [goal]
//   odd = 1 or 0;  what = all or one of the parts below;  goal = the margin asked for on the edges, in units of pi (0.002 works for both)
//   base   the five conditions have one solution for every (p1, p2) in [-1,1]^2 (contraction in lambda), and y > 0
//   first  the gaps with centre c < CA hold a root above the real line, for every (p1, p2, eps)
//   far1   the same for all gaps with centre c >= CA and (c+1) eps <= 0.3   (box |Re t - c| <= 1, |Im t| <= Q0)
//   far3   the same for all other gaps, up to the last one: t eps >= 0.299  (box |Re t - c| <= 1, |Im t| <= Q3);  every gap lies in one of the two charts with its whole box
//   (a test with false input:  ./large odd faces goal r i d   changes the number i of the row P_r of the family by d thousandths; it must fail)
//   faces  p1 = -1: F1' < 0,  p1 = 1: F1' > S_I,  p2 = -1: F2' < -S_II,  p2 = 1: F2' > 0     (F' = the first 30 gaps, S = bound for the sum of all other angles)
#include "large.h"
thread_local long g_bad = 0;
static const I EPS = {0, 2.0000001e-4};                                             // a little more than (0, 1/5000]
static const int J0 = 30, CKAP = 11; static int CA = 27; static double Q0 = .1, Q3 = .03, GOAL = 0;            // CKAP: from this gap on the edges enclose the root by kappa
static I cut(I a, int h) { double m = mid(a); return h ? iv(m, hi(a)) : iv(lo(a), m); }
struct Stat { long n = 0, fail = 0; double x = INFINITY; };
// -------------------------------------------------------------------------------- base
static bool base(int odd) {
  bool ok = true; Con c = constants(odd, iv(-1, 1), iv(-1, 1), EPS, 1); bool in = c.ok && lo(c.lamnew) > lo(LAM0) && hi(c.lamnew) < hi(LAM0) && mag(c.dphi) < 1; ok &= in;
  printf("  lambda: [2.2, 2.3] goes into [%.6f, %.6f], derivative at most %.5f: %s\n", lo(c.lamnew), hi(c.lamnew), mag(c.dphi), in ? "ok" : "FAILED");
  // y > 0 on the levels nu = +-1 .. +-7
  double least[8]; for (double &v : least) v = INFINITY; const int N = 64; double amin = INFINITY; bool pos = true;
  for (int i = 0; i < N; i++) for (int j = 0; j < N; j++) {
    I p1 = iv(-1 + 2. * i / N, -1 + 2. * (i + 1) / N), p2 = iv(-1 + 2. * j / N, -1 + 2. * (j + 1) / N); Cell k = cell(odd, p1, p2, EPS); if (!k.ok) { pos = false; continue; }
    for (int l = 0; l < 8; l++) { double v = LOC[l], xi = odd ? v : 1 - v; I x = xi * EPS, w[11]; for (I &u : w) u = iv(0); w[0] = 1. + x; w[1] = -((1. + x) * sqr(x)); w[2] = ratio(v, v * v - 16); w[3 + l] = iv(1); I s[3] = {iv(0), iv(0), iv(0)}; for (int q = 0; q < 11; q++) for (int h = 0; h < 3; h++) s[h] = s[h] + w[q] * k.c.z[q][h]; least[l] = mn(least[l], lo(s[0] + p1 * s[1] + p2 * s[2])); }
    // the other levels, |nu| >= 9:  |nu/(nu^2-16)| <= 9/65, and beta nu > 0 on the half with xi < 0 (beta nu = sg beta |xi|-side: sg beta < 0)
    I be = k.at(2) * (odd ? 1. : -1.); if (!(hi(be) < 0)) pos = false; I a0 = k.at(0), b0 = k.at(1); if (!(lo(b0) > 0 && lo(a0 - b0) > 0)) pos = false;
    for (int l = 0; l < 64; l++) { I x = iv(l / 64., (l + 1) / 64.); amin = mn(amin, lo((1. + x) * (a0 - b0 * sqr(x)) + be * ratio(9, 65))); }
  }
  for (double v : least) pos &= v > 0; pos &= amin > 0; ok &= pos; printf("  y > 0: smallest y at nu = 1,-1,3,-3,5,-5,7,-7:"); for (double v : least) printf(" %.4f", v); printf(";  the other levels: %.4f: %s\n", amin, pos ? "ok" : "FAILED"); return ok;
}
// -------------------------------------------------------------------------------- the first gaps on the whole square
struct Guess { cd t[64]; Guess() { for (cd &v : t) v = NAN; } };
static cd guess(const Side &S, const Cell &k, int c, Guess &g) {                   // ordinary root at the middle of the cell
  Cell m = cell(S.sg > 0, iv(k.m[0]), iv(k.m[1]), iv(k.m[2])); bool ok = false; cd t = NAN; if (std::isfinite(g.t[c].real())) t = rough(S, m, c, g.t[c], ok); if (!ok) t = start(S, m, c, ok); if (!ok) t = NAN; g.t[c] = t; return t;
}
static void first_rec(int odd, const Side &S, int c, I p1, I p2, I e, int depth, Guess &g, Stat &st) {
  Cell k = cell(odd, p1, p2, e); Root r = root(S, k, c, guess(S, k, c, g)); if (r.ok) { st.n++; st.x = mn(st.x, lo(r.T.im) * c); return; }
  if (st.fail > 50) { st.fail++; return; }
  if (depth > 30) { st.fail++; if (st.fail < 4) printf("  no root enclosed: side %d gap %d p1 %.6f p2 %.6f eps %.3e\n", S.two + 1, c, mid(p1), mid(p2), mid(e)); return; }
  int d = depth % 5; if (d < 2) for (int h = 0; h < 2; h++) first_rec(odd, S, c, cut(p1, h), p2, e, depth + 1, g, st); else if (d < 4) for (int h = 0; h < 2; h++) first_rec(odd, S, c, p1, cut(p2, h), e, depth + 1, g, st); else for (int h = 0; h < 2; h++) first_rec(odd, S, c, p1, p2, cut(e, h), depth + 1, g, st);
}
static bool first(int odd) {
  bool ok = true; for (int two = 0; two < 2; two++) { Side S = side(odd, two); for (int c = two ? 1 : 2; c < CA; c += 2) { Stat s; Guess g; first_rec(odd, S, c, iv(-1, 1), iv(-1, 1), EPS, 0, g, s); ok &= s.fail == 0; printf("  side %d gap %2d: %7ld cells, smallest Im t c = %.4f, not done %ld\n", two + 1, c, s.n, s.x, s.fail); fflush(stdout); } } return ok;
}
// -------------------------------------------------------------------------------- the other gaps on the whole square
static void far1_rec(int odd, const Side &S, I p1, I p2, I u, I y, int depth, Stat &st) {
  I e = meet(u * y, EPS); if (!(lo(e) <= hi(e))) return; Cell k = cell(odd, p1, p2, e); if (k.ok) { Num n = numbers(S, k); Far F = far1(n, S, u, y, e, Q0); if (F.ok && F.q <= Q0) { st.n++; st.x = mn(st.x, -F.q); return; } }
  if (depth > 40) { st.fail++; if (st.fail < 4) printf("  far1 fails: side %d p1 %.5f p2 %.5f u %.6f y %.6f\n", S.two + 1, mid(p1), mid(p2), mid(u), mid(y)); return; }
  double a[4] = {wid(p1) * .3, wid(p2) * .3, wid(u) * 24, wid(y) * 4}; int b = 0; for (int i = 1; i < 4; i++) if (a[i] > a[b]) b = i;
  for (int h = 0; h < 2; h++) far1_rec(odd, S, b == 0 ? cut(p1, h) : p1, b == 1 ? cut(p2, h) : p2, b == 2 ? cut(u, h) : u, b == 3 ? cut(y, h) : y, depth + 1, st);
}
static bool far1_all(int odd) {
  bool ok = true; for (int two = 0; two < 2; two++) { Side S = side(odd, two); Stat s; int c = two ? (CA % 2 ? CA : CA + 1) : (CA % 2 ? CA + 1 : CA); far1_rec(odd, S, iv(-1, 1), iv(-1, 1), {0, ratio(1, c - 1).u}, iv(0, .3), 0, s); ok &= s.fail == 0; printf("  side %d gaps from %d on, t eps <= 0.3: %ld cells, |Im t| <= %.4f, not done %ld\n", two + 1, c, s.n, -s.x, s.fail); fflush(stdout); } return ok;
}
static void far3_rec(int odd, const Side &S, I p1, I p2, I et, I v, bool small, int depth, Stat &st) {   // v = k (small eta) or eps
  double km = S.E ? .5 : 1; I k, e; if (small) { k = v; e = meet(et * k, EPS); } else { e = v; k = meet(e / et, iv(0, km)); } if (!(lo(e) <= hi(e)) || !(lo(k) <= hi(k))) return;
  Cell q = cell(odd, p1, p2, e); if (q.ok) { Num n = numbers(S, q); Far F = far3(n, S, et, k, e, Q3); if (F.ok && F.q <= Q3) { st.n++; st.x = mn(st.x, -F.q); return; } }
  if (depth > 40) { st.fail++; if (st.fail < 4) printf("  far3 fails: side %d p1 %.5f p2 %.5f eta %.3e k %.4f eps %.3e\n", S.two + 1, mid(p1), mid(p2), mid(et), mid(k), mid(e)); return; }
  double a[4] = {wid(p1) * .3, wid(p2) * .8, small ? wid(et) * (20 + 200 * hi(k)) : wid(et) * (5 + 6 * hi(e) / (lo(et) * lo(et))), small ? wid(v) * 6 : wid(v) * (200 + 6 / lo(et))}; int b = 0; for (int i = 1; i < 4; i++) if (a[i] > a[b]) b = i;
  for (int h = 0; h < 2; h++) far3_rec(odd, S, b == 0 ? cut(p1, h) : p1, b == 1 ? cut(p2, h) : p2, b == 2 ? cut(et, h) : et, b == 3 ? cut(v, h) : v, small, depth + 1, st);
}
static bool far3_all(int odd) {
  bool ok = true; const double H = 1. / 64; for (int two = 0; two < 2; two++) { Side S = side(odd, two); Stat s; far3_rec(odd, S, iv(-1, 1), iv(-1, 1), iv(0, H), iv(0, S.E ? .5 : 1), true, 0, s); far3_rec(odd, S, iv(-1, 1), iv(-1, 1), iv(H, .701), EPS, false, 0, s); ok &= s.fail == 0; printf("  side %d t eps >= 0.299 up to the last gap: %ld cells, |Im t| <= %.4f, not done %ld\n", two + 1, s.n, -s.x, s.fail); fflush(stdout); } return ok;
}
// -------------------------------------------------------------------------------- the sum of the angles of all gaps after the first 30, for every eps in e and p in the cell
static double angle_up(double x, double q) { double d = -(((-x) * x + q * q) + 1.); return 2 * x * q / d; }      // atan(2 x q/(x^2 - q^2 - 1)) <= this, falls with x
static double tail(const Num &n, const Side &S, I e, bool &ok, double *part = nullptr) {
  double s = 0; const int c0 = S.two ? 2 * J0 + 1 : 2 * J0 + 2; double e0 = lo(e), e1 = hi(e), last = 0; const double YC = .3; auto best = [&](double q, auto f) { for (int i = 0; i < 3; i++) { Far F = f(q); if (!F.ok || !(F.q < q)) break; q = F.q; } return q; };
  // chart 1: blocks of gaps c, all with c eps <= 0.3 for some eps in e;  for e0 = 0 only up to XS, the rest by one bound
  const int XS = 3000; double cmax = e0 > 0 ? 1. / e0 * YC + 1 : XS; if (cmax > 3e7) cmax = 3e7;
  for (long c = c0; c <= (long)cmax;) {
    long m = (long)(c * .01); if (m < 1) m = 1; long c1 = c + 2 * (m - 1); I x = iv(c - 1, c1 + 1), y = x * e; if (hi(y) > .45) y = meet(y, iv(0, .45)); double q = best(Q0, [&](double q0) { return far1(n, S, inv(x), y, e, q0); }); if (q >= Q0) ok = false; s += m * angle_up(c - 1, q); c = c1 + 2; last = c;
  }
  if (part) part[0] = s;
  if (e0 <= 0 || cmax >= 3e7) {                                                      // c >= last:  q <= Ka sqrt(eps) + Kb/x
    double X = last - 1; I u = {0, ratio(1, X).u}, y = iv(0, YC + .001), ee = {0, e1}; long bad = g_bad; double d1 = hi(sqr(u) + ee) * Q0; DD2 = {0, d1 * d1}; I sh = inv(1. + I{0, Q0 * Q0} * sqr(u)); Z U = {u * sh, -(iv(0, 1) * sh)}, Y = {y, iv(0, 1)}, hh, Eo, Ee, R2, Sq; shared(n, S, U, Y, ee, hh, Eo, Ee, R2, Sq);
    Z su = zr(iv(0)), sm = su, y2 = zsqr(Y); for (int q : S.q) { su = su + zinv(1. - U * iv(q)); sm = sm + zinv(1. + U * iv(q)); } Z ge; if (S.E) ge = (1. - y2) * (zr(n.a0) - y2 * n.b0); else { I a1 = n.a0 - n.b0 * sqr(ee); ge = (zr(1. + ee) - y2) * (zr(a1) - y2 * n.b0) + y2 * (2. * n.b0 * sqr(ee)); }
    Z G = ge + U * ((1. - Y) * su - (1. + Y) * sm) * (n.bh * .25), h = U * hh, k1 = hh * Eo - G * Ee, k2 = hh * R2 - G * Sq, W = G * iv(2) - U * (Y * k1 + U * k2), E1 = k1 * W, E2 = k2 * W - zsqr(hh), r = Y * Eo + U * R2, w = U * (Y * Ee + U * Sq), BB = (G - h) * (G + h), N = ((1. + w) * h - r * G) * zinv(BB);
    double w1 = hi(inv((1. - ee) * (1. - sqr(y / (1. - ee))))), C = mag(N.im) + w1, bb = zmig(BB); if (!(bb > 0) || g_bad != bad) { g_bad = bad; ok = false; return INFINITY; }
    double Ka = hi(TWOPI * (iv(Q0) * C * sqrti(iv(e1)) + sqrti(iv(zmag(E1))) / bb)), Kb = hi(TWOPI * (iv(Q0) * C * u + sqrti(iv(zmag(E2))) / bb)); double se = hi(sqrti(iv(e1))), bm = Ka * se + Kb * hi(u); if (!(bm < .5)) { ok = false; return INFINITY; }
    I A = ratio(3, 10) / iv(X - 1); I ph = e1 * 8 <= lo(A) ? sqrti(iv(e1)) * logi(A / iv(e1)) : 2. * sqrti(A) * iv(.36787944117144245); double fac = hi(TWOPI / (1. - sqr(iv(bm))) / (1. - 1.01 * inv(sqr(iv(X))))); s += fac * (Ka * mx(hi(ph), 0) + Kb * hi(inv(iv(X - 1)))); if (part) part[1] = s - part[0];
  }
  // chart 3: cells in y = c eps from 0.3 to 1;  at most (y1-y0)/(2 eps) + 1 gaps in each
  static const double H[] = {.701, .69, .68, .67, .66, .65, .64, .63, .62, .61, .6, .59, .58, .57, .56, .55, .54, .53, .52, .51, .5, .485, .47, .455, .44, .425, .41, .395, .38, .365, .35, .335, .32, .3, .28, .26, .24, .22, .2, .18, .16, .14, .12, .1, .085, .07, .055, .04, .03, .02, .012, .006, .003, 0}; double t3 = 0;
  for (int i = 0; H[i] > 0; i++) {
    double h1 = H[i], h0 = H[i + 1]; if (!(h1 > e0)) break; I et = iv(mx(-(e1 - h0), S.E ? 2 * e0 : e0), h1 + e1), k = meet(e / iv(mx(lo(et), 1e-300), hi(et)), iv(0, S.E ? .5 : 1)); double q = h0 > 0 ? best(Q3, [&](double q0) { return far3(n, S, et, k, e, q0); }) : Q3; if (q >= Q3 && h0 > 0) ok = false;
    double y0 = -(h1 - 1.), y1 = 1. - h0, z = -(e1 - y0), a = 1.02 * e1 * e1 / (z * z); t3 += (y1 + (-y0) + 2 * e1) * q / z / -(a - 1.);
  }
  if (part) part[2] = t3; return s + t3;
}
// -------------------------------------------------------------------------------- the four edges
struct Face { int two; bool plus; double worst = INFINITY; long n = 0, fail = 0; double tmax = 0; };
static bool sumF(int odd, const Side &S, const Cell &k, const Num &n, Guess &g, I &F) {
  F = S.two ? -PIi : iv(0); for (int j = 0; j < J0; j++) { int c = S.two ? 2 * j + 1 : 2 * j + 2; Root r; r.ok = false; if (c >= CKAP) r = rootk(n, S, k.e, c, cx(c + .2, .3 / c)); if (!r.ok) r = root(S, k, c, guess(S, k, c, g)); if (!r.ok) return false; I th = theta(r.T); F = !S.two && j ? F - th : F + th; } return true;
}
static void face_rec(int odd, const Side &S, Face &f, I p, I e, int depth, Guess &g) {
  I s = iv(f.plus ? 1 : -1), p1 = S.two ? p : s, p2 = S.two ? s : p; Cell k = cell(odd, p1, p2, e); if (k.ok) {
    Num n = numbers(S, k); I F; if (sumF(odd, S, k, n, g, F)) {
      // side I: p1 = -1 needs F < 0, p1 = 1 needs F > S;   side II: p2 = -1 needs F < -S, p2 = 1 needs F > 0
      bool need = (S.two == 0) == f.plus; double T = 0; bool ok = true; double m = f.plus ? lo(F) : -hi(F); if (need && m > 0) { T = tail(n, S, e, ok); } double left = -(T - m);
      if (ok && left > GOAL) { f.n++; f.worst = mn(f.worst, left); f.tmax = mx(f.tmax, T); return; }
    }
  }
  if (f.fail > 50) { f.fail++; return; }
  if (depth > 26) { f.fail++; if (f.fail < 4) printf("  edge fails: side %d p %.6f eps %.4e\n", S.two + 1, mid(p), mid(e)); return; }
  if (wid(p) * 1e-4 > wid(e)) for (int h = 0; h < 2; h++) face_rec(odd, S, f, cut(p, h), e, depth + 1, g); else for (int h = 0; h < 2; h++) face_rec(odd, S, f, p, cut(e, h), depth + 1, g);
}
static bool faces(int odd) {
  bool ok = true; for (int two = 0; two < 2; two++) for (int plus = 0; plus < 2; plus++) {
    Side S = side(odd, two); Face f; f.two = two; f.plus = plus; clock_t t0 = clock(); const double E[] = {0, 1e-5, 2e-5, 4e-5, 6e-5, 8e-5, 1e-4, 1.2e-4, 1.4e-4, 1.6e-4, 1.8e-4, 0};
    for (int i = 0; i < 11; i++) { Guess g; face_rec(odd, S, f, iv(-1, 1), {-E[i], i == 10 ? hi(EPS) : E[i + 1]}, 0, g); }
    ok &= f.fail == 0; printf("  %s = %2d: %s  %7ld cells, smallest rest %.5f pi, largest bound for the far gaps %.4f pi, not done %ld   (%.0f s)\n", two ? "p2" : "p1", plus ? 1 : -1, two ? (plus ? "F2' > 0    " : "F2' < -S_II") : (plus ? "F1' > S_I  " : "F1' < 0    "), f.n, f.worst / M_PI, f.tmax / M_PI, f.fail, (double)(clock() - t0) / CLOCKS_PER_SEC); fflush(stdout);
  } return ok;
}
__attribute__((noinline)) static bool all(int odd, const char *w) {
  bool a = !strcmp(w, "all"), ok = true; auto part = [&](const char *n, bool (*f)(int)) { if (!a && strcmp(w, n)) return; clock_t t = clock(); printf("%s m, %s\n", odd ? "odd" : "even", n); bool r = f(odd); ok &= r; printf("  -> %s (%.0f s)\n", r ? "proven" : "NOT PROVEN", (double)(clock() - t) / CLOCKS_PER_SEC); fflush(stdout); };
  part("base", base); part("first", first); part("far1", far1_all); part("far3", far3_all); part("faces", faces); return ok;
}
static double rdx(FILE *f) { char b[64]; if (fscanf(f, "%63s", b) != 1) exit(1); return strtod(b, nullptr); }
__attribute__((noinline)) static void testmode(const char *name) {                  // odd two p1 p1 p2 p2 eps eps (hexadecimal) -> F', far bound
  FILE *f = fopen(name, "r"); int odd; while (fscanf(f, "%d", &odd) == 1) { int two = (int)rdx(f); double a = rdx(f), b = rdx(f); I p1 = iv(a, b); a = rdx(f); b = rdx(f); I p2 = iv(a, b); a = rdx(f); b = rdx(f); I e = iv(a, b); Side S = side(odd, two); Cell k = cell(odd, p1, p2, e); Num n = numbers(S, k); Guess g; I F = iv(0); bool ok = k.ok && sumF(odd, S, k, n, g, F), ok2 = true; double part[3] = {0, 0, 0}, T = tail(n, S, e, ok2, part); printf("%d %a %a %d %a %a %a %a\n", ok, lo(F), hi(F), ok2, T, part[0], part[1], part[2]); } fclose(f);
}
int main(int c, char **v) { round_up(); init_T(); if (c == 3 && !strcmp(v[1], "test")) { testmode(v[2]); return 0; } if (c > 3) GOAL = atof(v[3]) * 3.1416; if (c > 6) { int r = atoi(v[4]), i = atoi(v[5]); FAM[atoi(v[1])][r][i] += atoi(v[6]); printf("FALSE INPUT ON PURPOSE: P%d[%d] changed by %d thousandths\n", r, i, atoi(v[6])); } bool ok = all(atoi(v[1]), v[2]); printf("%s\n", ok ? "ALL PROVEN" : "NOT PROVEN"); }
