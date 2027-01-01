// prints the bounds of large.h for the cells in a file, everything in hexadecimal
#include "large.h"
thread_local long g_bad = 0;
static double rd(FILE *f) { char b[64]; if (fscanf(f, "%63s", b) != 1) exit(1); return strtod(b, nullptr); }
static void pr(I a) { printf(" %a %a", lo(a), hi(a)); }
__attribute__((noinline)) static void work(FILE *f) {
  char c; while (fscanf(f, " %c", &c) == 1) {
    int odd = (int)rd(f); double a = rd(f), b = rd(f); I p1 = iv(a, b); a = rd(f); b = rd(f); I p2 = iv(a, b); a = rd(f); b = rd(f); I e = iv(a, b); Cell k = cell(odd, p1, p2, e); g_bad = 0;
    if (c == 'C') { printf("C %d", k.ok); for (int i = 0; i < 11; i++) pr(k.at(i)); pr(k.c.lam); pr(k.c.dphi); printf("\n"); }
    if (c == 'R') { int two = (int)rd(f), g = (int)rd(f); Side S = side(odd, two); Cell m = cell(odd, iv(k.m[0]), iv(k.m[1]), iv(mid(e))); bool ok; cd t = start(S, m, g, ok); Root r; r.ok = false; if (ok) r = root(S, k, g, t); printf("R %d", r.ok); if (r.ok) { pr(r.T.re); pr(r.T.im); pr(theta(r.T)); } printf("\n"); }
    if (c == 'K') { int two = (int)rd(f), g = (int)rd(f); Side S = side(odd, two); Num n = numbers(S, k); Root r = rootk(n, S, e, g, cx(g + .1, .3 / g)); printf("K %d", r.ok); if (r.ok) { pr(r.T.re); pr(r.T.im); pr(theta(r.T)); } printf("\n"); }
    if (c == 'F') { int two = (int)rd(f); double x0 = rd(f), x1 = rd(f), q0 = rd(f); Side S = side(odd, two); Num n = numbers(S, k); I x = iv(x0, x1), y = x * e; Far A; A.ok = false; if (hi(y) < .4) A = far1(n, S, inv(x), y, e, q0);
      I et = meet(1. - y, iv(S.E ? 2 * lo(e) : lo(e), 1)), kr = meet(e / et, iv(0, S.E ? .5 : 1)); Far B = far3(n, S, et, kr, e, q0);
      printf("F %d", A.ok); if (A.ok) { printf(" %a", A.q); pr(A.kr); printf(" %a", A.kb); } printf(" G %d", B.ok); if (B.ok) { printf(" %a", B.q); pr(B.kr); printf(" %a", B.kb); pr(et); } printf("\n"); }
  }
}
int main(int c, char **v) { round_up(); init_T(); FILE *f = fopen(v[1], "r"); work(f); }
