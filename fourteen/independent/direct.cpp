// Independent (non-rigorous) evaluation of the two pair estimates, written
// from the Lean definitions in Universal/GeometryAudit.lean:
//   base, m, M, density, ell (ell_formula), active (active_iff), w, K, E, J, F.
// Plain midpoint quadrature in long double. No code shared with check.cpp.
//
//   direct K  n NT            scan K_.012 on an n-grid of the torus triangle
//   direct Kat x y NT         K_.012 at one displacement
//   direct F  r0 r1 steps NO NT   circular mean of F for radii in [r0,r1]
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <thread>
#include <vector>
using namespace std;
typedef long double R;
const R PI = 3.14159265358979323846264338327950288L, S3 = 1.73205080756887729352744634150587237L;

struct Tab {
  int n;
  vector<R> cx, sy, base, q;
  Tab(int n) : n(n), cx(n), sy(n), base(n), q(n) {
    for (int i = 0; i < n; i++) {
      R t = -PI + (i + 0.5L) * 2 * PI / n;
      cx[i] = cosl(t); sy[i] = sinl(t);
      R ph = t - (PI / 3) * floorl((t + PI / 6) / (PI / 3)); // in [-pi/6, pi/6)
      base[i] = cosl(ph);
      q[i] = (1 / (base[i] * base[i]) - 1) / 2; // slice D = density(base)
    }
  }
};

R CS=0.012L, CL=0.0255L, FLOOR=0.023L, BUDGET=0.7521L;
struct Out { R Ksmall, K, E, J, F; };

Out eval(const Tab &T, R vx, R vy) {
  // copies b = v + g with |b| < 2.32 (2/|b| > sqrt3/2 is needed to matter)
  R bx[64], by[64], inv[64]; int nb = 0;
  { // reduce v modulo the lattice Z(2,0)+Z(1,sqrt3); F and K are lattice-periodic (F_add)
    R b = roundl(vy / S3); vx -= b; vy -= S3 * b;
    R a = roundl(vx / 2); vx -= 2 * a;
  }
  for (int a = -6; a <= 6; a++) for (int b = -6; b <= 6; b++) {
    R x = vx + 2 * a + b, y = vy + S3 * b, d2 = x * x + y * y;
    if (d2 < 2.32L * 2.32L && d2 > 0) { bx[nb] = x; by[nb] = y; inv[nb] = 2 / d2; nb++; }
  }
  R Ks = 0, K = 0, E = 0, J = 0;
  for (int i = 0; i < T.n; i++) {
    R m = 0; // true sup is positive; copies outside 2.32 give < base
    for (int k = 0; k < nb; k++) { R p = (T.cx[i] * bx[k] + T.sy[i] * by[k]) * inv[k]; if (p > m) m = p; }
    R M = m > T.base[i] ? m : T.base[i];
    R ell = (1 / (M * M) - 1) / 2; if (ell < 0) ell = 0;
    bool act = m <= 1;
    R w1 = T.q[i] < CS ? T.q[i] : CS, w2 = T.q[i] < CL ? T.q[i] : CL;
    if (act) { if (w1 > ell) Ks += w1 - ell; if (w2 > ell) K += w2 - ell; }
    if (ell > w2) E += ell - w2;
    J += ell;
  }
  R h = 2 * PI / T.n; Ks *= h; K *= h; E *= h; J *= h;
  R co = 2 * J - FLOOR; if (co < 0) co = 0; co /= BUDGET;
  return {Ks, K, E, J, K - co * E};
}

int main(int argc, char **argv) {
  int nth = thread::hardware_concurrency(); if (nth > 10) nth = 10;
  if (getenv("CS")) CS = strtold(getenv("CS"), 0);
  if (getenv("CL")) CL = strtold(getenv("CL"), 0);
  if (getenv("FLOOR")) FLOOR = strtold(getenv("FLOOR"), 0);
  if (getenv("BUDGET")) BUDGET = strtold(getenv("BUDGET"), 0);
  if (!strcmp(argv[1], "Kat")) {
    Tab T(atoi(argv[4]));
    Out o = eval(T, strtold(argv[2], 0), strtold(argv[3], 0));
    printf("Ksmall %.10Lf K %.10Lf E %.10Lf J %.10Lf F %.10Lf\n", o.Ksmall, o.K, o.E, o.J, o.F);
  } else if (!strcmp(argv[1], "K")) {
    int n = atoi(argv[2]); Tab T(atoi(argv[3]));
    // optional window in physical coordinates
    R x0 = argc > 4 ? strtold(argv[4], 0) : 0, x1 = argc > 5 ? strtold(argv[5], 0) : 1;
    R y0 = argc > 6 ? strtold(argv[6], 0) : 0, y1 = argc > 7 ? strtold(argv[7], 0) : S3 / 3;
    vector<R> best(nth, -1), bxs(nth), bys(nth);
    vector<thread> th;
    for (int t = 0; t < nth; t++) th.emplace_back([&, t] {
      for (int i = t; i <= n; i += nth) for (int j = 0; j <= n; j++) {
        R x = x0 + (x1 - x0) * i / n, y = y0 + (y1 - y0) * j / n;
        if (x * x + y * y < 1e-12L) continue;
        Out o = eval(T, x, y);
        if (o.Ksmall > best[t]) best[t] = o.Ksmall, bxs[t] = x, bys[t] = y;
      }
    });
    for (auto &t : th) t.join();
    int b = 0; for (int t = 1; t < nth; t++) if (best[t] > best[b]) b = t;
    printf("max Ksmall %.10Lf at (%.8Lf, %.8Lf)\n", best[b], bxs[b], bys[b]);
  } else {
    R r0 = strtold(argv[2], 0), r1 = strtold(argv[3], 0);
    int steps = atoi(argv[4]), NO = atoi(argv[5]); Tab T(atoi(argv[6]));
    for (int s = 0; s <= steps; s++) {
      R r = steps ? r0 + (r1 - r0) * s / steps : r0;
      vector<R> sum(nth, 0);
      vector<thread> th;
      for (int t = 0; t < nth; t++) th.emplace_back([&, t] {
        for (int k = t; k < NO; k += nth) {
          R a = (k + 0.5L) * (PI / 6) / NO;
          sum[t] += eval(T, r * cosl(a), r * sinl(a)).F;
        }
      });
      for (auto &t : th) t.join();
      R tot = 0; for (R x : sum) tot += x;
      printf("r %.8Lf mean F %.10Lf\n", r, tot / NO);
      fflush(stdout);
    }
  }
}
