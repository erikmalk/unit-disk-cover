// A local numerical oracle only. Given a partition and k initial centers,
// minimize a smooth maximum of (|p-c|^2-radius^2)/2 and (4-|c-d|^2)/4.
#include <algorithm>
#include <cmath>
#include <cstring>
using namespace std;
constexpr int N = POINT_COUNT, K = 10, D = 2 * K, M = N + K * (K - 1) / 2;
double radius = 1;
struct Edge {
  int a, b;
  double x, y, v, w;
};
struct Model {
  const double *p;
  const int *id;
  int k;
  int d, m;
  Edge e[M];
  double eval(const double *c, double t) {
    m = 0;
    double mx = -1e9;
    for (int j = 0; j < N; ++j) {
      int a = 2 * id[j];
      double x = c[a] - p[2 * j], y = c[a + 1] - p[2 * j + 1];
      double v = .5 * (x * x + y * y - radius * radius);
      e[m++] = {a, -1, x, y, v, 0};
      mx = max(mx, v);
    }
    for (int i = 0; i < d; i += 2)
      for (int j = 0; j < i; j += 2) {
        double x = c[i] - c[j], y = c[i + 1] - c[j + 1];
        double v = 1 - .25 * (x * x + y * y);
        e[m++] = {i, j, -.5 * x, -.5 * y, v, 0};
        mx = max(mx, v);
      }
    double sum = 0;
    for (int j = 0; j < m; ++j) {
      auto &z = e[j];
      sum += z.w = z.v < mx - 40 * t ? 0 : exp((z.v - mx) / t);
    }
    for (int j = 0; j < m; ++j)
      e[j].w /= sum;
    return mx + t * log(sum);
  }
  void refine(double *c, double t, int steps) {
    double f = eval(c, t), ridge = .5;
    for (int iter = 0; iter < steps; ++iter) {
      double g[D] = {}, h[D][D] = {};
      for (int j = 0; j < m; ++j) {
        auto &z = e[j];
        if (!z.w)
          continue;
        int a[] = {z.a, z.a + 1, z.b, z.b + 1};
        double q[] = {z.x, z.y, -z.x, -z.y};
        int r = z.b < 0 ? 2 : 4;
        for (int b = 0; b < r; ++b) {
          g[a[b]] += z.w * q[b];
          for (int l = 0; l < r; ++l)
            h[a[b]][a[l]] += z.w * q[b] * q[l];
        }
        if (r == 2) {
          h[z.a][z.a] += z.w * t;
          h[z.a + 1][z.a + 1] += z.w * t;
        }
      }
      double u[D];
      for (int i = 0; i < d; ++i) {
        h[i][i] += ridge * t;
        u[i] = -g[i] * t;
        for (int j = 0; j <= i; ++j) {
          double x = h[i][j] - g[i] * g[j];
          for (int l = 0; l < j; ++l)
            x -= h[i][l] * h[j][l];
          h[i][j] = j < i ? x / h[j][j] : sqrt(x);
        }
        for (int j = 0; j < i; ++j)
          u[i] -= h[i][j] * u[j];
        u[i] /= h[i][i];
      }
      double descent = 0, sq = 0;
      for (int i = d - 1; i >= 0; --i) {
        for (int j = i + 1; j < d; ++j)
          u[i] -= h[j][i] * u[j];
        u[i] /= h[i][i];
        descent -= u[i] * g[i];
        sq += u[i] * u[i];
      }
      if (descent < 1e-12)
        break;
      double a = min(1., .15 / sqrt(sq)), trial[D];
      int l = 0;
      for (;;) {
        for (int i = 0; i < d; ++i)
          trial[i] = c[i] + a * u[i];
        double q = eval(trial, t);
        if (q <= f - .05 * a * descent) {
          copy_n(trial, d, c);
          f = q;
          break;
        }
        if (++l > 20)
          return;
        a *= .5;
      }
      ridge = max(.01, min(1e3, ridge * (l >= 3 ? 3. : .55)));
    }
  }
};
double fit(const double *p, const int *id, int k, double *c, double *grad, double t, int fresh) {
  if (k > K)
    return -100;
  Model z{p, id, k, 2 * k, 0, {}};
  if (fresh > 1)
    z.refine(c, .012, 24);
  if (fresh)
    z.refine(c, .002, 18);
  if ((!population || fresh) && t < .0003)
    z.refine(c, .0003, 14);
  if (t < .00004)
    z.refine(c, .00004, 14);
  z.refine(c, t, 20);
  double f = z.eval(c, t);
  for (int i = 0; i < N; ++i) {
    grad[2 * i] = -z.e[i].w * z.e[i].x;
    grad[2 * i + 1] = -z.e[i].w * z.e[i].y;
  }
  return f;
}

// Solve the regularized linearized hinge-loss problem in point coordinates.
constexpr int L = 2 * N;
void step(int m, double *g, double *viol, double ridge, double *dx, int iterations) {
  double h[L][L] = {}, rhs[L] = {};
  for (int r = 0; r < L; r++)
    dx[r] = 0;
  for (int it = 0; it < iterations; it++) {
    if (it) {
      memset(h, 0, sizeof(h));
      memset(rhs, 0, sizeof(rhs));
    }
    for (int i = 0; i < m; i++) {
      double *a = g + i * L;
      double v = viol[i];
      if (it) {
        for (int r = 0; r < L; r++)
          v -= a[r] * dx[r];
      }
      if (v <= 0)
        continue;
      for (int r = 0; r < L; r++)
        if (fabs(a[r]) > 1e-11) {
          rhs[r] += a[r] * v;
          for (int s = 0; s <= r; s++)
            h[r][s] += a[r] * a[s];
        }
    }
    double d[L];
    for (int i = 0; i < L; ++i) {
      h[i][i] += ridge;
      d[i] = rhs[i] - ridge * dx[i];
      for (int j = 0; j <= i; ++j) {
        double x = h[i][j];
        for (int l = 0; l < j; ++l)
          x -= h[i][l] * h[j][l];
        h[i][j] = j < i ? x / h[j][j] : sqrt(x);
      }
      for (int j = 0; j < i; ++j)
        d[i] -= h[i][j] * d[j];
      d[i] /= h[i][i];
    }
    double descent = 0;
    for (int i = L - 1; i >= 0; --i) {
      for (int j = i + 1; j < L; ++j)
        d[i] -= h[j][i] * d[j];
      d[i] /= h[i][i];
      descent += d[i] * (rhs[i] - ridge * dx[i]);
    }
    if (descent < 1e-18)
      break;
    double u = 0, v = 1;
    for (int j = 0; j < 12; j++) {
      double t = j == 0 ? 1 : .5 * (u + v), der = 0;
      for (int i = 0; i < L; i++)
        der += ridge * d[i] * (dx[i] + t * d[i]);
      for (int i = 0; i < m; i++) {
        double *a = g + i * L;
        double b = viol[i], s = 0;
        for (int r = 0; r < L; r++) {
          b -= a[r] * dx[r];
          s += a[r] * d[r];
        }
        if (b > t * s)
          der -= s * (b - t * s);
      }
      if (der <= 0) {
        u = t;
        if (j == 0)
          break;
      } else
        v = t;
    }
    for (int i = 0; i < L; i++)
      dx[i] += d[i] * (u + v) * .5;
  }
}
