#include <algorithm>
#include <array>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <map>
#include <random>
#include <vector>
using namespace std;
constexpr int N = 42;
constexpr double A = 1.7320508075688772, T = 1.0471975511965976;
struct V {
  double x = 0, y = 0;
  V operator+(V b) const { return {x + b.x, y + b.y}; }
  V operator-(V b) const { return {x - b.x, y - b.y}; }
  V operator*(double s) const { return {x * s, y * s}; }
  V turn() const { return {-y, x}; }
  double dot(V b) const { return x * b.x + y * b.y; }
  double norm() const { return dot(*this); }
  V rot(V r) const { return {x * r.x - y * r.y, x * r.y + y * r.x}; }
};
using P = array<V, N>;
using Key = array<signed char, N>;
struct Cluster {
  P c;
  double a;
  double r;
};
map<Key, Cluster> modes;
long cells = 0;
P p;
V rot(double a) { return {cos(a), sin(a)}; }
// Rigid body frame: lattice origin (x,y) is expressed after undoing the rotation.
void scan(double x, double y, double a, double dx, double dy, double da, double tol, double rad) {
  cells++;
  V r = rot(-a);
  Key k;
  P c;
  double dmax = 0, disp = hypot(dx, dy) + 1.3 * da, limit = (rad + disp) * (rad + disp);
  for (int i = 0; i < N; i++) {
    V q = p[i].rot(r) - V{x, y};
    int u = nearbyint(q.x / (2 * A)), v = nearbyint(q.y / 2);
    double h = q.x - u * (2 * A), l = q.y - 2 * v, d = h * h + l * l,
           e = (abs(h) - A) * (abs(h) - A) + (abs(l) - 1) * (abs(l) - 1);
    if (min(d, e) > limit)
      return;
    dmax = max(dmax, min(d, e));
    if (disp <= tol) {
      int X = 2 * u + (e < d ? (h >= 0 ? 1 : -1) : 0), Y = 2 * v + (e < d ? (l >= 0 ? 1 : -1) : 0);
      k[i] = X * 12 + Y;
      c[i] = {X * A, double(Y)};
    }
  }
  if (disp <= tol) {
    for (int i = N - 1; i >= 0; i--)
      k[i] -= k[0];
    auto it = modes.find(k);
    if (it == modes.end())
      modes[k] = {c, a, dmax};
    else if (it->second.r > dmax)
      it->second = {c, a, dmax};
    return;
  }
  if (da > dx && da > dy) {
    da /= 2;
    scan(x, y, a - da, dx, dy, da, tol, rad);
    scan(x, y, a + da, dx, dy, da, tol, rad);
  } else if (dx > dy) {
    dx /= 2;
    scan(x - dx, y, a, dx, dy, da, tol, rad);
    scan(x + dx, y, a, dx, dy, da, tol, rad);
  } else {
    dy /= 2;
    scan(x, y - dy, a, dx, dy, da, tol, rad);
    scan(x, y + dy, a, dx, dy, da, tol, rad);
  }
}
// Translation eliminated exactly by the smallest enclosing circle of point-minus-center offsets.
struct Ball {
  V z;
  double d = -1;
  int i = -1, j = -1, k = -1;
};
array<int, N> order;
struct Fit {
  double d, der;
  P grad;
};
Fit eval(Cluster &m, double a) {
  P q;
  V r = rot(a);
  for (int i = 0; i < N; i++)
    q[i] = p[i] - m.c[i].rot(r);
  Ball b;
  for (int u = 0; u < N; u++) {
    int i = order[u];
    if ((q[i] - b.z).norm() <= b.d + 1e-13)
      continue;
    b = {q[i], 0, i};
    for (int v = 0; v < u; v++) {
      int j = order[v];
      if ((q[j] - b.z).norm() <= b.d + 1e-13)
        continue;
      V h = q[j] - q[i];
      b = {q[i] + h * .5, h.norm() * .25, i, j};
      for (int w = 0; w < v; w++) {
        int k = order[w];
        if ((q[k] - b.z).norm() <= b.d + 1e-13)
          continue;
        V l = q[k] - q[i];
        double den = 2 * h.turn().dot(l);
        if (abs(den) < 1e-14)
          continue;
        V d = (h * l.norm() - l * h.norm()).turn() * (1 / den);
        b = {q[i] + d, d.norm(), i, j, k};
      }
    }
  }
  Fit f{b.d, 0, {}};
  auto add = [&](int i, double w) {
    V g = (q[i] - b.z) * (2 * w);
    f.grad[i] = g;
    f.der -= g.dot(m.c[i].rot(r).turn());
  };
  if (b.k >= 0) {
    V h = q[b.j] - q[b.i], l = q[b.k] - q[b.i], z = b.z - q[b.i];
    double den = h.turn().dot(l);
    double v = z.turn().dot(l) / den, w = h.turn().dot(z) / den;
    add(b.i, 1 - v - w);
    add(b.j, v);
    add(b.k, w);
  } else if (b.j >= 0) {
    add(b.i, .5);
    add(b.j, .5);
  }
  return f;
}
Fit fit(Cluster &m) {
  double a = m.a, step = .009;
  Fit f = eval(m, a);
  double left = a, right = a;
  Fit lo = f, hi = f;
  for (int j = 0; j < 6 && (lo.der > 0 || hi.der < 0); j++, step *= 2) {
    if (lo.der > 0) {
      left -= step;
      lo = eval(m, left);
    } else {
      right += step;
      hi = eval(m, right);
    }
  }
  for (int j = 0; j < 21 && right > left; j++) {
    a = (left + right) * .5;
    f = eval(m, a);
    if (f.der < 0) {
      left = a;
      lo = f;
    } else {
      right = a;
      hi = f;
    }
  }
  m.a = (left + right) * .5;
  m.r = (lo.d + hi.d) * .5;
  if (hi.der - lo.der > 1e-14) {
    double w = hi.der / (hi.der - lo.der);
    for (int i = 0; i < N; i++)
      lo.grad[i] = lo.grad[i] * w + hi.grad[i] * (1 - w);
  }
  lo.d = m.r;
  return lo;
}
void points() {
  for (auto t : p)
    printf(" %.5f %.5f", t.x, t.y);
  puts("");
  fflush(stdout);
}
int main() {
  // Start with a five-row grid, omitting the origin.
  constexpr int n = 60, omit = 21, seed = 15;
  constexpr double margin = .002, step = .003, tether = .003;
  mt19937 gen(seed);
  for (int i = 0; i < N; i++)
    order[i] = i;
  shuffle(order.begin(), order.end(), gen);
  int t = 0, idx = 0;
  for (int j = 2; j >= -2; j--) {
    int L = abs(j) == 2 ? 7 : 8;
    for (int i = -L; i <= L; i += 2)
      if (idx++ != omit)
        p[t++] = {.125 * i, .25 * j};
  }
  P anchor = p;
  P v{}, v2{};
  for (int it = 0; it <= n; it++) {
    cells = 0;
    double tol = it % 20 == 0 ? .027 : .045;
    if (it % 4 == 0 || it == n)
      scan(0, 0, T / 2, A, .5, T / 2, tol, .997);
    double best = 99, loss = 0;
    int count = 0;
    P g{};
    for (auto it2 = modes.begin(); it2 != modes.end();) {
      auto &m = it2->second;
      Fit f = fit(m);
      best = min(best, f.d);
      double d = 1 + 2 * margin - f.d;
      if (d > 0) {
        loss += d * d;
        count++;
        for (int i = 0; i < N; i++)
          g[i] = g[i] + f.grad[i] * d;
      }
      if (f.d > 1.14)
        it2 = modes.erase(it2);
      else
        ++it2;
    }
    if (it % 4 == 0 || it == n) {
      printf("%d %ld %zu %d %.8f %.8f", it, cells, modes.size(), count, sqrt(best) - 1, loss);
      points();
    }
    if (it == n)
      break;
    for (int i = 0; i < N; i++)
      g[i] = g[i] + (anchor[i] - p[i]) * tether;
    // Average the update with its left-right reflection.
    {
      P gs{};
      for (int i = 0; i < N; i++) {
        for (int j = 0; j < N; j++) {
          if (abs(p[i].x + p[j].x) < 1e-8 && abs(p[i].y - p[j].y) < 1e-8)
            gs[i] = (g[i] + V{-g[j].x, g[j].y}) * .5;
        }
      }
      g = gs;
    }
    for (int i = 0; i < N; i++) {
      v[i] = v[i] * .73 + g[i] * .27;
      v2[i] = v2[i] * .94 + V{g[i].x * g[i].x, g[i].y * g[i].y} * .06;
      double rate = step * (.18 + .82 * pow(1. - double(it) / n, 1.4));
      p[i] = p[i] + V{v[i].x / (sqrt(v2[i].x) + .0006), v[i].y / (sqrt(v2[i].y) + .0006)} * rate;
      if (abs(anchor[i].x) >= .75)
        p[i] = anchor[i];
    }
  }
}
