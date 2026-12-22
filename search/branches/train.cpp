// Local numerical search only; the collector is deliberately incomplete.
#define ARRANGEMENT_LIBRARY
#include "../../verification/arrangement.cpp"
#include "../walk.hpp"
#include <map>
constexpr bool population = true;
#include "../fit.hpp"

using Vec = array<double, L>;
using Key = vector<Mask>;
struct Mode {
  array<int, N> idx;
  array<double, D> c;
  int fresh = 2;
};
map<Key, Mode> bank;
array<int, N> ord;
int order;
constexpr double bound = 1.995;

// The circular starts have an origin followed by equally sized sectors.
void project(Vec &x) {
  if (order == 1)
    return;
  int w = N / order;
  x[0] = x[1] = 0;
  double c[3], s[3];
  for (int t = 0; t < order; ++t) {
    double a = 2 * acos(-1) * t / order;
    c[t] = cos(a);
    s[t] = sin(a);
  }
  for (int i = 0; i < w; ++i) {
    double u = 0, v = 0;
    for (int t = 0; t < order; ++t) {
      int j = 2 * (i + 1 + w * t);
      u += x[j] * c[t] + x[j + 1] * s[t];
      v += x[j + 1] * c[t] - x[j] * s[t];
    }
    u /= order;
    v /= order;
    for (int t = 0; t < order; ++t) {
      int j = 2 * (i + 1 + w * t);
      x[j] = u * c[t] - v * s[t];
      x[j + 1] = u * s[t] + v * c[t];
    }
  }
}

void retain(int k, const Boxes &h) {
  Key key(k);
  Mode a{};
  for (int j = 0; j < k; ++j) {
    for (Mask m = assigned[j]; m; m &= m - 1) {
      int i = ord[bit(m)];
      a.idx[i] = j;
      key[j] |= one(i);
    }
    a.c[2 * j] = (h[j].l + h[j].r) * .5 / R;
    a.c[2 * j + 1] = (h[j].b + h[j].t) * .5 / R;
  }
  sort(key.begin(), key.end());
  // Canonicalize the key only; keep the first assignment as the warm start.
  Key tmp = key;
  int w = N / order;
  for (int t = 1; t < order; ++t) {
    for (auto &m : tmp) {
      Mask u = m >> 1;
      m = (m & 1) | ((((u << w) | (u >> (N - 1 - w))) & (one(N - 1) - 1)) << 1);
    }
    sort(tmp.begin(), tmp.end());
    key = min(key, tmp);
  }
  bank.emplace(key, a);
}

bool prepare(const Vec &x) {
  groups.clear();
  for (auto &v : byPoint)
    v.clear();
  n = N;
  sort(ord.begin(), ord.end(), [&](int a, int b) {
    return x[2 * a] * x[2 * a] + x[2 * a + 1] * x[2 * a + 1] <
           x[2 * b] * x[2 * b] + x[2 * b + 1] * x[2 * b + 1];
  });
  for (int i = 0; i < N; i++) {
    int j = ord[i];
    p[i] = {llround(x[2 * j] * R), llround(x[2 * j + 1] * R)};
    if (abs(p[i].x) > 2 * R || abs(p[i].y) > 2 * R)
      return false;
  }
  return true;
}
#include "collector.hpp"  // thin and gather from ../population.hpp, without its driver

// As in step() in fit.hpp, but add a coordinate for the common clearance
// and a linear penalty on it. Each row is a hinge max(0, v - g.dx).
constexpr int H = L + 1;
using Row = array<double, H>;
struct Cut {
  Row g;
  double v;
};
Row epigraph(const vector<Cut> &cuts, double ridge, double penalty) {
  Row dx{};
  for (int it = 0; it < 15; ++it) {
    double h[H][H] = {}, rhs[H] = {};
    for (const auto &[a, v] : cuts) {
      double b = v;
      if (it)
        for (int r = 0; r < H; r++)
          b -= a[r] * dx[r];
      if (b <= 0)
        continue;
      for (int r = 0; r < H; r++)
        if (fabs(a[r]) > 1e-11) {
          rhs[r] += a[r] * b;
          for (int s = 0; s <= r; s++)
            h[r][s] += a[r] * a[s];
        }
    }
    rhs[L] -= penalty;
    Row d;
    for (int i = 0; i < H; ++i) {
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
    for (int i = H - 1; i >= 0; --i) {
      for (int j = i + 1; j < H; ++j)
        d[i] -= h[j][i] * d[j];
      d[i] /= h[i][i];
      descent += d[i] * (rhs[i] - ridge * dx[i]);
    }
    if (descent < 1e-18)
      break;
    double lo = 0, hi = 1;
    for (int j = 0; j < 12; j++) {
      double t = j == 0 ? 1 : .5 * (lo + hi), der = penalty * d[L];
      for (int i = 0; i < H; i++)
        der += ridge * d[i] * (dx[i] + t * d[i]);
      for (const auto &[a, v] : cuts) {
        double b = v, s = 0;
        for (int r = 0; r < H; r++) {
          b -= a[r] * dx[r];
          s += a[r] * d[r];
        }
        if (b > t * s)
          der -= s * (b - t * s);
      }
      if (der <= 0) {
        lo = t;
        if (!j)
          break;
      } else
        hi = t;
    }
    for (int i = 0; i < H; i++)
      dx[i] += d[i] * (lo + hi) * .5;
  }
  return dx;
}

// 40-B: project long pairs, then also constrain them in the linear model.
void shorten(Vec &x) {
  for (int k = 0; k < 32; ++k) {
    double excess = 0;
    for (int i = 0; i < L; i += 2)
      for (int j = 0; j < i; j += 2) {
        double a = x[i] - x[j], b = x[i + 1] - x[j + 1], d2 = a * a + b * b;
        if (d2 <= bound * bound)
          continue;
        double d = sqrt(d2), f = .5 * (1 - bound / d);
        excess = max(excess, d - bound);
        x[i] -= f * a;
        x[i + 1] -= f * b;
        x[j] += f * a;
        x[j + 1] += f * b;
      }
    if (excess < 1e-9)
      break;
  }
}
void lengths(const Vec &x, vector<Cut> &cuts) {
  for (int i = 0; i < L; i += 2)
    for (int j = 0; j < i; j += 2) {
      double a = x[i] - x[j], b = x[i + 1] - x[j + 1], d2 = a * a + b * b;
      if (d2 < (bound - .08) * (bound - .08))
        continue;
      double d = sqrt(d2);
      Row g{};
      g[i] = -a / d;
      g[i + 1] = -b / d;
      g[j] = a / d;
      g[j + 1] = b / d;
      cuts.push_back({g, d - bound});
    }
}

// 40-D first takes 24 updates at a fixed coverage radius.
bool warmup(Vec &x, double ridge) {
  Vec last = x;
  double rate = 1, loss = 1;
  radius = .998;
  for (int i = 0; i < 24; ++i) {
    bool full = i % 8 == 0;
    if (full && !gather(x, i ? 65 : 180))
      return false;
    double t = max(1.e-6, min(2.e-5, sqrt(loss) * .002)), next = 0;
    vector<double> g, viol;
    Vec grad, dx;
    for (auto it = bank.begin(); it != bank.end();) {
      auto &m = it->second;
      double val = fit(x.data(), m.idx.data(), it->first.size(), m.c.data(), grad.data(), t,
                       m.fresh) - 1.85 * t;
      m.fresh = 0;
      if (val > .012) {
        it = bank.erase(it);
        continue;
      }
      ++it;
      if (val < 0)
        next += val * val;
      if (val <= .005) {
        g.insert(g.end(), grad.begin(), grad.end());
        viol.push_back(-val);
      }
    }
    step(viol.size(), g.data(), viol.data(), ridge, dx.data(), 18);
    if (!full && next > loss * 1.005 + 1.e-16 && rate > .05) {
      for (int j = 0; j < L; j++)
        x[j] = (x[j] + last[j]) * .5;
      rate *= .5;
      continue;
    }
    double mx = 1e-9;
    for (double v : dx)
      mx = max(mx, abs(v));
    rate = min(rate * 1.7, 1.);
    double alpha = min(rate, .022 / mx);
    last = x;
    loss = next;
    for (int j = 0; j < L; j++)
      x[j] += alpha * dx[j];
  }
  return true;
}

Row balance(const Vec &x, double &target, double temp, double ridge, double load, bool diameter) {
  vector<Cut> cuts;
  radius = 1 - target;
  double worst = -1;
  for (auto it = bank.begin(); it != bank.end();) {
    auto &m = it->second;
    Vec g;
    double val = fit(x.data(), m.idx.data(), it->first.size(), m.c.data(), g.data(), temp,
                     m.fresh) - 1.85 * temp;
    m.fresh = 0;
    if (val > .014) {
      it = bank.erase(it);
      continue;
    }
    ++it;
    // Estimate the radius derivative from the contact weights.
    double mass = 0;
    for (int j = 0; j < N; j++) {
      int k = 2 * m.idx[j];
      double d = hypot(m.c[k] - x[2 * j], m.c[k + 1] - x[2 * j + 1]);
      mass += hypot(g[2 * j], g[2 * j + 1]) / max(d, .1);
    }
    project(g);
    double slope = max(.25, mass * radius);
    Row row;
    for (int j = 0; j < L; j++)
      row[j] = g[j] / slope;
    row[L] = .25;
    double clearance = target - val / slope;
    worst = max(worst, clearance);
    cuts.push_back({row, clearance});
  }
  cuts.erase(remove_if(cuts.begin(), cuts.end(), [&](const Cut &q) {
    return q.v <= worst - .019;
  }), cuts.end());
  for (auto &q : cuts)
    q.v -= worst;
  if (diameter)
    lengths(x, cuts);
  target = clamp(worst, -.001, .045);
  return epigraph(cuts, ridge, load * .25);
}

int main() {
  static_assert(N >= 39 && N <= 42);
  int steps, count;
  bool diameter;
  double ridge, load;
  if (!(cin >> order >> diameter >> steps >> ridge >> load >> count) || count != N || !steps ||
      order < 1 || order > 3 || (order > 1 && N % order != 1))
    return 2;
  Vec x;
  for (double &v : x) {
    if (!(cin >> v))
      return 2;
    v /= R;
  }
  for (int i = 0; i < N; i++)
    ord[i] = i;
  project(x);
  if (steps < 0 && !warmup(x, ridge))
    return 3;
  steps = abs(steps);
  bool ring = order > 1;
  double target = ring ? .004 : 0;
  double floorTemp = ring ? 3e-7 : diameter ? 1.4e-7 : 1.5e-7;
  double decay = ring ? .003 : diameter ? .00025 : .0005;
  for (int i = 0; i <= steps; ++i) {
    project(x);
    if (diameter)
      shorten(x);
    if (i == steps)
      break; // No further update after the final projection.
    int slack = ring ? (i ? 60 : 160) : diameter ? 200 : (i ? 230 : 300);
    if (i % (diameter ? 6 : 8) == 0 && !gather(x, slack))
      return 3;
    if (diameter)
      bank.emplace(Key{one(N) - 1}, Mode{});
    double z = double(i) / steps;
    double temp = z < .4 ? 1.5e-5 : z < .75 ? 3.e-6 : floorTemp;
    Row delta = balance(x, target, temp, ridge, load * pow(decay, z), diameter);
    double mx = 1e-9;
    for (int j = 0; j < L; j++)
      mx = max(mx, abs(delta[j]));
    double rate = min(.93, (.028 * (1 - z) + .00065) / mx);
    for (int j = 0; j < L; j++)
      x[j] += rate * delta[j];
  }
  cout << N << '\n';
  for (int i = 0; i < L; i += 2)
    cout << llround(x[i] * R) << ' ' << llround(x[i + 1] * R) << '\n';
}
