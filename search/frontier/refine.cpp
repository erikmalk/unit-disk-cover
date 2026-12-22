// Final numerical fit only. Relaxed assignment sampling is not a proof.
#define ARRANGEMENT_LIBRARY
#include "../../verification/arrangement.cpp"
#include "../walk.hpp"
constexpr bool population = true;
#include "../fit.hpp"
#include <map>
#include <string>

using Vec = array<double, L>;
using Key = vector<Mask>;
struct Mode {
  array<int, N> idx{};
  array<double, D> c{};
  int fresh = 2;
};
map<Key, Mode> bank;
array<int, N> ord;

// Keep one warm start per assignment, ignoring disk labels but not rotation.
void retain(int k, const Boxes &boxes) {
  if (k > K)
    return;
  Key key(k);
  Mode mode;
  for (int j = 0; j < k; ++j) {
    for (Mask m = assigned[j]; m; m &= m - 1) {
      int i = ord[bit(m)];
      mode.idx[i] = j;
      key[j] |= one(i);
    }
    mode.c[2 * j] = (boxes[j].l + boxes[j].r) * .5 / R;
    mode.c[2 * j + 1] = (boxes[j].b + boxes[j].t) * .5 / R;
  }
  sort(key.begin(), key.end());
  bank.emplace(key, mode);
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
  for (int i = 0; i < N; ++i) {
    int j = ord[i];
    p[i] = {llround(x[2 * j] * R), llround(x[2 * j + 1] * R)};
    if (abs(p[i].x) > 2 * R || abs(p[i].y) > 2 * R)
      return false;
  }
  return true;
}
#include "collector.hpp"
#include "clearance.hpp"
#include "shapes.hpp"

struct Run {
  int steps, firstSlack, slack;
  double ridge, load;
};

// Fit each candidate cover, infer the derivative with respect to radius
// from point contact weights, and linearize the most competitive covers.
void coverCuts(const Vec &x, double &target, double temp, bool aspect, System &sys) {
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
    double mass = 0;
    for (int j = 0; j < N; ++j) {
      int k = 2 * m.idx[j];
      double d = hypot(m.c[k] - x[2 * j], m.c[k + 1] - x[2 * j + 1]);
      mass += hypot(g[2 * j], g[2 * j + 1]) / max(d, .1);
    }
    if (aspect)
      fixAspect(g, true);
    else if (N != 39)
      rotateOrbits(g, true);
    double slope = max(.25, mass * radius);
    for (double &v : g)
      v /= slope;
    double clearance = target - val / slope;
    worst = max(worst, clearance);
    sys.add(g, .25, clearance);
  }
  sys.center(worst);
  target = clamp(worst, N == 39 || aspect ? -.001 : -.006, .045);
}

int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  string label = argv[1];
  Run run;
  if (N == 39 && label == "39-E")
    run = {24, 175, 130, .00035, .000002};
  else if (N == 40 && label == "40-E")
    run = {56, 420, 320, .000035, .0004};
  else if (N == 40 && label == "40-F")
    run = {24, 160, 60, .00006, .005};
  else if (N == 41 && label == "41-H")
    run = {72, 420, 320, .00032, .006};
  else
    return 2;
  int count;
  if (!(cin >> count) || count != N)
    return 2;
  Vec x;
  for (double &v : x) {
    if (!(cin >> v))
      return 2;
    v /= R;
  }
  for (int i = 0; i < N; ++i)
    ord[i] = i;
  bool aspect = label == "40-F";
  if (aspect)
    fixAspect(x, false);
  double target = N == 39 ? 0 : .004;
  for (int i = 0; i <= run.steps; ++i) {
    double z = double(i) / run.steps;
    double bound = 2.0005 + (1.99999 - 2.0005) * min(1., z / .58);
    if (N == 39)
      shorten(x, bound);
    else if (aspect)
      fixAspect(x, false);
    else
      rotateOrbits(x, false);
    if (i == run.steps)
      break;
    if (i % (N == 39 ? 6 : 8) == 0 && !gather(x, i ? run.slack : run.firstSlack))
      return 3;
    if (N == 39)
      bank.emplace(Key{one(N) - 1}, Mode{});
    double temp = z < .4 ? 1.5e-5 : z < .75 ? 3e-6 : N == 39 ? 6e-8 : 3e-7;
    System sys;
    coverCuts(x, target, temp, aspect, sys);
    if (N == 39) {
      diameterCuts(x, bound, sys);
      lensCuts(x, .0007 * clamp((.62 - z) * 6., 0., 1.), sys);
    }
    double load = run.load * pow(N == 39 ? .00012 : .003, z);
    auto delta = sys.solve(run.ridge, load * .25);
    double mx = 1e-9;
    for (int j = 0; j < L; ++j)
      mx = max(mx, abs(delta[j]));
    double rate = min(.93, (.028 * (1 - z) + .00065) / mx);
    for (int j = 0; j < L; ++j)
      x[j] += rate * delta[j];
  }
  cout << N << '\n';
  for (int i = 0; i < L; i += 2)
    cout << llround(x[i] * R) << ' ' << llround(x[i + 1] * R) << '\n';
}
