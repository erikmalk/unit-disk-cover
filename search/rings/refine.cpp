// Numerical replay only: the separation in refresh() is deliberately relaxed.
#define ARRANGEMENT_LIBRARY
#include "../../verification/arrangement.cpp"
#include "../walk.hpp"
constexpr bool population = false;
#include "../fit.hpp"
#include <map>
#include <stdexcept>

using Vec = array<double, L>;
using Key = vector<Mask>;
struct Mode {
  Key key;
  array<int, N> index{};
  array<double, D> centers{};
  int fresh = 2;
};
vector<Mode> bank;
set<Key> keys;

void insertMode(Mode mode) {
  for (size_t j = 0; j < mode.key.size(); ++j)
    for (Mask m = mode.key[j]; m; m &= m - 1)
      mode.index[bit(m)] = j;
  if (keys.insert(mode.key).second) {
    bank.push_back(mode);
  } else if (mode.fresh == 1) {
    // Witnesses replace the warm start without changing iteration order.
    for (Mode &old : bank)
      if (old.key == mode.key) {
        old = mode;
        break;
      }
  }
}

void retain(int k, const Boxes &boxes) {
  if (k > K)
    throw runtime_error("too many disks");
  Mode mode;
  for (int j = 0; j < k; ++j) {
    mode.key.push_back(assigned[j]);
    // The original enumerator emitted integer midpoints (truncate toward zero).
    mode.centers[2 * j] = ((boxes[j].l + boxes[j].r) / 2) / double(R);
    mode.centers[2 * j + 1] = ((boxes[j].b + boxes[j].t) / 2) / double(R);
  }
  insertMode(mode);
}

void roundPoints(const Vec &x) {
  for (int i = 0; i < N; ++i) {
    p[i] = {I(nearbyint(x[2 * i] * R)), I(nearbyint(x[2 * i + 1] * R))};
    if (abs(p[i].x) > 2 * R || abs(p[i].y) > 2 * R)
      throw runtime_error("point out of range");
  }
}

void refresh(const Vec &x, int slack) {
  roundPoints(x);
  candidates.clear();
  groups.clear();
  for (auto &v : byPoint)
    v.clear();
  V = 4 * U;
  if (!enumerate())
    throw runtime_error("arrangement enumeration failed");
  minRadius = R - slack;
  V = 4 * sq(minRadius);
  for (Mask m : candidates) {
    Box a{-3 * R, 3 * R, -3 * R, 3 * R};
    bool ok = true;
    for (int i = 0; i < 5 && ok; ++i)
      ok = tighten(a, m);
    if (!ok)
      continue;
    for (Mask bits = m; bits; bits &= bits - 1)
      byPoint[bit(bits)].push_back(groups.size());
    groups.push_back({m, a});
  }
  for (auto &v : byPoint)
    stable_sort(v.begin(), v.end(), [](int a, int b) {
      return __builtin_popcountll(groups[a].m) > __builtin_popcountll(groups[b].m);
    });
  collect = true;
  walk(one(N) - 1, 0, working);
}

// Check each recorded cover against the current rounded iterate, then re-fit
// its assignment next time with the original center initialization.
void addCover(const Vec &x, const vector<Pt> &cover) {
  roundPoints(x);
  Mode mode;
  mode.fresh = 1;
  Mask seen = 0;
  for (size_t j = 0; j < cover.size(); ++j) {
    Pt c = cover[j];
    for (size_t l = 0; l < j; ++l)
      if (dist2(c, cover[l]) < 4 * U)
        throw runtime_error("overlapping witness disks");
    Mask m = 0;
    for (int i = 0; i < N; ++i)
      if (dist2(c, p[i]) < U)
        m |= one(i);
    seen |= m;
    mode.key.push_back(m);
    mode.centers[2 * j] = c.x / double(R);
    mode.centers[2 * j + 1] = c.y / double(R);
  }
  if (seen != one(N) - 1)
    throw runtime_error("witness does not cover this iterate");
  insertMode(mode);
}

struct Run {
  int iterations, frequency, slack;
  double margin, temperature, ridge, maxStep;
};

double evaluate(const Vec &x, const Run &run, Vec &dx) {
  double loss = 0;
  Vec grad;
  vector<double> g, residual;
  for (Mode &mode : bank) {
    double t = run.temperature;
    double value = fit(x.data(), mode.index.data(), mode.key.size(), mode.centers.data(),
                       grad.data(), t, mode.fresh) - 2.05 * t;
    mode.fresh = 0;
    if (value > .005) {
      keys.erase(mode.key);
      mode.key.clear();
      continue;
    }
    if (value < run.margin + .002) {
      double d = run.margin - value;
      if (d > 0)
        loss += d * d;
      g.insert(g.end(), grad.begin(), grad.end());
      residual.push_back(d);
    }
  }
  auto discard = [](const Mode &mode) { return mode.key.empty(); };
  bank.erase(remove_if(bank.begin(), bank.end(), discard), bank.end());
  step(residual.size(), g.data(), residual.data(), run.ridge, dx.data(), 14);
  return loss;
}

int main(int argc, char **argv) try {
  if (argc != 2 || !(cin >> n) || n != N)
    return 2;
  const map<string, Run> runs{
      {"41-F", {75, 17, 675, .00012, .000012, .001, .0035}},
      {"41-G", {15, 12, 320, .000038, .000002, .00016, .003}},
      {"42-B", {16, 12, 450, .000065, .0000025, .0003, .002}},
  };
  const Run run = runs.at(argv[1]);
  Vec x;
  for (double &v : x) {
    if (!(cin >> v) || !isfinite(v) || abs(v) > 2 * R)
      return 2;
    v /= R;
  }
  map<int, vector<Pt>> covers;
  int it, k;
  while (cin >> it) {
    if (!(cin >> k) || k < 1 || k > K || it < 0 || it >= run.iterations || covers.count(it))
      return 2;
    covers[it].resize(k);
    for (Pt &c : covers[it])
      if (!(cin >> c.x >> c.y) || c.x < -3 * R || c.x > 3 * R || c.y < -3 * R || c.y > 3 * R)
        return 2;
  }
  if (!cin.eof())
    return 2;
  Vec last = x, dx;
  double previous = 1, rate = 1;
  for (it = 0; it < run.iterations; ++it) {
    bool full = it % run.frequency == 0;
    if (full)
      refresh(x, run.slack);
    double loss = evaluate(x, run, dx);
    if (!full && loss > previous * 1.02 + 1e-15 && rate > .02) {
      for (int i = 0; i < L; ++i)
        x[i] = (x[i] + last[i]) * .5;
      rate *= .5;
      continue;
    }
    if (covers.count(it)) {
      addCover(x, covers.at(it));
      covers.erase(it);
    }
    if (!loss)
      continue;
    double largest = 1e-8;
    for (double v : dx)
      largest = max(largest, abs(v));
    rate = min(1., rate * 1.9);
    double alpha = min(rate, run.maxStep / largest);
    last = x;
    previous = loss;
    // The historical Python point update rounded the product before adding.
    for (int i = 0; i < L; ++i) {
      volatile double delta = alpha * dx[i];
      x[i] += delta;
    }
  }
  if (!covers.empty())
    throw runtime_error("unused witness");
  roundPoints(x);
  cout << N << '\n';
  for (int i = 0; i < N; ++i)
    cout << p[i].x << ' ' << p[i].y << '\n';
  return 0;
} catch (const exception &e) {
  cerr << "Ring replay failed: " << e.what() << '\n';
  return 1;
}
