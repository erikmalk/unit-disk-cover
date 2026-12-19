// Reuse the arrangement engine without its command-line entry point.
#define ARRANGEMENT_LIBRARY
#include "../verification/arrangement.cpp"

#ifdef POPULATION
constexpr bool population = true;
#else
constexpr bool population = false;
#endif
#include "walk.hpp"
#include "fit.hpp"
#include <map>
#include <string>
using Vec = array<double, L>;
using Jud = array<int, N>;
using Key = vector<Mask>;
struct Mode {
  Jud idx;
  array<double, D> c;
  int fresh = 2;
};
map<Key, Mode> bank;
Jud ord, rx, ry;
int flags = 0, anchor = 0;
int sym(int i, int m) {
  if (m & 1)
    i = rx[i];
  if (m & 2)
    i = ry[i];
  return i;
}
// Bits 1 and 2 reflect x and y, respectively. The paired layout uses
// their composition only; it has no individual mirrors or row anchors.
bool active(int m) { return N == 38 ? (m == 0 || m == 3) : (m & flags) == m; }
static_assert(N >= 38 && N <= 41);
constexpr int st[] = {0, N == 39 ? 7 : 8, N == 39 ? 16 : 17, N - 17, N - 8, N};
void init() {
  for (int i = 0; i < N; ++i)
    ord[i] = i;
  if (N == 38) {
    for (int i = 0; i < N; ++i) {
      rx[i] = i;
      ry[i] = N - 1 - i;
    }
    return;
  }
  for (int j = 0; j < 5; ++j)
    for (int i = st[j]; i < st[j + 1]; ++i) {
      rx[i] = st[j] + st[j + 1] - 1 - i;
      ry[i] = N == 39 ? i : N - 1 - rx[i];
    }
}
void project(Vec &x, bool grad) {
  Vec y{};
  for (int i = 0; i < N; ++i) {
    for (int m = 0; m <= 3; m++)
      if (active(m)) {
        int j = sym(i, m);
        y[2 * i] += x[2 * j] * (m & 1 ? -1 : 1);
        y[2 * i + 1] += x[2 * j + 1] * (m & 2 ? -1 : 1);
      }
  }
  for (int i = 0; i < L; i++)
    x[i] = y[i] / (N == 38 ? 2 : 1 << __builtin_popcount(flags));
  for (int j = 1; j <= 3; ++j)
    if (anchor & (j == 2 ? 2 : 1)) {
      x[2 * st[j]] = grad ? 0 : -1;
      x[2 * (st[j + 1] - 1)] = grad ? 0 : 1;
    }
}
// Store one warm start per assignment, modulo disk labels and symmetry.
void retain(int k, const Boxes &h) {
  if (k > K)
    return;
  Key key(k), r(k);
  Mode a{};
  for (int j = 0; j < k; j++) {
    for (Mask m = assigned[j]; m; m &= m - 1) {
      int i = ord[bit(m)];
      a.idx[i] = j;
      key[j] |= one(i);
    }
    a.c[2 * j] = (h[j].l + h[j].r) * .5 / R;
    a.c[2 * j + 1] = (h[j].b + h[j].t) * .5 / R;
  }
  sort(key.begin(), key.end());
  for (int s = 1; s <= 3; s++)
    if (active(s)) {
      fill(r.begin(), r.end(), 0);
      for (int i = 0; i < N; i++)
        r[a.idx[i]] |= one(sym(i, s));
      sort(r.begin(), r.end());
      key = min(key, r);
    }
  bank.emplace(key, a);
}
// Keep ord across refreshes: ties in the radial sort can affect the fit.
bool prepare(const Vec &x) {
  candidates.clear();
  groups.clear();
  for (auto &v : byPoint)
    v.clear();
  parts = nodes = prunes = uncertain = diskCount = 0;
  stopped = false;
  n = N;
  limit = 500000;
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

bool setup(const Vec &x, I slack) {
  if (!prepare(x))
    return false;
  V = 4 * U;
  minRadius = R;
  if (!enumerate())
    return false;
  minRadius = R - slack;
  V = 4 * sq(minRadius);
  for (auto m : candidates) {
    Box a = {-3 * R, 3 * R, -3 * R, 3 * R};
    bool ok = true;
    for (int i = 0; i < 5 && ok; i++)
      ok = tighten(a, m);
    if (!ok)
      continue;
    for (Mask bits = m; bits; bits &= bits - 1)
      byPoint[bit(bits)].push_back(groups.size());
    groups.push_back({m, a});
  }
  for (int i = 0; i < n; i++)
    sort(byPoint[i].begin(), byPoint[i].end(), [](int a, int b) {
      return __builtin_popcountll(groups[a].m) > __builtin_popcountll(groups[b].m);
    });
  return true;
}
void emit(const Vec &x) {
  cout << N << '\n';
  for (int j = 0; j < N; j++)
    cout << llround(x[2 * j] * R) << ' ' << llround(x[2 * j + 1] * R) << '\n';
}
void check(const Vec &x) {
  collect = false;
  if (!setup(x, 0))
    return;
  if (walk(one(N) - 1, 0, working)) {
    Boxes h;
    for (int i = 0; i < diskCount; i++)
      h[i] = {answer[i].x, answer[i].x, answer[i].y, answer[i].y};
    retain(diskCount, h);
    return;
  }
  if (!stopped && !uncertain && !population) {
    emit(x);
    exit(0);
  }
}
struct Score {
  double low = 1, loss = 0;
  int neg = 0;
  Vec dx{};
};
Score eval(Vec &x, double t, double margin, double ridge) {
  Score b;
  vector<double> g, viol;
  Vec grad;
  for (auto it = bank.begin(); it != bank.end();) {
    const auto &key = it->first;
    auto &z = it->second;
    double val =
        fit(x.data(), z.idx.data(), key.size(), z.c.data(), grad.data(), t, z.fresh) - t * 1.85;
    z.fresh = 0;
    if (val > (population ? .012 : .009)) {
      it = bank.erase(it);
      continue;
    }
    ++it;
    b.low = min(b.low, val);
    if (val < 0)
      b.neg++;
    if (val < margin)
      b.loss += (margin - val) * (margin - val);
    if (val > margin + (population ? .006 : .005))
      continue;
    project(grad, true);
    g.insert(g.end(), grad.begin(), grad.end());
    viol.push_back(margin - val);
  }
  step(viol.size(), g.data(), viol.data(), ridge, b.dx.data(), 18);
  return b;
}
#ifdef POPULATION
#include "population.hpp"
#else
int main(int argc, char **argv) {
  if (argc != 9)
    return 2;
  init();
  string output = argv[1];
  int iters = atoi(argv[2]), freq = atoi(argv[3]);
  flags = atoi(argv[4]);
  anchor = atoi(argv[5]);
  double margin = atof(argv[6]), ridge = atof(argv[7]);
  int slack = atoi(argv[8]);
  if (iters < 1 || freq < 1 || (output != "candidate" && output != "best" && output != "last"))
    return 2;
  if (N == 38) {
    radius = 1 + margin;
    margin = 0;
  }
  int cnt;
  if (!(cin >> cnt) || cnt != N)
    return 2;
  Vec x;
  for (double &a : x) {
    if (!(cin >> a))
      return 2;
    a /= R;
  }
  project(x, false);
  Vec last = x, peak = x;
  double loss = 1, rate = 1, best = -1;
  for (int it = 0; it < iters; it++) {
    bool full = it % freq == 0 || it == iters - 1;
    if (full) {
      collect = true;
      if (!setup(x, slack))
        return 3;
      walk(one(N) - 1, 0, working);
    }
    double t = max(0.000001, min(.000025, max(margin * .09, sqrt(loss) * .002)));
    Score b = eval(x, t, margin, ridge);
    if (full && b.low > best) {
      best = b.low;
      peak = x;
    }
    if (output != "candidate") {
      if (!b.loss) {
        peak = x;
        break;
      }
    } else if (b.low > -.00003) {
      check(x);
      if (b.neg == 0 && b.loss == 0)
        continue;
    }
    if (!full && b.loss > loss * 1.005 + 1e-16 && rate > .02) {
      for (int j = 0; j < L; j++)
        x[j] = (x[j] + last[j]) / 2;
      rate *= .5;
      continue;
    }
    rate = min(1., rate * 1.8);
    double mx = 0;
    for (double a : b.dx)
      mx = max(mx, abs(a));
    double alpha = min(rate, .009 / max(mx, 1.e-9));
    last = x;
    loss = b.loss;
    for (int j = 0; j < L; j++)
      x[j] += alpha * b.dx[j];
    project(x, false);
  }
  if (output == "candidate") {
    cerr << "No candidate found\n";
    return 4;
  }
  // The historical "last" checkpoint precedes the last attempted update.
  emit(output == "best" ? peak : last);
}
#endif
