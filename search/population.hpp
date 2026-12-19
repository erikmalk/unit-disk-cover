// These approximate face envelopes and the seven-group cap can miss modes.
// Neither is used in the unrestricted verifiers.
#include <unordered_map>
void thin(Mask left, int k, const Boxes &b) {
  if (k >= 7)
    return;
  for (int id : byPoint[bit(left)]) {
    const auto &g = groups[id];
    if (g.m & ~left)
      continue;
    Boxes h;
    h[k] = g.a;
    bool bad = false;
    for (int j = 0; j < k; j++) {
      Box &a = h[k], &c = h[j];
      c = b[j];
      if (far2(a, c) < V || !separate(a.l, a.r, c.l, c.r, far(a.b, a.t, c.b, c.t)) ||
          !separate(a.b, a.t, c.b, c.t, far(a.l, a.r, c.l, c.r))) {
        bad = true;
        break;
      }
    }
    if (bad)
      continue;
    assigned[k] = g.m;
    if (g.m == left) {
      ++parts;
      if (feasible(h, k + 1, 1))
        retain(k + 1, h);
    } else
      thin(left ^ g.m, k + 1, h);
  }
}

bool gather(const Vec &x, int slack) {
  collect = true;
  if (!prepare(x))
    return false;
  minRadius = R - slack;
  V = 4 * sq(minRadius);
  unordered_map<Mask, Box> env;
  env.reserve(1600);
  // Sample cardinal extrema and pair intersections. Give the defining
  // circle(s) both memberships and accumulate a box for each mask.
  auto add = [&](double a, double b, Mask edge) {
    Mask inside = 0;
    for (int i = 0; i < n; i++)
      if ((p[i].x - a) * (p[i].x - a) + (p[i].y - b) * (p[i].y - b) < U)
        inside |= one(i);
    inside &= ~edge;
    I u = llround(a), v = llround(b);
    for (Mask z = edge;; z = (z - 1) & edge) {
      if (z | inside) {
        auto [it, ok] = env.emplace(z | inside, Box{u, u, v, v});
        if (!ok) {
          auto &q = it->second;
          q.l = min(q.l, u);
          q.r = max(q.r, u);
          q.b = min(q.b, v);
          q.t = max(q.t, v);
        }
      }
      if (!z)
        break;
    }
  };
  for (int i = 0; i < n; i++) {
    for (int s : {-1, 1}) {
      add(p[i].x + s * R, p[i].y, one(i));
      add(p[i].x, p[i].y + s * R, one(i));
    }
    for (int j = 0; j < i; j++) {
      double dx = p[i].x - p[j].x, dy = p[i].y - p[j].y, d = dx * dx + dy * dy;
      if (d > 4 * U || d == 0)
        continue;
      double h = .5 * sqrt((4 * U - d) / d);
      for (double s : {h, -h})
        add((p[i].x + p[j].x) * .5 + s * dy, (p[i].y + p[j].y) * .5 - s * dx, one(i) | one(j));
    }
  }
  for (auto [m, a] : env) {
    I pad = 3;
    a.l -= pad;
    a.r += pad;
    a.b -= pad;
    a.t += pad;
    for (Mask bits = m; bits; bits &= bits - 1)
      byPoint[bit(bits)].push_back(groups.size());
    groups.push_back({m, a});
  }
  thin(one(N) - 1, 0, working);
  return true;
}

int main() {
  static_assert(N == 38);
  init();
  flags = anchor = 0;
  int cnt, seq = 0;
  while (cin >> cnt) {
    if (cnt != N)
      return 2;
    Vec x;
    for (double &a : x) {
      if (!(cin >> a))
        return 2;
      a /= R;
    }
    project(x, false);
    bank.clear();
    double margin, ridge;
    int nit;
    if (!(cin >> nit >> margin >> ridge))
      return 2;
    Vec last = x;
    double rate = 1, loss = 1;
    Score b;
    for (int i = 0; i <= nit; i++) {
      bool full = i % 8 == 0 || i == nit;
      if (full && !gather(x, i < 12 ? 400 : 155)) {
        b.loss = 100;
        break;
      }
      if (i == nit / 2) {
        margin = .000004;
        ridge = .00022;
        loss = 1;
        rate = 1;
      }
      b = eval(x, max(1.4e-6, min(4.e-5, sqrt(loss) * .002)), margin, ridge);
      if (i == nit)
        break;
      if (!full && b.loss > loss * 1.005 + 1e-15 && rate > .04) {
        for (int j = 0; j < L; j++)
          x[j] = (x[j] + last[j]) * .5;
        rate *= .5;
        continue;
      }
      if (i > nit / 2 + 5 && fabs(loss - b.loss) < 1e-13) {
        if (full)
          break;
        i = nit - 1;
        continue;
      }
      rate = min(rate * 1.7, 1.);
      double mx = 1e-10;
      for (double d : b.dx)
        mx = max(mx, abs(d));
      double alpha = min(rate, .016 / mx);
      last = x;
      loss = b.loss;
      for (int j = 0; j < L; j++)
        x[j] += alpha * b.dx[j];
      project(x, false);
    }
    if (b.loss < 1e-8 || b.low > -.000025)
      check(x);
    cout << seq++ << " " << b.loss << " " << b.low << " " << b.neg;
    for (double v : x)
      cout << " " << llround(v * R);
    cout << endl;
  }
}
