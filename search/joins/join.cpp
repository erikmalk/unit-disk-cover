// Numerical search only. optimizer.hpp is the specialized branch optimizer.
#include "optimizer.hpp"

void joinGradient(Vec &g) {
  if (N == 22) {
    // Fix the pivot. The next two points may slide along the y axis.
    g[0] = g[1] = g[2] = g[4] = 0;
  } else {
    // Fix both terminals and project shared guard motion onto half-turn pairs.
    fill_n(g.begin(), 4, 0.);
    for (int i = 0; i < N - 21; ++i)
      for (int j : {4 + 4 * i, 5 + 4 * i}) {
        g[j] = .5 * (g[j] - g[j + 2]);
        g[j + 2] = -g[j];
      }
  }
}

bool linkFit(Vec &x, int steps, double ridge, double load) {
  Vec best = x;
  double low = 1, target = .002;
  for (int i = 0; i <= steps; ++i) {
    bool full = i % 5 == 0 || i == steps;
    if (full && !gather(x, i ? 180 : 300))
      return false;
    double z = double(i) / steps, temp = z < .3 ? 1e-5 : z < .65 ? 2e-6 : 2e-7;
    Row dx = balance(x, target, temp, ridge, load * pow(.002, z), false);
    if (full && target < low) {
      low = target;
      best = x;
    }
    if (i == steps || target < -.01)
      break;
    double mx = 1e-10;
    for (int j = 4; j < L; ++j)
      mx = max(mx, abs(dx[j]));
    double rate = min(.95, (.034 * (1 - z) + .0005) / mx);
    for (int j = 4; j < L; ++j)
      x[j] = clamp(x[j] + rate * dx[j], -1.3, 1.3);
    target = clamp(target, -.001, .055);
  }
  x = best;
  return true;
}

bool seamFit(Vec &x, int steps, double ridge, double load) {
  double target = .01;
  for (int i = 0; i <= steps; ++i) {
    if ((i % 3 == 0 || i == steps) && !gather(x, i ? 100 : 200))
      return false;
    double z = double(i) / steps, temp = z < .4 ? 2e-5 : z < .8 ? 5e-6 : 5e-7;
    double penalty = load * pow(.005, z);
    Row dx = balance(x, target, temp, ridge, penalty, false);
    if (target < -.002) {
      target = .001;
      if (!gather(x, 200))
        return false;
      dx = balance(x, target, 5e-6, ridge, penalty, false);
    }
    if (i == steps || target < -.002)
      break;
    target = clamp(target - .002, -.002, .04);
    double mx = 1e-9;
    for (int j = 0; j < L; ++j)
      mx = max(mx, abs(dx[j]));
    double rate = min(.91, (.038 * (1 - z) + .001) / mx);
    for (int j = 0; j < L; ++j)
      x[j] += rate * dx[j];
  }
  return true;
}

int main() {
  static_assert(N == 31 || N == 40 || N == 22);
  int steps, count;
  double ridge, load;
  if (!(cin >> steps >> ridge >> load >> count) || count != N || steps <= 0)
    return 2;
  Vec x;
  for (double &v : x) {
    if (!(cin >> v))
      return 2;
    v /= R;
  }
  order = 1;
  for (int i = 0; i < N; ++i)
    ord[i] = i;
  auto run = N == 22 ? seamFit : linkFit;
  if (!run(x, steps, ridge, load))
    return 3;
  for (int i = 0; i < L; i += 2)
    cout << llround(x[i] * R) << ' ' << llround(x[i + 1] * R) << '\n';
}
