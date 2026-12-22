// Shape constraints for the numerical search only. Coordinates are in units.
#include <complex>

// Consecutive rotated copies: average in the frame of the representative.
void rotateOrbits(Vec &x, bool gradient) {
  constexpr int k = N == 41 ? 4 : 2, hub = N % k;
  if (hub)
    x[0] = x[1] = 0;
  double c[k], s[k];
  for (int j = 0; j < k; ++j) {
    double a = j * 2 * acos(-1.) / k;
    c[j] = cos(a);
    s[j] = sin(a);
  }
  for (int i = 0; i < N / k; ++i) {
    double u = 0, v = 0;
    for (int j = 0; j < k; ++j) {
      int t = 2 * (hub + k * i + j);
      u += x[t] * c[j] + x[t + 1] * s[j];
      v += x[t + 1] * c[j] - x[t] * s[j];
    }
    u /= k;
    v /= k;
    if (hub && !gradient && (i == 1 || i == 2)) {
      double r = hypot(u, v);
      if (r > .5) {
        u *= .5 / r;
        v *= .5 / r;
      }
    }
    for (int j = 0; j < k; ++j) {
      int t = 2 * (hub + k * i + j);
      x[t] = u * c[j] - v * s[j];
      x[t + 1] = v * c[j] + u * s[j];
    }
  }
}

// 40-F: project onto the required ratio of principal standard deviations.
// Save the normal so that the next gradients can be made tangent.
Vec aspectNormal;
void fixAspect(Vec &x, bool gradient) {
  constexpr double ratio = 1.504243;
  if (gradient) {
    double d = 0;
    for (int i = 0; i < L; ++i)
      d += x[i] * aspectNormal[i];
    for (int i = 0; i < L; ++i)
      x[i] -= d * aspectNormal[i];
    return;
  }
  for (int it = 0; it < 5; ++it) {
    double u = 0, v = 0, p = 0, q = 0;
    for (int i = 0; i < L; i += 2) {
      u += x[i];
      v += x[i + 1];
    }
    u /= N;
    v /= N;
    for (int i = 0; i < L; i += 2) {
      double a = x[i] - u, b = x[i + 1] - v;
      p += a * a - b * b;
      q += 2 * a * b;
    }
    double phi = .5 * atan2(q, p), c = cos(phi), s = sin(phi), xx = 0, yy = 0;
    for (int i = 0; i < L; i += 2) {
      double a = x[i] - u, b = x[i + 1] - v;
      double m = a * c + b * s, n = -a * s + b * c;
      xx += m * m;
      yy += n * n;
    }
    xx = sqrt(xx);
    yy = sqrt(yy);
    for (int i = 0; i < L; i += 2) {
      double a = x[i] - u, b = x[i + 1] - v;
      double m = (a * c + b * s) / xx, n = ratio * (a * s - b * c) / yy;
      aspectNormal[i] = m * c - n * s;
      aspectNormal[i + 1] = m * s + n * c;
    }
    double length = 0;
    for (double a : aspectNormal)
      length += a * a;
    length = sqrt(length);
    for (double &a : aspectNormal)
      a /= length;
    double d = (xx - ratio * yy) / length;
    if (fabs(d) < 1e-12)
      break;
    for (int i = 0; i < L; ++i)
      x[i] -= d * aspectNormal[i];
  }
}

// 39-E: shorten long pairs symmetrically, then linearize the same bound.
void shorten(Vec &x, double bound) {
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
      return;
  }
}

void diameterCuts(const Vec &x, double bound, System &sys) {
  for (int i = 0; i < L; i += 2)
    for (int j = 0; j < i; j += 2) {
      double a = x[i] - x[j], b = x[i + 1] - x[j + 1], d2 = a * a + b * b;
      if (d2 < (bound - .08) * (bound - .08))
        continue;
      double d = sqrt(d2);
      Vec row{};
      row[i] = -a / d;
      row[i + 1] = -b / d;
      row[j] = a / d;
      row[j + 1] = b / d;
      sys.add(row, 0, d - bound);
    }
}

// Sample the bisectors of two chords. At each sample choose the pair of
// guards that most discourages fitting a separate disk, then differentiate
// the three corresponding margins with that choice held fixed.
using Z = complex<double>;
Z site(const Vec &x, int i) { return {x[2 * i], x[2 * i + 1]}; }

double separationMargin(Z p, Z q) {
  Z h = (p + q) * .5, w = (p - q) * .5;
  Z apex = w * Z(0, sqrt(1. / norm(w) - 1));
  return 2 - max(abs(h + apex), abs(h - apex));
}

void lensCuts(const Vec &x, double pressure, System &sys) {
  if (!pressure)
    return;
  constexpr int chords[][2] = {{31, 34}, {35, 38}};
  constexpr int pairs[][2] = {{30, 36}, {35, 37}, {31, 37}, {30, 38}, {31, 35}, {32, 38},
                              {34, 36}, {33, 35}, {30, 34}, {30, 32}, {33, 37}, {31, 33}};
  for (const auto &chord : chords) {
    const int i = chord[0], j = chord[1];
    Z m = .5 * (site(x, i) + site(x, j)), axis = (site(x, i) - site(x, j)) * .5;
    for (int step = -4; step <= 4; ++step) {
      Z offset(0, .010762059674605154 * step * .25), mid = m + offset * axis;
      int a = -1, b = -1;
      double best = -1;
      for (auto [r, s] : pairs) {
        if (i == r || j == r || i == s || j == s)
          continue;
        Z p = site(x, r) - mid, q = site(x, s) - mid, w = (p - q) * .5;
        if (norm(w) < 1e-8 || norm(w) > .22)
          continue;
        double value = min({abs(p) - 1, abs(q) - 1, separationMargin(p, q)});
        if (value > best) {
          best = value;
          a = r;
          b = s;
        }
      }
      if (a < 0 || best > .006)
        continue;
      for (int kind = 0; kind < 3; ++kind) {
        auto margin = [&](const Vec &u) {
          Z center = (site(u, i) + site(u, j) + offset * (site(u, i) - site(u, j))) * .5;
          Z p = site(u, a) - center, q = site(u, b) - center;
          return kind == 2 ? separationMargin(p, q) : abs(kind ? p : q) - 1;
        };
        double value = margin(x);
        if (value > .009)
          continue;
        Vec row{};
        for (int r : {i, j, a, b})
          for (int k : {2 * r, 2 * r + 1}) {
            Vec u = x;
            u[k] += 1e-7;
            row[k] = pressure * 1e7 * (margin(u) - value);
          }
        sys.add(row, 0, pressure * (.00017 - value));
      }
    }
  }
}
