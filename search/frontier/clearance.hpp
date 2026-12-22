// Like step() in fit.hpp, but with one more coordinate for the clearance
// and a linear penalty on that coordinate. Each row contributes the square
// of max(0, v - a.dx). Solve by damped Newton steps and line search.
struct System {
  static constexpr int H = L + 1;
  using Row = array<double, H>;
  struct Cut {
    Row a;
    double v;
  };
  vector<Cut> cuts;

  void add(const Vec &g, double slope, double value) {
    Row a;
    copy(g.begin(), g.end(), a.begin());
    a[L] = slope;
    cuts.push_back({a, value});
  }

  void center(double worst) {
    cuts.erase(remove_if(cuts.begin(), cuts.end(), [&](const Cut &c) {
      return c.v <= worst - .019;
    }), cuts.end());
    for (auto &c : cuts)
      c.v -= worst;
  }

  Row solve(double ridge, double penalty) const {
    Row dx{};
    for (int it = 0; it < 15; ++it) {
      double h[H][H] = {}, rhs[H] = {};
      for (const auto &[a, v] : cuts) {
        double b = v;
        if (it)
          for (int r = 0; r < H; ++r)
            b -= a[r] * dx[r];
        if (b <= 0)
          continue;
        for (int r = 0; r < H; ++r)
          if (fabs(a[r]) > 1e-11) {
            rhs[r] += a[r] * b;
            for (int s = 0; s <= r; ++s)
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
      for (int j = 0; j < 12; ++j) {
        double t = j == 0 ? 1 : .5 * (lo + hi), der = penalty * d[L];
        for (int i = 0; i < H; ++i)
          der += ridge * d[i] * (dx[i] + t * d[i]);
        for (const auto &[a, v] : cuts) {
          double b = v, s = 0;
          for (int r = 0; r < H; ++r) {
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
      for (int i = 0; i < H; ++i)
        dx[i] += d[i] * (lo + hi) * .5;
    }
    return dx;
  }
};
