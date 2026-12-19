void retain(int k, const Boxes &h);
bool collect = false;
// Same exact necessary conditions as place(), extended to incomplete partitions.
// If subdivision runs out of depth without a contradiction, keep the prefix.
bool feasible(Boxes &b, int k, int dep) {
  for (int pass = 0; pass < 5; pass++) {
    I change = 0;
    for (int i = 0; i < k; ++i) {
      Box &a = b[i];
      change += a.r - a.l + a.t - a.b;
      if (!tighten(a, assigned[i]))
        return false;
      for (int j = 0; j < i; ++j) {
        Box &c = b[j];
        if (!separate(a.l, a.r, c.l, c.r, far(a.b, a.t, c.b, c.t)) ||
            !separate(a.b, a.t, c.b, c.t, far(a.l, a.r, c.l, c.r)))
          return false;
      }
    }
    for (int i = 0; i < k; ++i) {
      Box a = b[i];
      change -= a.r - a.l + a.t - a.b;
    }
    if (!change)
      break;
  }
  if (!dep)
    return true;
  int split = -1;
  I biggest = 1;
  for (int i = 0; i < k; ++i) {
    Box a = b[i];
    I w = max(a.r - a.l, a.t - a.b);
    if (w > biggest) {
      split = i;
      biggest = w;
    }
  }
  if (split < 0)
    return true;
  Boxes h;
  copy_n(b.begin(), k, h.begin());
  Box &a = h[split];
  bool x = a.r - a.l >= a.t - a.b;
  I mid = x ? a.l + (a.r - a.l) / 2 : a.b + (a.t - a.b) / 2;
  (x ? a.r : a.t) = mid;
  if (feasible(h, k, dep - 1))
    return true;
  copy_n(b.begin(), k, h.begin());
  (x ? a.l : a.b) = mid;
  return feasible(h, k, dep - 1);
}
bool walk(Mask left, int k, const Boxes &b) {
  for (int id : byPoint[bit(left)]) {
    const auto &g = groups[id];
    if (g.m & ~left)
      continue;
    bool bad = false;
    for (int j = 0; j < k; ++j)
      if (far2(b[j], g.a) < V) {
        bad = true;
        break;
      }
    if (bad) {
      ++prunes;
      continue;
    }
    Boxes h;
    copy_n(b.begin(), k, h.begin());
    h[k] = g.a;
    assigned[k] = g.m;
    if (g.m == left) {
      ++parts;
      if (collect) {
        if (feasible(h, k + 1, 2)) {
          retain(k + 1, h);
        }
      } else if (place(h, k + 1, 0))
        return true;
    } else if (k == 0 || feasible(h, k + 1, 0)) {
      if (walk(left ^ g.m, k + 1, h))
        return true;
    }
    if (stopped)
      break;
  }
  return false;
}
