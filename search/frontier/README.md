# Frontier checkpoint replay

From the repository root, with Python 3 and a C++17 compiler supporting
`__int128` (Clang or GCC; set `CXX` to choose):

```sh
python3 search/frontier/replay.py        # all four
python3 search/frontier/replay.py 40-F   # one label
```

The four `.txt` files are **inputs to the final fit**, not the published
outputs. Each starts with the point count, followed by ordered integer pairs
at 100000 ticks per unit. This replays the selected fit, not the earlier
population search or the choice of checkpoint.

| Label | Updates | Shape constraints |
|---|---:|---|
| 39-E | 24 | Tighten the diameter cap from 2.0005 to 1.99999; gradually remove pressure from two sampled chord bisectors. |
| 40-E | 56 | Half-turn pairs without a fixed center site. |
| 40-F | 24 | Fix the principal standard-deviation ratio at 1.504243 before rounding. |
| 41-H | 72 | Quarter-turn orbits around a fixed origin; cap the radii of two inner orbits at 0.5. |

The fitter samples candidate disk assignments with the shared [population
collector](../population.hpp), fits their centers and adjusts sites and a
common clearance estimate together. It builds in a temporary directory and
compares the rounded pairs in order with `constructions/<label>/points.txt`
without overwriting them. Floating-point or sorting differences can change
the fit; a mismatch exits with an error. This is not an exclusion test. See
the [independent verification instructions](../../verification/).