# 41-point join replays

From the repository root, use Python 3.9+ and a C++17 compiler supporting `__int128` (set `CXX` to select it). No third-party packages are needed.

```sh
python3 search/joins/replay.py       # all three
python3 search/joins/replay.py 41-D  # one label
```

These are **numerical checkpoint reconstructions**, not full discovery runs. Each text file holds a selected half-set **before** fitting, in ticks (100000 per unit). The starts were recovered by retracing the random choices through prior trials. The replay skips that selection process and specializes the [branch optimizer](../branches/train.cpp) in a temporary directory.

- **41-B and 41-C:** Fit 31 and 40 sites respectively for 52 steps, retaining only assignments that separate the two fixed terminals. The pivot and 10 or 19 half-turn pairs are shared. Append the half-turn images of the second terminal and any unpaired guards. The starts are from zero-based trials 36 and 80, respectively.
- **41-D:** Fit 22 sites for 34 steps, penalizing a positive x coordinate for the center covering the pivot. Fix the pivot and let two more sites slide along the y axis. Reflect the other 19 across that axis. The start is from seed 165, zero-based trial 61 with three shared sites, before any separate 37-point reduction.

The script reads `constructions/<label>/points.txt` only after assembly to compare all 41 ordered coordinate pairs. Floating-point and library differences may change the fit; a mismatch exits with an error. This heuristic replay is not a proof of exclusion. See the [independent checks](../../constructions/README.md).
