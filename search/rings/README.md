# Three ring searches: checkpoint replays

From the repository root, with Python 3.9+ and Clang or GCC supporting C++17
and `__int128` (`CXX` selects the compiler):

```sh
python3 search/rings/replay.py        # regression test: reconstruct and compare all three
python3 search/rings/replay.py 41-G   # or select 41-F, 41-G or 42-B
```

These runs start at **iteration zero of the final independent-disk fit**.
They do not replay the seed sweep, triangular-lattice prefit, or earlier
gradient optimization. Every starting layout has a recorded cover.

| Checkpoint | Original rings, inner to outer | Stages before checkpoint | Output iteration |
|---|---|---|---:|
| [41-F](41-F.txt) | 4 + 17 + 20 | lattice | 75 |
| [41-G](41-G.txt) | 3 + 20 + 18, oval and sixfold distortion | lattice, gradient | 15 |
| [42-B](42-B.txt) | 3 + 19 + 20 | lattice, gradient | 16 |

Each input starts with `N` and `N` integer `x y` lines (100000 ticks per
unit). Each remaining line is `iteration k` followed by `k` disk centers
in ticks. These are warm starts from covers of **earlier** iterates, not
point updates. The replay checks coverage and separation at the corresponding
rounded layout before adding a witness to the next fit.

`refine.cpp` periodically collects plausible assignments at relaxed separation
using [walk.hpp](../walk.hpp), fits their centers and moves the points using
the regularized hinge-loss step in [fit.hpp](../fit.hpp). Equal-size groups
use stable order here. The driver builds in a temporary directory and reads
the published point list only to check the final result, in order. A mismatch
fails the test. Floating-point differences can matter: one coordinate of
42-B is near a half tick and changed by one tick with FMA disabled on ARM64.

This is numerical reconstruction, not an exclusion test. Use the separate
[verification tools](../../verification/) on the published point lists.