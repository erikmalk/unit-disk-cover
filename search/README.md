# Replaying the numerical searches

Run any of these from the repository root with Python 3.9+ and a C++17 compiler supporting `__int128` (Clang or GCC; set `CXX` to select the executable). No Python packages are required.

```sh
python3 search/replay.py 42
python3 search/replay.py 41
python3 search/replay.py 40
python3 search/replay.py 39
python3 search/replay.py 38
python3 search/replay.py 38 --population  # much longer; regenerate the checkpoint first
```

Each command builds in a temporary directory, generates coordinates, then compares them in order with `constructions/N/points.txt`. It does not overwrite the construction. The 40- and 39-point runs read the preceding construction directly, so there is no need to run the commands in order. All coordinate files start with the point count and use 100000 ticks per unit.

**Search is not verification.** These are selected successful runs, not exhaustive searches. Floating-point arithmetic, library sort order and random sampling can change the trajectory across platforms. A mismatch exits with an error; it does not invalidate the saved coordinates. Use the [verification tools](../verification/) to check exclusion, independently of the search.

## Reconstruct the 18 additions in v1.1.0

Use the same prerequisites as above. These four commands replay the selected numerical fits from saved checkpoints, then compare the ordered coordinates against the published sets. They do not repeat the full seed searches. Pass a single label to the appropriate script to reconstruct just one example.

```sh
python3 search/branches/replay.py  # 39-B/C/D, 40-B/C/D, 41-E, 42-C
python3 search/joins/replay.py     # 41-B/C/D
python3 search/rings/replay.py     # 41-F/G, 42-B
python3 search/frontier/replay.py  # 39-E, 40-E/F, 41-H
```

The [branches](branches/README.md), [joins](joins/README.md), [rings](rings/README.md) and [shape fits](frontier/README.md) describe what precedes each checkpoint. On arm64 macOS with Apple Clang 21 all 18 outputs matched. These are optional floating-point reconstructions, not part of the integer proof; for example, changing fused multiply-add behavior can change a rounded coordinate of 42-B.

## What each original command reproduces

- **42:** `lattice.cpp` removes the origin from a five-row grid. It searches translations and rotations of a triangular lattice, fitting each assignment by enclosing the point-minus-center offsets in a minimum circle. Momentum updates move the points while freezing the flanks at |x| ≥ 0.75. The best recorded lattice gap selects the iterate to round to hundredths. Lattice failure alone says nothing conclusive about unrestricted covers.
- **41:** `seed41.txt` starts with five rows of lengths 8, 9, 7, 9, 8. Fit with both reflections and six side points fixed in x. Then release the middle two, optimize for a larger margin, and round the best layout to hundredths.
- **40:** Delete the origin from the saved 41-point set. Fit with both reflections, then polish at three margins. Randomly round to multiples of 0.005, moving the side guards to x = ±1.005. Reuse previous covers to skip layouts they still cover. Replay through the selected open-disk candidate at trial 180 (seed 40, zero-based).
- **39:** Delete (0.11, 0.45) from the saved 40-point set, fit without symmetry, then restore left-right reflection. Round to thousandths with outer side pairs at x = ±1.001. Trial 14 (seed 39) passes the closed-disk screen allowing 10 ticks of motion.
- **38:** `checkpoint38.txt` holds the antipodal pairs from trial 1020 **before** final polishing. Optimize for coverage radius 1.00021 at fixed center separation 2, then round to ticks. The target radius is a training parameter, not a certified tolerance. `--population` starts instead from the coverable layout `seed38.txt`, samples and recombines paired layouts with seed 82926, and checks trial 1020 against the checkpoint before polishing it.

## Shared trainer

For 41 through 38, `train.cpp` includes the [arrangement engine](../verification/arrangement.cpp) without its CLI entry point. `walk.hpp` extends the box tests to partial partitions. Periodically the trainer relaxes separation to collect plausible disk assignments. It keeps a set of distinct assignments modulo symmetry and reuses each one's fitted centers.

`fit.hpp` adjusts centers to minimize a smooth maximum of coverage and separation violations. A regularized Newton step then moves the **points** to make the most promising assignments harder to fit. The driver selects either the first candidate passing a screen, the best refreshed score, or the last pre-update layout, according to the run. These fits consider at most ten groups; the faster population pass in `population.hpp` uses approximate envelopes and at most seven. Neither restriction belongs in the proof.
