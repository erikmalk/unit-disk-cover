# Branch checkpoint replays

From the repository root, use Python 3.9+ and a C++17 compiler supporting `__int128` (Clang or GCC; set `CXX` to select it). No third-party packages are needed.

```sh
python3 search/branches/replay.py         # all eight
python3 search/branches/replay.py 40-D    # one label, including its prerequisites
```

These are **checkpoint reconstructions**, not full discovery runs. The six text files here contain pre-fit point lists in ticks (100000 per unit), not the published results. Earlier searches, mutations and selection of the successful starts are not replayed. The program builds in a temporary directory and reads `constructions/<label>/points.txt` only to compare all ordered integer coordinate pairs after fitting.

- **39-B:** three successive 44-step fits, rounding to ticks between fits.
- **39-C, 40-C:** 32 and 24 steps with twofold and threefold rotational projection respectively. Tick rounding need not preserve threefold symmetry exactly.
- **39-D:** 32 steps from the selected descendant checkpoint.
- **40-B:** 60 steps with a diameter target of 1.995.
- **42-C, 41-E, 40-D:** fit 42-C for 60 steps. From that computed result, delete index 30 and refit for 41-E. For 40-D instead delete index 25, refit, delete index 29, then take 24 fixed-radius warmup iterations and 36 joint steps. Indices are zero-based. Neither descendant reads a published parent as input.

The trainer reuses the [population collector](../population.hpp) and [center fitter](../fit.hpp). It alternates fitting plausible disk assignments with updates to the sites and a common clearance variable. The approximate collector considers at most seven groups. Floating-point arithmetic and library ordering can change a run; a mismatch exits with an error. **Matching coordinates is not proof of exclusion.** Use the [independent checks](../../constructions/README.md) for that.
