# Construction record

These are the selected constructions, not necessarily the earliest successful coordinates at each size. Dates below are Pacific time. Version history here starts with a curated import, not the dates of discovery. No claim of priority is intended.

## Origins and credit

Erik Malkemus initiated and directed this project after a 3Blue1Brown puzzle, proposed exploring forbidden translations of lattice packings and changes of scale, and chose the successive targets. The mathematical starting point was [Bundo and Nakai, arXiv:2612.13642](https://arxiv.org/abs/2612.13642), especially the 43-point construction in §3.1 and the lattice discussion in §4.1. Their work and the earlier literature it cites provide the context for the problem. Our initial grid has five rows of 8, 9, 9, 9 and 8 points, at spacing 1/4. We use the partition and center-subdivision approach with conservative bounds on group membership.

OpenAI coding assistants and subagents working in ContextGrip developed and ran the searches, found the coordinates, wrote the verification programs, tests and documentation, and prepared this software package. The checks share authorship and mathematical ideas. Agreement among them is not external verification or formal proof.

## Selected experiments

- **17 December 2026, 42 points.** Removing the center of the grid left a coverable set. Some changes blocked the lattice search but still admitted unrestricted three-disk covers. Freezing the outer flanks while moving the interior gave the selected symmetric example after rounding to hundredths. This replay targets the rounded construction, not the first exploratory hit.
- **18 December, 41 points.** A row search restored the origin in a seven-point middle band. The first symmetric solution lost exclusion upon rounding. A second fit released the two middle endpoints before rounding. The result with outer guards at x = ±1 is the reference set. Moving just the four points (±1, ±0.23) to (±1.002, ±0.23) gives the widened control.
- **18 December, 40 and 39 points.** Delete the origin, refit and round to multiples of 1/200 for 40. For 39 remove (0.11, 0.45), fit without symmetry, then impose only left-right reflection. The top and bottom rows now have different lengths. See the [exact run choices](search/README.md).
- **18–19 December, 38 points.** The coverable [starting layout](search/seed38.txt) and the final result both have half-turn symmetry. The population sampled new pairs along sheared curves and recombined promising layouts. Trial 827 led to an earlier exclusion after polishing. The selected [trial 1020 checkpoint](search/checkpoint38.txt) precedes the final fit. The 19 December refinement kept five decimal places and raised the verified motion allowance to 0.0002. The original four-decimal layout is not the input here.

The starting layout for 38 is a positive control: centers `(-1157509, 939400)`, `(6536115, -9290368)` and `(11548542, 2487391)`, divided by 6400000, strictly cover it. These centers do not certify anything about the final construction.

## What was preserved

The ordered point files retain the original integer coordinates byte for byte. Each `expected.json` contains the input SHA-256 and reference traversal outputs. The `witnesses.json` files preserve the selected integer centers in point-file order. The 38-point file includes the upper motion witness and the 41-point file includes the rim example. The numerical recipes preserve the selected seeds, intermediate inputs, rounding rules and stopping choices. They are replays, not blind benchmarks or a record of every unsuccessful search.

The software has been consolidated for reuse. A shared Python kernel retains the arithmetic scales of the original runs. The binary tile checker selects open or closed comparisons directly. The numerical trainer uses compile-time sizes and explicit parameters instead of editing C++ source for individual experiments. Checks on the imported software reproduced all five point files, the 38-point population through trial 1020, all Python and native reference counts, and all 200 one-point deletion covers on arm64 macOS, Python 3.9.6 and Apple Clang 21.0.0. Different floating-point environments may diverge. The exact claim concerns the saved inputs.

For an independent check, start with `constructions/38/points.txt` and the mathematical question, rather than the saved group counts or our implementation. A separate solver that makes different choices about enumeration and geometric bounds would be particularly useful.

## Fourteen-point lower bound

- **19 December 2026.** OpenAI coding assistants working in ContextGrip produced the argument in [fourteen/](fourteen/README.md), its Lean formalization and the integer checker. The method starts from Perrault, arXiv:2612.16399, and the preprint *Covering thirteen points by disjoint open unit discs*. No Lean code from Perrault's formalization is used.
- **Audit by a different model.** An Anthropic Claude model then rebuilt the Lean project from scratch, confirmed the axiom list, reran the integer checker and wrote the separate evaluator in `fourteen/independent/`. It did not verify the written error analysis line by line. Agreement between AI models is not external review.
- **What was imported.** Only the six Lean modules the 14-point theorem needs. `Combined.lean` was reduced to the diameter reduction. `Area.lean` and `Components.lean` were trimmed to the lemmas that theorem uses, plus the 10- and 11-point proofs in `Area.lean`; the rebuilt project passes the same axiom audit. `Basic.lean`, `Loss.lean` and `GeometryAudit.lean` are unchanged. `Loss.md`, `recheck.py` and the files in `numericAudit/` are byte-identical to the working copies.
