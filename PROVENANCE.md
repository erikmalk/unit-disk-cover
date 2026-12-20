# Construction record

These are the selected constructions, not necessarily the earliest successful coordinates at each size. Dates below are Pacific time. Version history begins with a curated import of the research materials. The dates below document the development of the constructions and should not be confused with their dates of public disclosure.

## Origins and credit

Erik Malkemus initiated and directed this project after a 3Blue1Brown puzzle, proposed exploring forbidden translations of lattice packings and changes of scale, and chose the successive targets. The mathematical starting point was [Bundo and Nakai, arXiv:2612.13642](https://arxiv.org/abs/2612.13642), especially the 43-point construction in §3.1 and the lattice discussion in §4.1. Their work and the earlier literature it cites provide the context for the problem. Our initial grid has five rows of 8, 9, 9, 9 and 8 points, at spacing 1/4. We use the partition and center-subdivision approach with conservative bounds on group membership.

OpenAI coding assistants and subagents working in ContextGrip developed and ran the searches, found the coordinates, wrote our verification programs, tests and documentation, and prepared this software package. Our in-house checks share authorship and mathematical ideas. Agreement among them is not external verification or formal proof.

## Selected experiments

- **17 December 2026, 42 points.** Removing the center of the grid left a coverable set. Some changes blocked the lattice search but still admitted unrestricted three-disk covers. Freezing the outer flanks while moving the interior gave the selected symmetric example after rounding to hundredths. This replay targets the rounded construction, not the first exploratory hit.
- **18 December, 41 points.** A row search restored the origin in a seven-point middle band. The first symmetric solution lost exclusion upon rounding. A second fit released the two middle endpoints before rounding. The result with outer guards at x = ±1 is the reference set. Moving just the four points (±1, ±0.23) to (±1.002, ±0.23) gives the widened control.
- **18 December, 40 and 39 points.** Delete the origin, refit and round to multiples of 1/200 for 40. For 39 remove (0.11, 0.45), fit without symmetry, then impose only left-right reflection. The top and bottom rows now have different lengths. See the [exact run choices](search/README.md).
- **18–19 December, 38 points.** The coverable [starting layout](search/seed38.txt) and the final result both have half-turn symmetry. The population sampled new pairs along sheared curves and recombined promising layouts. Trial 827 led to an earlier exclusion after polishing. The selected [trial 1020 checkpoint](search/checkpoint38.txt) precedes the final fit. The 19 December refinement kept five decimal places and raised the verified motion allowance to 0.0002. The original four-decimal layout is not the input here.

The starting layout for 38 is a positive control: centers `(-1157509, 939400)`, `(6536115, -9290368)` and `(11548542, 2487391)`, divided by 6400000, strictly cover it. These centers do not certify anything about the final construction.

## What was preserved

The ordered point files retain the original integer coordinates byte for byte. Each `expected.json` contains the input SHA-256 and reference traversal outputs. The `witnesses.json` files preserve the selected integer centers in point-file order. The 38-point file includes the upper motion witness and the 41-point file includes the rim example. The numerical recipes preserve the selected seeds, intermediate inputs, rounding rules and stopping choices. They are replays, not blind benchmarks or a record of every unsuccessful search.

The software has been consolidated for reuse. A shared Python kernel retains the arithmetic scales of the original runs. The binary tile checker selects open or closed comparisons directly. The numerical trainer uses compile-time sizes and explicit parameters instead of editing C++ source for individual experiments. Checks on the imported software reproduced all five point files, the 38-point population through trial 1020, all Python and native reference counts, and all 200 one-point deletion covers on arm64 macOS, Python 3.9.6 and Apple Clang 21.0.0. Different floating-point environments may diverge. The exact claim concerns the saved inputs.

## Cross-check with the published verifier

On 20 December 2026 we ran the unmodified `disjoint-upper` program from [Bundo and Nakai’s published supplement](https://doi.org/10.5281/zenodo.24749021) on all five coordinate files, without supplying any group assignments. This is a separate implementation of a related method. We performed the runs ourselves, not Bundo and Nakai. Neither the constructions nor the 14-point argument have been independently reviewed by other researchers.

| Points | Partitions evaluated | Original report |
| ---: | ---: | :--- |
| 38 | 32,019 | [`non_coverable`](constructions/38/bundo-nakai.report.toml) |
| 39 | 44,493 | [`non_coverable`](constructions/39/bundo-nakai.report.toml) |
| 40 | 87,130 | [`non_coverable`](constructions/40/bundo-nakai.report.toml) |
| 41 | 89,209 | [`non_coverable`](constructions/41/bundo-nakai.report.toml) |
| 42 | 99,143 | [`non_coverable`](constructions/42/bundo-nakai.report.toml) |

These runs test **fixed points and open disks only**, including the original 41-point set, not its widened variant. They do not test rim coverage, point motion or the 14-point argument. As controls, we reproduced the supplement’s three 43-point reports byte for byte, including the coverable example at spacing 0.2531.

To reproduce the reports, build `disjoint-upper` following the supplement’s instructions. From this repository’s root, set `BN` to that directory and run:

```sh
(
  set -e
  out=$(mktemp -d)
  for n in 38 39 40 41 42; do
    awk 'NR == 1 {print "scale = 100000"; next} {printf "\n[[points]]\nx = %s\ny = %s\n", $1, $2}' \
      "constructions/$n/points.txt" > "$out/$n.toml"
    "$BN/build/release/disjoint_unit_disk_cover" --points-path "$out/$n.toml" \
      --center-discharge --report-path "$out/$n.report.toml" || test "$?" -eq 1
    cmp "constructions/$n/bundo-nakai.report.toml" "$out/$n.report.toml"
  done
)
```

Exit code 1 can also mean `inconclusive`; check the report, not just the exit code. For an independent check, start with the coordinates and the mathematical question rather than our saved counts or implementation.

## Fourteen-point lower bound

- **19 December 2026.** OpenAI coding assistants working in ContextGrip produced the argument in [fourteen/](fourteen/README.md), its Lean formalization and the integer checker. The method starts from Perrault, arXiv:2612.16399, and the preprint *Covering thirteen points by disjoint open unit discs*. No Lean code from Perrault's formalization is used.
- **Audit by a different model.** An Anthropic Claude model then rebuilt the Lean project from scratch, confirmed the axiom list, reran the integer checker and wrote the separate evaluator in `fourteen/independent/`. It did not verify the written error analysis line by line. Agreement between AI models is not external review.
- **What was imported.** Only the six Lean modules the 14-point theorem needs. `Combined.lean` was reduced to the diameter reduction. `Area.lean` and `Components.lean` were trimmed to the lemmas that theorem uses, plus the 10- and 11-point proofs in `Area.lean`; the rebuilt project passes the same axiom audit. `Basic.lean`, `Loss.lean` and `GeometryAudit.lean` are unchanged. `Loss.md`, `recheck.py` and the files in `numericAudit/` are byte-identical to the working copies.
