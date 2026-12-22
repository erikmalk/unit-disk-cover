# Construction record

These are the selected constructions, not necessarily the earliest successful coordinates at each size. Dates below are Pacific time. Version history begins with a curated import of the research materials. The dates below document the development of the constructions and should not be confused with their dates of public disclosure.

## Origins and credit

Erik Malkemus initiated and directed this project after a 3Blue1Brown puzzle, proposed exploring forbidden translations of lattice packings and changes of scale, and chose the successive targets. The mathematical starting point was [Bundo and Nakai, arXiv:2612.13642](https://arxiv.org/abs/2612.13642), especially the 43-point construction in §3.1 and the lattice discussion in §4.1. Their work and the earlier literature it cites provide the context for the problem. Our initial grid has five rows of 8, 9, 9, 9 and 8 points, at spacing 1/4. We use the partition and center-subdivision approach with conservative bounds on group membership.

OpenAI coding assistants and subagents working in ContextGrip developed and ran the searches, found the coordinates, wrote our verification programs, tests and documentation, and prepared this software package. Our in-house checks share authorship and mathematical ideas. Agreement among them is not external verification or formal proof.

### Circular constructions

Greg Aloupis, Robert A. Hearn, Hirokazu Iwasawa and Ryuhei Uehara, [*Covering Points with Disjoint Unit Disks*](https://2012.cccg.ca/papers/paper13.pdf), CCCG 2012, §4.2 and Figure 7, directly inspired our concentric-ring search. They reported a computer search on 45 points spaced regularly on three concentric circles: 3, 21 and 21 points at radii 0.1, 0.721 and 1.0001. They distinguished this evidence from their analytical 50-point construction. They also described partitioning points and subdividing rectangles of possible centers.

For a specified alignment of those rings, see Emre Canatan, [*Forty-five points that cannot be covered by disjoint unit disks: a computer-assisted proof*](https://doi.org/10.5281/zenodo.23414161). The checks in this release concern our own point sets, not the historical 45.

Our searches varied populations, phases, radii and individual positions. The 42-B fit started from 3 + 19 + 20; 41-F from 4 + 17 + 20; and 41-G from a distorted 3 + 20 + 18. A later search recombined half-turn sectors for 39-C and added a three-site orbit to a wheel before refitting for 40-C. These are irregular arrangements, not subsets of the published 45 or claims of priority for using circles. The integer coordinates, not the idealized starting circles, define the examples.

The ring experiments also contributed to the original row constructions. Our 41-point row search reused pruning and fitting routines developed during the ring search. The 40- and 39-point searches built on that code. The row coordinates did not come from deleting points from the 45.

### Other additions in v1.1.0

The link search started from local guard patterns, independently of the original row coordinates. Two copies of a pattern forcing a common disk gave a 47-site starting obstruction. Deleting and refitting led to the ladder (42-C, 41-E, 40-D) and ultimately 39-B. These are not nested sets, and the original link argument does not automatically transfer. The two 41-site joins instead share supporting points between half-turn copies. The clasp uses reflection and a constraint on center position.

Experiments with overlapping forced pairs and a diameter target produced 40-B. Removing a site and refitting, eventually without the diameter target, gave 39-D. A separate refinement under a diameter constraint gave 39-E. The [catalog](constructions/README.md) distinguishes these origins from the implications checked on the final coordinates.

41-H came from a quarter-turn fit. A different 41-point layout in that search led to 40-E by removing the central point, moving groups of points together and relaxing quarter-turn symmetry to half-turn symmetry. The intermediate-aspect search produced 40-F by fitting a prescribed ratio of principal standard deviations. The third row compares shapes, not a descent sequence.

The [numerical replays](search/README.md) reconstruct all 18 additions from selected checkpoints, not from the entire exploratory search. For the ladder and the three larger ring examples we generated deletion witnesses with the public tile program; the other additions use selected saved witnesses. All are checked directly against the published lists.

## Original five experiments (v1.0.0)

- **17 December 2026, 42 points.** Removing the center of the grid left a coverable set. Some changes blocked the lattice search but still admitted unrestricted three-disk covers. Freezing the outer flanks while moving the interior gave the selected symmetric example after rounding to hundredths. This replay targets the rounded construction, not the first exploratory hit.
- **18 December, 41 points.** A row search restored the origin in a seven-point middle band. The first symmetric solution lost exclusion upon rounding. A second fit released the two middle endpoints before rounding. The result with outer guards at x = ±1 is the reference set. Moving just the four points (±1, ±0.23) to (±1.002, ±0.23) gives the widened control.
- **18 December, 40 and 39 points.** Delete the origin, refit and round to multiples of 1/200 for 40. For 39 remove (0.11, 0.45), fit without symmetry, then impose only left-right reflection. The top and bottom rows now have different lengths. See the [exact run choices](search/README.md).
- **18–19 December, 38 points.** The coverable [starting layout](search/seed38.txt) and the final result both have half-turn symmetry. The population sampled new pairs along sheared curves and recombined promising layouts. Trial 827 led to an earlier exclusion after polishing. The selected [trial 1020 checkpoint](search/checkpoint38.txt) precedes the final fit. The 19 December refinement kept five decimal places and raised the verified motion allowance to 0.0002. The original four-decimal layout is not the input here.

The starting layout for 38 is a positive control: centers `(-1157509, 939400)`, `(6536115, -9290368)` and `(11548542, 2487391)`, divided by 6400000, strictly cover it. These centers do not certify anything about the final construction.

## What was preserved from the original five

The ordered point files retain the original integer coordinates byte for byte. Each `expected.json` contains the input SHA-256 and reference traversal outputs. The `witnesses.json` files preserve the selected integer centers in point-file order. The 38-point file includes the upper motion witness and the 41-point file includes the rim example. The numerical recipes preserve the selected seeds, intermediate inputs, rounding rules and stopping choices. They are replays, not blind benchmarks or a record of every unsuccessful search.

The software has been consolidated for reuse. A shared Python kernel retains the arithmetic scales of the original runs. The binary tile checker selects open or closed comparisons directly. The numerical trainer uses compile-time sizes and explicit parameters instead of editing C++ source for individual experiments. Checks on the imported software reproduced all five point files, the 38-point population through trial 1020, all Python and native reference counts, and all 200 one-point deletion covers on arm64 macOS, Python 3.9.6 and Apple Clang 21.0.0. Different floating-point environments may diverge. The exact claim concerns the saved inputs.

## Cross-check with the published verifier

On 22 December 2026 we ran the unmodified `disjoint-upper` program from [Shuya Bundo and Takuto Nakai’s published supplement](https://doi.org/10.5281/zenodo.24749021) to [*Improved Bounds for Two Unit Disk Covering Problems*, §3.1](https://arxiv.org/abs/2612.13642) on all 23 point sets. We supplied no group assignments. All 23 archived reports say `non_coverable`. The original five reports matched our 20 December runs byte for byte.

For **39-E** the first run at scale 100000 was inconclusive. We multiplied all coordinate numerators and the denominator by 1000. This leaves the rational points unchanged but allows finer subdivision. The run at scale 100000000 completed and is the one reported below. The other 22 runs use scale 100000.

This is a separate implementation of a related method. We performed these runs ourselves, not Bundo and Nakai. Neither the constructions nor the 14-point argument have been independently reviewed by other researchers.

| Construction | Partitions evaluated | Verifier report |
| :--- | ---: | :--- |
| 38-A | 32,019 | [`non_coverable`](constructions/38/bundo-nakai.report.toml) |
| 39-A | 44,493 | [`non_coverable`](constructions/39/bundo-nakai.report.toml) |
| 39-B | 33,797 | [`non_coverable`](constructions/39-B/bundo-nakai.report.toml) |
| 39-C | 27,990 | [`non_coverable`](constructions/39-C/bundo-nakai.report.toml) |
| 39-D | 31,560 | [`non_coverable`](constructions/39-D/bundo-nakai.report.toml) |
| 39-E | 42,121 | [`non_coverable`](constructions/39-E/bundo-nakai.report.toml) |
| 40-A | 87,130 | [`non_coverable`](constructions/40/bundo-nakai.report.toml) |
| 40-B | 38,265 | [`non_coverable`](constructions/40-B/bundo-nakai.report.toml) |
| 40-C | 26,843 | [`non_coverable`](constructions/40-C/bundo-nakai.report.toml) |
| 40-D | 44,475 | [`non_coverable`](constructions/40-D/bundo-nakai.report.toml) |
| 40-E | 39,799 | [`non_coverable`](constructions/40-E/bundo-nakai.report.toml) |
| 40-F | 29,957 | [`non_coverable`](constructions/40-F/bundo-nakai.report.toml) |
| 41-A | 89,209 | [`non_coverable`](constructions/41/bundo-nakai.report.toml) |
| 41-B | 34,036 | [`non_coverable`](constructions/41-B/bundo-nakai.report.toml) |
| 41-C | 29,097 | [`non_coverable`](constructions/41-C/bundo-nakai.report.toml) |
| 41-D | 27,952 | [`non_coverable`](constructions/41-D/bundo-nakai.report.toml) |
| 41-E | 56,013 | [`non_coverable`](constructions/41-E/bundo-nakai.report.toml) |
| 41-F | 84,948 | [`non_coverable`](constructions/41-F/bundo-nakai.report.toml) |
| 41-G | 62,795 | [`non_coverable`](constructions/41-G/bundo-nakai.report.toml) |
| 41-H | 36,820 | [`non_coverable`](constructions/41-H/bundo-nakai.report.toml) |
| 42-A | 99,143 | [`non_coverable`](constructions/42/bundo-nakai.report.toml) |
| 42-B | 101,127 | [`non_coverable`](constructions/42-B/bundo-nakai.report.toml) |
| 42-C | 50,103 | [`non_coverable`](constructions/42-C/bundo-nakai.report.toml) |

These runs test **fixed points and open disks only**, including the original 41-point set, not its widened variant. They do not test rim coverage, point motion or the 14-point argument. As controls, we reproduced the supplement’s three 43-point reports byte for byte, including the coverable example at spacing 0.2531.

To reproduce the reports, download `unit-disk-covering-bounds-supplement.zip` (SHA-256 `be310d9f53ccbc966a6826452dd05e0063fdebacf80cc90011e4ecfa215bf5cf`) from the supplement above. Build `disjoint-upper` following its README. This is a separate run from our `verify.py`. From this repository’s root, set `BN` to the extracted `disjoint-upper` directory and run:

```sh
(
  set -e
  out=$(mktemp -d)
  for dir in constructions/[0-9]*; do
    n=${dir##*/}
    factor=1
    if [ "$n" = 39-E ]; then factor=1000; fi
    awk -v f="$factor" 'NR == 1 {printf "scale = %d\n", 100000*f; next} {printf "\n[[points]]\nx = %d\ny = %d\n", $1*f, $2*f}' \
      "$dir/points.txt" > "$out/$n.toml"
    "$BN/build/release/disjoint_unit_disk_cover" --points-path "$out/$n.toml" \
      --center-discharge --report-path "$out/$n.report.toml" || test "$?" -eq 1
    grep -qx "status = 'non_coverable'" "$out/$n.report.toml"
    cmp "$dir/bundo-nakai.report.toml" "$out/$n.report.toml"
  done
)
```

Exit code 1 can also mean `inconclusive`; check the report, not just the exit code. For an independent check, start with the coordinates and the mathematical question rather than our saved counts or implementation.

## Fourteen-point lower bound

- **19 December 2026.** OpenAI coding assistants working in ContextGrip produced the argument in [fourteen/](fourteen/README.md), its Lean formalization and the integer checker. The method starts from Perrault, arXiv:2612.16399, and the preprint *Covering thirteen points by disjoint open unit discs*. No Lean code from Perrault's formalization is used.
- **Audit by a different model.** An Anthropic Claude model then rebuilt the Lean project from scratch, confirmed the axiom list, reran the integer checker and wrote the separate evaluator in `fourteen/independent/`. It did not verify the written error analysis line by line. Agreement between AI models is not external review.
- **What was imported.** Only the six Lean modules the 14-point theorem needs. `Combined.lean` was reduced to the diameter reduction. `Area.lean` and `Components.lean` were trimmed to the lemmas that theorem uses, plus the 10- and 11-point proofs in `Area.lean`; the rebuilt project passes the same axiom audit. `Basic.lean`, `Loss.lean` and `GeometryAudit.lean` are unchanged. `Loss.md`, `recheck.py` and the files in `numericAudit/` are byte-identical to the working copies.
