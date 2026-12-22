# Covering points with disjoint unit disks

[![Zenodo, all versions](https://zenodo.org/badge/DOI/10.5281/zenodo.25463193.svg)](https://doi.org/10.5281/zenodo.25463193) · [v1.0.0 archive](https://doi.org/10.5281/zenodo.25463194) · [Release notes](CHANGELOG.md)

Can any number of pairwise disjoint open unit disks cover these [38 points](constructions/38/points.txt)? Our integer verifier excludes every placement, including those with arbitrary real centers. It also excludes coverage when rims count and each point may move independently by up to 0.0002.

**Status: computational result awaiting independent review.** If confirmed, the smallest non-coverable set has at most 38 points. Equivalently, if σ is the largest number of points for which coverage is always possible, then σ ≤ 37. We do not establish the minimum.

## Different ways to obstruct a cover

Version 1.1.0 adds **18 examples** to the five row-based formations published in v1.0.0. All 23 are shown at the same scale.

![23 point sets grouped by rows, circles, aspect ratio, forced links and joined constructions. Counts decrease from left to right. A unit circle gives the scale.](constructions/gallery.svg)

[Open the full-size gallery](constructions/gallery.svg) · [Exact coordinates, results and geometric explanations](constructions/README.md)

In the circular row, compare the four-point core of 41-F with the three-point core of 41-G. The wheel 40-C has diameter less than 1.99. Every pair of its points fits in one open unit disk, yet no number of disjoint open unit disks covers the whole set.

The third row ranges from the quarter-turn symmetry of 41-H to the elongated 39-E. Even in 39-E, **every pair fits in one disk**. The [contradiction](constructions/README.md#one-pair-two-incompatible-requirements) comes from two subsets that force opposite answers about whether the same two points share a disk.

The panels show related examples, not 23 distinct mathematical mechanisms. The ring search took inspiration from [Aloupis, Hearn, Iwasawa and Uehara (2012), §4.2](https://2012.cccg.ca/papers/paper13.pdf). [Origins and credit](PROVENANCE.md#origins-and-credit).

Run **`python3 verify.py --all --native`** to check all 23 inputs, including 927 explicit single-deletion covers. Use Python 3.9+ and a C++17 compiler with `__int128` (Clang or GCC). No external packages, network access or search logs are needed. To check one alternate, for example, run `python3 verify.py -n 40-C`.

We also ran [Bundo and Nakai’s published verifier](https://doi.org/10.5281/zenodo.24749021) unmodified on **all 23 configurations**. It returned `non_coverable` in every case for fixed points and open disks. We ran the software ourselves. This is not a review or endorsement by the authors. [Reports and reproduction instructions](PROVENANCE.md#cross-check-with-the-published-verifier).

## Check the main result

Download just [verify38.py](verification/verify38.py) and run it with Python 3.9 or later. No packages, build, network access or saved solver output are needed. From a checkout:

```sh
python3 verification/verify38.py --robust
```

Expected output:

```text
38 points; 108701 tile nodes; 1473 possible groups
EXCLUDED: 21555 partition nodes; 289 full partitions reached; 264839 box nodes; 0 unresolved
```

Omit `--robust` for the ordinary open-disk question. A timeout, exception or unresolved branch is **not** an exclusion. See [why the test covers continuous positions](verification/README.md).

## Row-based formations (A, v1.0.0)

A point must be strictly less than one unit from a center. Center distances must be at least two, so tangency is allowed. In the stronger tests a point on a rim counts as covered; the center separation requirement stays the same.

| Exact input | Symmetry | Test reported here | Full partitions reached | Center boxes visited |
|---|---|---|---:|---:|
| [38](constructions/38/points.txt) | Half-turn | Rims, motion ≤ 0.0002 | 289 | 264,839 |
| [39](constructions/39/points.txt) | Left-right reflection | Rims, motion ≤ 0.0001 | 256 | 65,562 |
| [40](constructions/40/points.txt) | Both axis reflections | Rims, motion ≤ 0.0001 | 208 | 4,164 |
| [41](constructions/41/points.txt) | Both axis reflections | Open | 252 | 3,062 |
| [42](constructions/42/points.txt) | Both axis reflections | Open | 198 | 5,366 |

Each input starts with the count, followed by signed integer pairs. Divide both coordinates by 100000. The files list every point; no symmetry or disk assignments need to be supplied. Each set admits a cover after deleting any one point. The sets are **not nested**. The original 41-point set admits a rim cover; its robust variant moves four points and is a different set.

## Reproduce or explore

```sh
python3 verify.py --witnesses-only  # quick check of inputs and explicit covers, not exclusion
python3 verify.py --originals       # original five, Python only
python3 verify.py --all --native    # full collection, including both original C++ audits
python3 search/replay.py 38         # regenerate the final coordinates from a checkpoint
python3 -m http.server 8000 --bind 127.0.0.1
```

Open the [local playground](http://127.0.0.1:8000/playground/) after starting the server. Try putting back the omitted point, or switch the 41-point rim example from closed to open. The [playground](playground/) illustrates the originals and checks the arrangement on screen, not all possible covers.

- [Verification and independent review](verification/README.md): proof argument, witness format, native checks and exporting one-file verifiers.
- [Search recipes](search/README.md): replay the original five experiments, including the 38-point population through the selected checkpoint, and reconstruct all 18 additions from numerical checkpoints. Floating-point search is not part of the proof.
- [Provenance](PROVENANCE.md): where the constructions came from, which results were reproduced, attribution and AI use.

## The other direction: fourteen points

[fourteen/](fourteen/README.md) contains a candidate computer-assisted proof that every set of at most 14 points can be covered. Lean checks the argument conditional on two numerical estimates, and an integer program checks those estimates. It is also awaiting independent review, and is separate from the constructions above.

## Contact and independent review

Contact Erik Malkemus at [erik@contextgrip.ai](mailto:erik@contextgrip.ai). Independent verification, corrections and inquiries about collaboration are welcome.

To report a discrepancy, identify the exact Git revision and construction, test mode, command, Python/compiler versions and output. For a proposed cover please include the center coordinates and their scale.

## Licenses

Copyright © 2026 Erik Malkemus. Unless otherwise noted:

- **Software** is under the [MIT License](LICENSE). This includes the search and verification code, the Lean proofs in `fourteen/`, tests, scripts and playground code.
- **Documentation, illustrations and research data** are under [Creative Commons Attribution 4.0 International](LICENSE-CC-BY-4.0.txt) (CC BY 4.0) to the extent copyright or similar rights apply. This includes the coordinate lists, witnesses and verification results. No rights are claimed over mathematical facts.

Suggested credit for research materials: Erik Malkemus, [*Covering Points with Disjoint Open Unit Disks: A Non-Coverable 38-Point Configuration and a Candidate 14-Point Lower Bound*](https://github.com/erikmalk/unit-disk-cover), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Cite the specific Zenodo version used and indicate any changes. The badge above links to the concept DOI for all versions.

These licenses do not cover manuscripts or videos. Third-party materials retain their own terms.
