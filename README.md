# Covering points with disjoint unit disks

[![DOI: 10.5281/zenodo.25463194](https://zenodo.org/badge/DOI/10.5281/zenodo.25463194.svg)](https://doi.org/10.5281/zenodo.25463194)

Can any number of pairwise disjoint open unit disks cover these [38 points](constructions/38/points.txt)? Our integer verifier excludes every placement, including those with arbitrary real centers. It also excludes coverage when rims count and each point may move independently by up to 0.0002.

**Status: computational result awaiting independent review.** If confirmed, the smallest non-coverable set has at most 38 points. Equivalently, if σ is the largest number of points for which coverage is always possible, then σ ≤ 37. We do not establish the minimum.

Our programs and [Bundo and Nakai’s published verifier](https://doi.org/10.5281/zenodo.24749021) agree on all five configurations (38 through 42 points): none can be covered by pairwise disjoint open unit disks. We ran their unmodified software ourselves. This was not a review by Bundo and Nakai or other researchers. Only our own checks address rims and point motion. [Reports and reproduction instructions](PROVENANCE.md#cross-check-with-the-published-verifier).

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

## Five constructions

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
python3 verify.py --all             # also run every Python exclusion
python3 verify.py --all --native    # also build and run the two C++ audits
python3 search/replay.py 38         # regenerate the final coordinates from a checkpoint
python3 -m http.server 8000 --bind 127.0.0.1
```

Open the [local playground](http://127.0.0.1:8000/playground/) after starting the server. Try putting back the omitted point, or switch the 41-point rim example from closed to open. The [playground](playground/) checks the arrangement on screen, not all possible covers.

- [Verification and independent review](verification/README.md): proof argument, witness format, native checks and exporting one-file verifiers.
- [Search recipes](search/README.md): replay each selected experiment, including the full 38-point population. Requires a C++17 compiler with `__int128`, as do the native audits. Floating-point search is not part of the proof.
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

Suggested credit for research materials: Erik Malkemus, [*Covering Points with Disjoint Open Unit Disks: A Non-Coverable 38-Point Configuration and a Candidate 14-Point Lower Bound*](https://github.com/erikmalk/unit-disk-cover), [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Identify the version used and indicate any changes you made.

These licenses do not cover manuscripts or videos. Third-party materials retain their own terms.
