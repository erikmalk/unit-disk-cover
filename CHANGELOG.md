# Release notes

## v1.1.0 · Alternate constructions and circular obstructions

Eighteen additional point sets illustrate different ways to obstruct a covering by disjoint open unit disks. Highlights include a 39-point set in which every pair fits in one disk, a circular 40 with no center point, a 41 with quarter-turn symmetry and two joins with shared points. The original five coordinate files are unchanged. The smallest example here still has 38 points; no optimality claim is made.

- [Compare the 23 layouts](constructions/README.md) at one scale and inspect exact coordinates, verification results and geometric explanations.
- Run `python3 verify.py --all --native` with Python 3.9+ and a C++17 compiler supporting `__int128`. The full run checks unrestricted exclusions and 927 single-deletion covers. `--originals` retains a Python-only route for the original five.
- [Numerical replays](search/README.md) reconstruct all 18 additions from pre-fit checkpoints. These runs do not repeat the entire exploratory search.
- We ran Bundo and Nakai’s unmodified verifier on all 23 configurations. It excluded coverage for each fixed set with open disks. [Reports and reproduction instructions](PROVENANCE.md#cross-check-with-the-published-verifier). The results await independent review. The separate candidate 14-point lower bound is unchanged.

Software: MIT. Documentation, illustrations and research data: CC BY 4.0. See [licenses](README.md#licenses) and [origins and credit](PROVENANCE.md#origins-and-credit).

## v1.0.0 · 20 December 2026

[Zenodo archive](https://doi.org/10.5281/zenodo.25463194) · [GitHub release](https://github.com/erikmalk/unit-disk-cover/releases/tag/v1.0.0). One example at each size from 38 through 42, verification and search software, playground and separate candidate lower-bound material.
