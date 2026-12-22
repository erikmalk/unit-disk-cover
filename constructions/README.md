# A gallery of obstructions

![23 constructions and a unit circle at the same scale](gallery.svg)

Each marker represents a point, not a disk. The drawings center each layout and turn its long principal axis horizontal where one exists. No panel has its own magnification. The outlined circle gives the scale, not a proposed cover. Regenerate both figures with `python3 constructions/gallery.py`.

## Check a configuration

From the repository root, use Python 3.9+ and Clang or GCC with C++17 and `__int128`:

```sh
python3 verify.py --all --native     # every entry, all modes below
python3 verify.py -n 39-C            # one alternate, including its three guard checks
python3 verify.py -n 41 --native     # 41-A, including the native cross-checks
python3 verify.py --witnesses-only   # hashes and explicit covers only, Python only
```

Use the **selector** column after `-n`. The A labels refer to the original directories, which retain their numeric names. Each link opens the exact `points.txt`: a count, then one integer pair per point, both coordinates divided by **100000**. Labels in the explanations start at zero, skipping the count line. Do not reorder the files. Sibling files `expected.json` and `witnesses.json` contain the input hash and reference results, and the deletion centers, respectively. [Formats and proof argument](../verification/README.md).

## Results

**Every row: excluded for open unit disks, zero unresolved branches, no cutoff.** The counts below are from the same binary tile checker on the fixed points, not the Python or arrangement traversals. Nodes include partition search and center subdivision. Counts may depend on sorting order. No test assumes a lattice, disk count, orientation or symmetry of a cover. Center positions range over the real plane, with mutual distances at least two.

| Input | Selector | Formation | Full partitions | Nodes | Also excluded with rims and motion up to |
|---|---|---|---:|---:|---:|
| [38-A](38/points.txt) | `38` | Half-turn | 888 | 111,091 | 0.00020 |
| [39-A](39/points.txt) | `39` | Reflection | 751 | 201,890 | 0.00010 |
| [39-B](39-B/points.txt) | `39-B` | Forced links | 754 | 35,646,161 | — |
| [39-C](39-C/points.txt) | `39-C` | Circular half-turn | 1,527 | 5,140,778 | 0.00005 |
| [39-D](39-D/points.txt) | `39-D` | Descendant of 40-B | 827 | 451,442 | 0.00010 |
| [39-E](39-E/points.txt) | `39-E` | Short, diameter below 2 | 787 | 53,027,168 | — |
| [40-A](40/points.txt) | `40` | Two axes | 751 | 53,956 | 0.00010 |
| [40-B](40-B/points.txt) | `40-B` | Forced triangle | 751 | 207,651 | 0.00007 |
| [40-C](40-C/points.txt) | `40-C` | Circular wheel | 1,427 | 633,675 | 0.00068 |
| [40-D](40-D/points.txt) | `40-D` | Link ladder | 711 | 2,465,894 | — |
| [40-E](40-E/points.txt) | `40-E` | Hollow, no center point | 1,139 | 5,502,422 | — |
| [40-F](40-F/points.txt) | `40-F` | Spur, offset tips | 950 | 552,651 | — |
| [41-A](41/points.txt) | `41` | Rows | 693 | 44,136 | Rim cover exists |
| [41-B](41-B/points.txt) | `41-B` | Join of two 31s | 703 | 97,297 | — |
| [41-C](41-C/points.txt) | `41-C` | Join of two 40s | 792 | 596,951 | — |
| [41-D](41-D/points.txt) | `41-D` | Directional clasp | 706 | 189,764 | — |
| [41-E](41-E/points.txt) | `41-E` | Link ladder | 729 | 162,667 | — |
| [41-F](41-F/points.txt) | `41-F` | Rings, four-site core | 1,517 | 3,181,752 | — |
| [41-G](41-G/points.txt) | `41-G` | Distorted rings, three-site core | 1,590 | 14,803,039 | — |
| [41-H](41-H/points.txt) | `41-H` | Twist, quarter-turn symmetry | 1,206 | 56,279 | — |
| [42-A](42/points.txt) | `42` | Staggered rows | 670 | 55,765 | — |
| [42-B](42-B/points.txt) | `42-B` | Rings | 1,535 | 1,559,034 | — |
| [42-C](42-C/points.txt) | `42-C` | Link ladder | 690 | 43,938 | — |

Open coverage requires distance **strictly less than one**. The last column separately allows every point to move independently by at most the listed Euclidean distance and then counts points on rims as covered. Separation stays at least two. These entries imply fixed-point rim exclusion too; they are not optimal tolerances. A dash makes no additional claim. The widened 41 in the original Python tests is a different input, not a robustness result for 41-A.

For **every** listed set, deleting any one point allows a strict cover. All 927 witnesses can be checked by integer squares. Every proper subset omits at least one point, so each set is inclusion-minimal. This neither establishes the smallest possible obstruction nor settles the question for 37.

We also ran [Bundo and Nakai’s verifier on every row](../PROVENANCE.md#cross-check-with-the-published-verifier). Each directory contains its `bundo-nakai.report.toml` for fixed points and open disks. That verifier enumerates partitions differently, so its counts need not match the table above.

## Why these examples?

We compared plots and fitted point sets at fixed scale, centering them, trying both reflection choices and rotation starts two degrees apart, and alternating minimum squared-distance assignments with best-fit rotations. This is a numerical comparison, not a certified global minimum. The two circular 41s differ by about 0.124 units RMS after matching. Each differs from 41-A by more than 0.28 in these fits. In contrast, several alternative 38s fit 38-A within 0.0035, and small row adjustments at 42 fit 42-A within 0.031. We omitted those variations. The [tests](../tests/test_verification.py) also check an exact invariant: the shortest squared pair distance divided by the squared diameter differs within each size. This rules out similarity, but does not by itself establish a different mechanism.

The ladder examples illustrate one search route with successively fewer points and refitted positions, not literal subsets. The circular examples have irregular angles and radii. See [origins, earlier work and credit](../PROVENANCE.md#circular-constructions).

## Reading the contradictions

A point in two open disks would force their centers less than two units apart. Thus each point in a hypothetical cover has a unique owner. After deleting some points the same disks still cover the rest, with the same owners. This lets us combine statements about **all** covers of different subsets. The [additional checks](../verification/mechanisms.py) exclude the negation of each statement below, separately from the full runs. A few sample deletion covers alone would not prove these implications.

### One pair, two incompatible requirements

In **39-E**, the squared diameter is `39999510916 / 10000000000`, strictly below four. Every pair fits in an open unit disk. Yet without point 6, points 30 and 32 must share a disk; without point 38, they must use different disks. A full cover would have to satisfy both requirements. Run `python3 verify.py -n 39-E` to check the full exclusion and both implications. The two omission covers show that the implications are not vacuous.

### A forced triangle becomes a distant pair

![40-B and 39-D at one scale, with pivot 0 in teal and forced endpoints in orange](triangle.svg)

In **40-B** the squared diameter is exactly 39800500045 / 10000000000, less than four. Without point 4, the owner of 0 must take 30. Without 18, it must take both 35 and 37. In a full cover that disk would have to contain the orange triangle. It is acute, so its smallest enclosing circle is its circumcircle, of radius about 1.00109. The checker uses integer comparisons, not the rounded radius.

In **39-D**, after deletion and refitting, the reason changes. Without 4, the owner of 0 must take 36; without 9, it must take 32. These two points are more than two units apart. **39-B** has the same type of contradiction from a different search: without 20, point 19 must share with 1; without 18, it must share with 37. Points 1 and 37 are more than two units apart.

### Three guards on a circle

In **39-C** and **40-C**, call the owner of the origin (point 0) H. Each of the last three columns gives one deletion and the resulting constraint on H. No single H can meet all three.

| Input | Tips A, B | H misses A | H misses B | H takes A or B |
|---|---|---|---|---|
| 39-C | 19, 38 | delete 1 | delete 20 | delete 16 |
| 40-C | 23, 36 | delete 14 | delete 27 | delete 1 |

39-C has exact half-turn symmetry. 40-C has diameter about 1.98605, strictly below 1.99. Its near threefold appearance is not an exact symmetry assumption.

### Different ways to join two coverable sets

For **41-B** take the first 31 points; for **41-C** take the first 40. Each half forces the origin and (1, 0) into the same disk. Its half-turn forces the origin and (−1, 0) together. The two copies share 21 or 39 points respectively, including the origin. The outer pair is exactly two units apart, too far for an **open** unit disk.

For **41-D**, take the first 22 points. The center covering the origin must have positive x-coordinate. Reflecting across the vertical axis forces it to have negative x-coordinate. The halves share three points including the origin, so their union is impossible. The argument uses symmetry of the point sets, never of a covering.
