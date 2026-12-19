# Checking an exclusion

The [standalone Python program](verify38.py) is the primary check. Its coordinates are 19 integer vectors and their negatives, with both signs reversed together. `verify.py` checks this expansion against the ordered input before running the proof. Symmetry describes the input only. Centers are arbitrary real points and the number of disks is not prescribed.

## Why no cover is lost

Write `R` for the integer radius in the verifier's internal units. The point coordinates are exact integers in those units. The center coordinates need not be integers. The open test requires distance < R; the robust test allows each point to move by at most e and then requires distance ≤ R. Centers must always be separated by at least 2R.

1. **Assign points to disks.** Discard unused disks and assign each point to one disk covering it, breaking rim ties arbitrarily. A cover gives a partition into at most as many groups as points. In the robust test an assigned nominal point must be within R + e of its center by the triangle inequality. A nominal distance strictly below R − e forces assignment to that center: even after the move the point lies strictly inside, and every other center is more than R away. In the open case a distance strictly below R forces assignment and a distance ≥ R rules it out.
2. **Enclose all centers.** Every useful center is in the square of half-width `max(abs(coordinate)) + R + e`. Subdivide into closed tiles. On each axis the minimum distance from a coordinate x to [l,r] is `max(l-x,x-r,0)` and the maximum is `max(x-l,r-x)`. Sum their squares across the axes. If the upper bound forces assignment, mark the point mandatory. If the lower bound permits assignment, keep it optional unless already mandatory. Other points are impossible throughout the tile. Children inherit these bounds. For each terminal tile enumerate *every subset* of the optional points, add the mandatory ones and discard empty groups. Merge rectangles for the same group by taking their bounding box. This can add spurious possibilities, but cannot discard a real assignment. Tile resolution controls cost, not correctness.
3. **Enumerate partitions.** Take the lowest remaining label and try every group containing it and no previously used label. Such a group's own lowest label must be that label. Recur after removing the group. Any valid partition thus has a path unless a necessary condition fails for its already chosen groups.
4. **Contract boxes conservatively.** Reject a group if a point's minimum squared distance from its box is too large. For integer bounds the open rejection threshold is R²; inclusive rejection uses `(R+e)² + 1`. Adding one retains equality without assuming that center positions are integral. Given this threshold L and a minimum vertical gap dy, `isqrt(L-dy²-1)+1` rounds a permitted horizontal offset outward. Use the symmetric bound for y. For a pair of center boxes, sum the squares of the maximum axis gaps. Reject only if this sum is strictly below 4R². If the maximum vertical gap is h < 2R, horizontal separation must be at least `floor(sqrt(4R²-h²))`. If one ordering cannot attain even that lower bound, trim using the other ordering. Repeat in y. Older, wider bounds and stopping contraction early can only leave extra possibilities.
5. **Bisect surviving complete assignments.** Split a longest interval at an integer midpoint, keeping the common boundary in both children. Both must be excluded. A surviving box too small to split raises an error. A cover would survive down at least one path, so finishing the whole traversal without unresolved leaves contradicts its existence. A program failure or limit is inconclusive.

The initial 42-point run used R = 100 × 65536 and finer subdivision for tiles with more than two optional points. The runs for 39–41 used R = 10000 × 1024 and the run for 38 used R = 100000 × 1024. The shared kernel retains these settings to reproduce the reference counts. The generator checks for exact rescaling.

## Reproduction and evidence

From the repository root, using Python 3.9+:

```sh
python3 verify.py -n 38                    # both main modes and all 38 deletion covers
python3 verify.py --all --export dist/proofs  # check and retain one standalone file per set
python3 dist/proofs/verify41.py --robust   # widened variant only
python3 verify.py --all --native           # include C++ cross-checks
python3 -m unittest discover -s tests
```

Use a new output directory for each export. Only use the exported scripts after the command succeeds. The files run offline without this repository. Each runs the same Python proof kernel; they are not independent implementations. Verification never replaces the reference evidence.

`points.txt` starts with the point count, then integer coordinate pairs in units of 1/100000. In `witnesses.json`, `omissions[i]` gives up to four centers at the same scale that strictly cover exactly the points other than zero-based row i. Check the pairwise squared distances of centers against `4*unit²` and each point's minimum squared distance against `unit²`. Together with exclusion this proves inclusion-minimality: every proper subset omits at least one point. It does not prove minimum cardinality.

For 38, `motion.centers` uses denominator 6400000. Each nominal point lies within 1.00021 of a center, so it can move toward that center by at most 0.00021 to reach a closed disk. Combined with robust exclusion at 0.0002, this brackets the motion threshold. For 41, `rim` covers all points with exactly two on the rim. Neither example changes the open-disk result.

## Native cross-checks

Use Clang or GCC with C++17 and `__int128` (set `CXX` to the compiler executable). `arrangement.cpp` enumerates circle-arrangement candidates, and `tiles.cpp` uses binary subdivision and slab tests. For example:

```sh
c++ -O3 -std=c++17 verification/arrangement.cpp -o /tmp/disk-arrangement
c++ -O3 -std=c++17 verification/tiles.cpp -o /tmp/disk-tiles
/tmp/disk-arrangement --audit 8000000 < constructions/38/points.txt
/tmp/disk-tiles                         # shared-rim and equality self-test
/tmp/disk-tiles 8000000 100000 < constructions/38/points.txt     # open
/tmp/disk-tiles 8000000 100000 0 < constructions/38/points.txt   # rims
/tmp/disk-tiles 8000000 100000 20 < constructions/38/points.txt  # rims and motion
```

The first numeric argument is a search budget, not a proof criterion. Require JSON `status` equal to `excluded`, `stopped` false and `unresolved` zero. Checking only the process exit code is insufficient. The Python runner checks these fields and reports differences from the stored native traversal counts, which can vary with equal-key sort order. Native checks are corroborating computations, not part of the Python soundness argument.
