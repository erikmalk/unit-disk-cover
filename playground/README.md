# Unit disk playground

From the repository root, run `python3 -m http.server 8000 --bind 127.0.0.1`
and open [the playground](http://127.0.0.1:8000/playground/). Serve the root,
not just this directory: the page reads `points.txt` and `witnesses.json`
from the selected construction. No build or packages are needed.

- Choose a construction and an omitted point. The disks show its saved cover.
  **Put point back** restores that point without moving the disks.
- Drag a point or the shaded part of a disk. For fine adjustments, select
  an object and edit its coordinates. **Reset arrangement** undoes edits,
  keeping the current omission and coverage rule. Choosing another omission
  loads a fresh arrangement.
- Try **41-point rim example**, then switch from closed to open. The points
  at `(±1, 0.23)` lie exactly on the rim, so the count drops from 41 to 39.

Open and closed refer to point coverage only. In both modes centers must
be at least two units apart. The display checks squared distances on the
construction's integer scale (100,000 ticks per unit). This checks one
arrangement at a time; it does not search for or exclude other covers.