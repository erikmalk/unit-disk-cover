"""Replay a numerical discovery and compare its output with the saved construction."""

import argparse
import json
import os
from pathlib import Path
import platform
import random
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
UNIT = 100000


def decode(text):
    count, *rows = text.splitlines()
    points = [tuple(map(int, row.split())) for row in rows]
    if len(points) != int(count) or any(len(p) != 2 for p in points):
        raise ValueError("Invalid point list")
    return points


def encode(points):
    return f"{len(points)}\n" + "".join(f"{x} {y}\n" for x, y in points)


def saved(n):
    return (ROOT / "constructions" / str(n) / "points.txt").read_text()


def build(dest, source, *flags):
    exe = dest / ("population" if "-DPOPULATION" in flags else source.stem)
    subprocess.run(
        [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", *flags, source, "-o", exe], check=True
    )
    return exe


def train(exe, points, output, iterations, refresh, mirrors, anchors, margin, ridge, slack):
    print(f"{len(points)} points: {output}, margin {margin}", flush=True)
    args = [output, iterations, refresh, mirrors, anchors, margin, ridge, slack]
    result = subprocess.check_output([exe, *map(str, args)], input=encode(points), text=True)
    return decode(result)


def hundredths(points):
    return [(1000 * round(x / 1000), 1000 * round(y / 1000)) for x, y in points]


def lattice(dest):
    exe = build(dest, HERE / "lattice.cpp")
    rows = subprocess.check_output([exe], text=True).splitlines()
    # The lattice score is a heuristic, not a test against arbitrary centers.
    best = max(rows, key=lambda row: float(row.split()[4])).split()
    print("Best lattice gap", best[4], "at iteration", best[0])
    ticks = [round(float(x) * UNIT) for x in best[6:]]
    return hundredths(zip(ticks[::2], ticks[1::2]))


def rows(exe):
    base = decode((HERE / "seed41.txt").read_text())
    candidate = train(exe, base, "candidate", 80, 12, 3, 3, 0.00015, 0.0005, 350)
    best = train(exe, candidate, "best", 70, 9, 3, 1, 0.0015, 0.0004, 450)
    return hundredths(best)


def radial(p):
    return p[0] ** 2 + p[1] ** 2, p


def expand(seeds):
    return [
        (s * x, t * y)
        for x, y in seeds
        for s in ((-1, 1) if x else (1,))
        for t in ((-1, 1) if y else (1,))
    ]


def screen(command, points):
    return json.loads(subprocess.check_output(command, input=encode(points), text=True))


def excluded(result):
    return result["status"] == "excluded" and not result["stopped"] and not result["unresolved"]


def center_deletion(exe, dest):
    base = decode(saved(41))
    base.remove((0, 0))
    candidate = train(exe, base, "candidate", 85, 8, 3, 1, 0.0005, 0.0004, 400)
    layouts = [
        train(exe, candidate, "last", 120, 8, 3, 1, m, 0.0004, 650) for m in (0.001, 0.002, 0.003)
    ]
    layouts.append(candidate)
    seeds = [[p for p in layout if min(p) >= 0] for layout in layouts]
    solver = build(dest, ROOT / "verification/arrangement.cpp")
    rng = random.Random(40)
    grid, width = 500, 100500

    def rnd(x):
        return int(x / grid + rng.random()) * grid

    # Precompute all possible first-quadrant representatives. Once a cover
    # is found, cache which full orbits it covers for later rounding trials.
    choices = {
        (x, y)
        for layout in seeds
        for a, b in layout
        for x in ([width] if a == UNIT else [a // grid * grid, (a // grid + 1) * grid])
        for y in [b // grid * grid, (b // grid + 1) * grid]
    }
    bank = []
    seen = set()
    for i in range(181):
        q = tuple((width if x == UNIT else rnd(x), rnd(y)) for x, y in rng.choice(seeds))
        if q in seen or any(covered.issuperset(q) for covered in bank):
            continue
        seen.add(q)
        points = sorted(expand(q), key=radial)
        result = screen([solver, "fast", "2000000"], points)
        if result["status"] == "covered":
            centers = result["centers"]
            bank.append(
                {
                    p
                    for p in choices
                    if all(
                        any((x - u) ** 2 + (y - v) ** 2 < UNIT**2 for u, v in centers)
                        for x, y in expand([p])
                    )
                }
            )
        elif excluded(result):
            print("Open-disk candidate at rounding trial", i, flush=True)
            if i == 180:
                return points
    raise RuntimeError("Selected rounding did not pass the open-disk screen")


def bands(points):
    groups = [sorted((x, y) for x, y in points if round(y / 23500) == j) for j in range(2, -3, -1)]
    if list(map(len, groups)) != [7, 9, 6, 9, 8]:
        raise ValueError("Unexpected band sizes")
    return sum(groups, [])


def top_deletion(exe, dest):
    base = decode(saved(40))
    base.remove((11000, 45000))
    candidate = train(exe, bands(base), "candidate", 125, 8, 0, 0, 0.0002, 0.0004, 400)
    layout = train(exe, bands(candidate), "last", 95, 8, 1, 0, 0.0004, 0.0004, 550)
    seeds = [(x, y) for x, y in layout if x >= 0]
    solver = build(dest, ROOT / "verification/tiles.cpp")
    rng = random.Random(39)

    def rnd(x):
        return (x + rng.randrange(100)) // 100 * 100

    for i in range(15):
        q = [(100100 if x > 99000 else rnd(x), rnd(y)) for x, y in seeds]
        points = sorted({(s * x, y) for x, y in q for s in (-1, 1)}, key=radial)
        if len(points) != 39:
            raise ValueError("Unexpected orbit sizes")
        if excluded(screen([solver, "2000000", str(UNIT), "10"], points)):
            print("Motion screen passed at rounding trial", i, flush=True)
            if i == 14:
                return points
    raise RuntimeError("Selected rounding did not pass the motion screen")


def paired(exe, dest, regenerate):
    checkpoint = decode((HERE / "checkpoint38.txt").read_text())
    if regenerate:
        from population import population

        native = "-mcpu=native" if platform.machine() in ("arm64", "aarch64") else "-march=native"
        worker = build(dest, HERE / "train.cpp", "-DPOINT_COUNT=38", "-DPOPULATION", native)
        seed = decode((HERE / "seed38.txt").read_text())
        points = population(worker, seed[:19], encode)
        if points != checkpoint:
            raise RuntimeError("Trial 1020 differs; omit --population for the saved checkpoint")
        print("Reproduced trial 1020", flush=True)
        checkpoint = points
    return sorted(train(exe, checkpoint, "last", 48, 10, 0, 0, 0.00021, 0.00002, 230), key=radial)


def replay(n, dest, regenerate):
    if n == 42:
        return lattice(dest)
    exe = build(dest, HERE / "train.cpp", f"-DPOINT_COUNT={n}")
    if n == 41:
        return rows(exe)
    if n == 40:
        return center_deletion(exe, dest)
    if n == 39:
        return top_deletion(exe, dest)
    return paired(exe, dest, regenerate)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "n", metavar="N", type=int, choices=range(38, 43), help="point count (38–42)"
    )
    parser.add_argument(
        "--population", action="store_true", help="regenerate the 38-point checkpoint"
    )
    args = parser.parse_args()
    if args.population and args.n != 38:
        parser.error("--population applies only to 38")
    with tempfile.TemporaryDirectory() as tmp:
        points = replay(args.n, Path(tmp), args.population)
    if encode(points) != saved(args.n):
        raise SystemExit("Numerical result differs from the construction:\n" + encode(points))
    print(f"Reproduced constructions/{args.n}/points.txt. Verify exclusion separately.")


if __name__ == "__main__":
    main()
