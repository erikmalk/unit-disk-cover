"""Reconstruct four frontier layouts from saved pre-fit checkpoints."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CASES = ("39-E", "40-E", "40-F", "41-H")


def replay(label, tmp):
    n = int(label[:2])
    exe = tmp / f"fit{n}"
    if not exe.exists():
        # Reuse the population collector, excluding its 38-point CLI.
        collector, marker, _ = (HERE.parent / "population.hpp").read_text().partition("int main()")
        if not marker:
            raise RuntimeError("Missing collector/driver boundary in population.hpp")
        (tmp / "collector.hpp").write_text(collector)
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", f"-DPOINT_COUNT={n}",
             "-I", tmp, HERE / "refine.cpp", "-o", exe], check=True
        )
    seed = (HERE / f"{label}.txt").read_text()
    result = subprocess.check_output([exe, label], input=seed, text=True)
    target = ROOT / "constructions" / label / "points.txt"
    if result.split() != target.read_text().split():
        raise SystemExit(f"{label}: numerical result differs from the construction:\n{result}")
    print(f"Reproduced {target.relative_to(ROOT)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label", nargs="?", choices=CASES, help="default: all four")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for label in [args.label] if args.label else CASES:
            replay(label, Path(tmp))
    print("Verify exclusion separately.")


if __name__ == "__main__":
    main()
