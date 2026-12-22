"""Reconstruct the three ring layouts from pre-refinement checkpoints."""

import argparse
import os
from pathlib import Path
import platform
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
CASES = ("41-F", "41-G", "42-B")


def replay(label, tmp):
    n = int(label[:2])
    exe = tmp / f"refine{n}"
    if not exe.exists():
        # Enable local FMA instructions on x86, as on the original ARM build.
        flags = ["-march=native"] if platform.machine().lower() in ("x86_64", "amd64") else []
        subprocess.run(
            [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", *flags,
             f"-DPOINT_COUNT={n}", HERE / "refine.cpp", "-o", exe], check=True
        )
    data = (HERE / f"{label}.txt").read_text()
    result = subprocess.check_output([exe, label], input=data, text=True)
    target = ROOT / "constructions" / label / "points.txt"
    if result != target.read_text():
        raise SystemExit(f"{label}: numerical result differs from the construction:\n{result}")
    print(f"Reproduced {target.relative_to(ROOT)}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("label", nargs="?", choices=CASES, help="default: all three")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for label in [args.label] if args.label else CASES:
            replay(label, Path(tmp))
    print("Verify exclusion separately.")


if __name__ == "__main__":
    main()
