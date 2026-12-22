"""Reconstruct selected alternate constructions from pre-fit checkpoints."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
# Steps (negative also requests a fixed-radius warmup), ridge, load.
FITS = {
    '39-B': [(44, .00008, load) for load in (.00015, .0005, .00009)],
    '39-C': [(32, .00072, .003)],
    '39-D': [(32, .00033420613440774023, .00029304087050635325)],
    '40-B': [(60, .0004, .003)],
    '40-C': [(24, .00072, .0016)],
    '40-D': [(-36, .00055, .001)],
    '41-E': [(60, .00013, .001)],
    '42-C': [(60, .00013, .009)],
}


def build(tmp, n):
    exe = tmp / f'fit{n}'
    if not exe.exists():
        # Share the existing population collector, not its 38-point driver.
        collector, marker, _ = (HERE.parent / 'population.hpp').read_text().partition('int main()')
        if not marker:
            raise RuntimeError('Missing collector/driver boundary in population.hpp')
        (tmp / 'collector.hpp').write_text(collector)
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', f'-DPOINT_COUNT={n}',
                        '-I', tmp, HERE / 'train.cpp', '-o', exe], check=True)
    return exe


def delete(text, index):
    n, *rows = text.splitlines()
    del rows[index]
    return str(int(n) - 1) + '\n' + '\n'.join(rows) + '\n'


def replay(tag, tmp, cache):
    if tag in cache:
        return cache[tag]
    n = int(tag[:2])
    if tag in ('40-D', '41-E'):
        parent = replay('42-C', tmp, cache)
        if tag == '41-E':
            points = delete(parent, 30)
        else:
            # A different 41-point sibling, not the published 41-E.
            points = delete(fit(tmp, delete(parent, 25), 60, .00013, .001), 29)
    else:
        points = (HERE / f'{tag}.txt').read_text()
    order = {'39-C': 2, '40-C': 3}.get(tag, 1)
    for args in FITS[tag]:
        points = fit(tmp, points, *args, order=order, diameter=tag == '40-B')
    if len(points.splitlines()) != n + 1:
        raise RuntimeError(f'{tag}: wrong number of points')
    cache[tag] = points
    return points


def fit(tmp, points, steps, ridge, load, order=1, diameter=False):
    exe = build(tmp, int(points.splitlines()[0]))
    header = f'{order} {int(diameter)} {steps} {ridge} {load}\n'
    return subprocess.check_output([exe], input=header + points, text=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tag', nargs='?', choices=list(FITS), help='default: replay all eight')
    args = parser.parse_args()
    cache = {}
    with tempfile.TemporaryDirectory() as tmp:
        for tag in [args.tag] if args.tag else FITS:
            print(f'Replaying {tag} ...', flush=True)
            result = replay(tag, Path(tmp), cache)
            saved = HERE.parents[1] / 'constructions' / tag / 'points.txt'
            if result.split() != saved.read_text().split():
                raise SystemExit(f'{tag}: numerical result differs from construction:\n{result}')
            print(f'{tag}: all coordinate pairs match.', flush=True)


if __name__ == '__main__':
    main()
