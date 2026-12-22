"""Check the published inputs and evidence without modifying the reference files."""

import argparse
from hashlib import sha256
from inspect import getsource
from itertools import combinations
import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from verification import verify38
from verification.mechanisms import check_mechanism

ROOT = Path(__file__).resolve().parent
UNIT = 100000
SIZES = range(38, 43)
ALTERNATES = ('39-B', '39-C', '39-D', '39-E', '40-B', '40-C', '40-D', '40-E', '40-F',
              '41-B', '41-C', '41-D', '41-E', '41-F', '41-G', '41-H', '42-B', '42-C')
MOTION = {'39-C': 5, '39-D': 10, '40-B': 7, '40-C': 68}  # 1/100000 units


def require(ok, message):
    if not ok:
        raise ValueError(message)


def square(p, q):
    return (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2


def distances(points, centers, unit=UNIT):
    require(centers and all(len(c) == 2 and all(type(x) is int for x in c) for c in centers),
            'Expected nonempty integer center list')
    require(all(square(a, b) >= 4 * unit**2 for a, b in combinations(centers, 2)),
            'Overlapping witness disks')
    return [min(square(p, c) for c in centers) for p in points]


def check_witnesses(points, data, center_unit=UNIT):
    n = len(points)
    require(data['unit'] == center_unit and len(data['omissions']) == n, 'Wrong witness scale or count')
    factor = center_unit // UNIT
    scaled = [(factor*x, factor*y) for x, y in points]
    for i, centers in enumerate(data['omissions']):
        missed = [j for j, d in enumerate(distances(scaled, centers, center_unit)) if d >= center_unit**2]
        require(missed == [i], f'Invalid deletion witness {i}')
    if center_unit != UNIT:
        return
    if n == 41:
        d = distances(points, data['rim'])
        require(max(d) == UNIT**2 and d.count(UNIT**2) == 2, 'Invalid 41-point rim example')
    if n == 38:
        w = data['motion']
        require(w['center_unit'] == 64 * UNIT and w['motion_ticks'] == 21, 'Wrong motion bound')
        d = distances([(64*x, 64*y) for x, y in points], w['centers'], 64 * UNIT)
        require(max(d) <= (64 * (UNIT + 21))**2, 'Invalid motion witness')


def load(name):
    folder = ROOT / 'constructions' / str(name)
    n = int(str(name).split('-')[0])
    expected = json.loads((folder / 'expected.json').read_text())
    raw = (folder / 'points.txt').read_bytes()
    require(sha256(raw).hexdigest() == expected['sha256'], f'Changed input {name}')
    count, *rows = raw.splitlines()
    points = [tuple(map(int, row.split())) for row in rows]
    require(int(count) == len(points) == len(set(points)) == n and all(len(p) == 2 for p in points),
            f'Invalid {n}-point input')
    unit = (100000000 if name in ('39-D', '39-E', '40-F') else 6400000) if name in ALTERNATES else UNIT
    check_witnesses(points, json.loads((folder / 'witnesses.json').read_text()), unit)
    if n == 38:
        require([(1024*x, 1024*y) for x, y in points] == verify38.points(),
                'Standalone proof checks a different construction')
    print(f'{name}: input and {n} deletion covers checked', flush=True)
    return points, raw, expected


def standalone(n, points):
    """Package the same proof kernel with the input and arithmetic scale of each run."""
    if n == 38:
        return Path(verify38.__file__).read_text()
    radius = 100 * 65536 if n == 42 else 10000 * 1024
    require(all(x * radius % UNIT == 0 for p in points for x in p), 'Inexact rescaling')
    flags = '[[]]' if n == 42 else "[[], ['--robust']]"
    lines = [f'    ({x}, {y}),' for x, y in points]
    body = '\n'.join(lines)
    return f'''"""Standalone {n}-point check. Coordinates below are in units of 1/100000.

Default: open disks. For 39 and 40, --robust includes rims and motion
of 1/10000. For 41, --robust applies only to the widened variant.
"""
from math import isqrt
import sys

POINTS = [
{body}
]
R = {radius}


{getsource(verify38.verify)}

if __name__ == '__main__':
    if sys.argv[1:] not in {flags}:
        raise SystemExit('Invalid options for verify{n}.py')
    robust = '--robust' in sys.argv
    if robust and len(POINTS) == 41:
        POINTS = [(x + x//500 if abs(x) == 100000 else x, y) for x, y in POINTS]
        print('Widened variant: four side points at x = +/-1.002')
    dots = [(x*R//100000, y*R//100000) for x, y in POINTS]
    dots.sort(key=lambda p: (p[0]**2 + p[1]**2, p))
    verify(dots, R, R//10000 if robust else None, fine_tiles={n == 42})
'''


def check_python(n, path, expected):
    modes = ['open']
    if n < 42:
        modes.append('widened' if n == 41 else 'robust')
    for mode in modes:
        args = [] if mode == 'open' else ['--robust']
        out = subprocess.check_output([sys.executable, '-IB', path, *args], text=True, timeout=300)
        print(mode, out, end='', flush=True)
        if mode == 'widened':
            out = out.split('\n', 1)[1]
        require(out == expected['python_' + mode] and '\nEXCLUDED:' in out and
                out.endswith('; 0 unresolved\n'), f'Unexpected {n}-point {mode} result')


def build_native(dest, arrangement=True):
    for name in (('arrangement', 'tiles') if arrangement else ('tiles',)):
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                        ROOT / 'verification' / (name + '.cpp'), '-o', dest / name], check=True)
    subprocess.run([dest / 'tiles'], check=True)  # shared-rim and equality controls


def exclude(command, raw, label):
    result = json.loads(subprocess.check_output(command, input=raw, timeout=600))
    require(result['status'] == 'excluded' and result['stopped'] is False and
            result['unresolved'] == 0, f'{label}: {result}')
    print(f'{label}: excluded, {result["nodes"]} nodes, 0 unresolved, no stop', flush=True)
    return result


def check_native(n, dest, raw, expected):
    tiles = [dest / 'tiles', '8000000', str(UNIT)]
    commands = {'arrangement': [dest / 'arrangement', '--audit', '8000000'], 'tile': tiles}
    if n <= 40:
        commands['closed'] = tiles + ['0']
        commands['robust'] = tiles + ['20' if n == 38 else '10']
    for name, command in commands.items():
        result = exclude(command, raw, f'{n} {name}')
        if result != expected[name]:
            # Equal-key ordering in std::sort can change the search tree.
            print('  Native traversal differs from reference:', result, flush=True)


def check_alternate(name, dest, points, raw, expected):
    tiles = [dest / 'tiles', '100000000', str(UNIT)]
    # Always run the unrestricted open test on the original bytes first.
    modes = {'tile': []}
    if name in MOTION:
        modes['robust'] = [str(MOTION[name])]
    for mode, args in modes.items():
        result = exclude(tiles + args, raw, f'{name} {mode}')
        if result != expected[mode]:
            print('  Native traversal differs from reference:', result, flush=True)
    check_mechanism(name, points, lambda args, data, label: exclude(tiles + args, data, label))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument('--all', action='store_true', help='check all constructions (default; needs C++17)')
    group.add_argument('--originals', action='store_true', help='only the five v1.0.0 constructions')
    group.add_argument('-n', choices=[str(n) for n in SIZES] + list(ALTERNATES), help='select one input')
    parser.add_argument('--native', action='store_true', help='also run C++ audits for the originals')
    parser.add_argument('--export', type=Path, help='save standalone scripts for original inputs only')
    parser.add_argument('--witnesses-only', action='store_true', help='skip exclusion, check inputs and covers')
    args = parser.parse_args()
    if args.witnesses_only and (args.native or args.export):
        parser.error('--witnesses-only cannot be combined with --native or --export')
    if args.export and args.n in ALTERNATES:
        parser.error('standalone Python export is available only for original inputs')
    names = list(SIZES) if args.originals else [*SIZES, *ALTERNATES]
    if args.n:
        names = [args.n if args.n in ALTERNATES else int(args.n)]
    if args.export:
        args.export.mkdir(parents=True, exist_ok=False)
    with TemporaryDirectory() as tmp:
        dest = Path(tmp)
        if args.native or (not args.witnesses_only and any(n in ALTERNATES for n in names)):
            build_native(dest, arrangement=args.native)
        for n in names:
            points, raw, expected = load(n)
            if args.witnesses_only:
                continue
            if n in ALTERNATES:
                check_alternate(n, dest, points, raw, expected)
                continue
            path = (args.export or dest) / f'verify{n}.py'
            path.write_text(standalone(n, points))
            check_python(n, path, expected)
            if args.native:
                check_native(n, dest, raw, expected)


if __name__ == '__main__':
    main()
