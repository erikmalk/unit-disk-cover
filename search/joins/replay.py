"""Fit checkpoint halves, join them and compare all 41 ordered coordinates."""

import argparse
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent
# Half size, steps, ridge, load. A half-turn shares 2*n - 42 paired guards.
FITS = {
    '41-B': (31, 52, .00015, .0005),
    '41-C': (40, 52, .0008, .0005),
    '41-D': (22, 34, .00036, .007),
}


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise RuntimeError(f'Expected one optimizer fragment: {old!r}')
    return text.replace(old, new)


def core(path):
    text, marker, _ = path.read_text().partition('int main()')
    if not marker:
        raise RuntimeError(f'Missing driver boundary in {path.name}')
    return text


def build(tmp, n):
    # Specialize the branch search in a temporary directory only. Keep its
    # collector, epigraph solve and mode management, but return the raw worst
    # clearance: the two schedules below use different target clamps.
    branches = SEARCH / 'branches'
    (tmp / 'collector.hpp').write_text(core(SEARCH / 'population.hpp'))
    src = core(branches / 'train.cpp')
    src = replace_once(src, '  bank.emplace(key, a);',
                       '  if (N == 22 || a.idx[0] != a.idx[1]) bank.emplace(key, a);')
    src = replace_once(src, '    project(g);', '    joinGradient(g);')
    src = replace_once(src, 'Row balance(', 'void joinGradient(Vec &);\nRow balance(')
    src = replace_once(src, 'target = clamp(worst, -.001, .045);', 'target = worst;')
    if n == 22:
        # Append the owner's x <= 0 penalty after the coverage and separation
        # terms, so the first N edges still give the point gradients.
        fit = (SEARCH / 'fit.hpp').read_text()
        fit = replace_once(fit, 'Edge e[M];', 'Edge e[M + 1];')
        fit = replace_once(fit, '    double sum = 0;', '''    int owner = 2 * id[0];
    e[m++] = {owner, -1, 1., 0., c[owner], 0.};
    mx = max(mx, c[owner]);
    double sum = 0;''')
        (tmp / 'seam.hpp').write_text(fit)
        src = replace_once(src, '#include "../fit.hpp"', '#include "seam.hpp"')
    (tmp / 'optimizer.hpp').write_text(src)
    exe = tmp / f'fit{n}'
    subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3', f'-DPOINT_COUNT={n}',
                    '-I', tmp, '-I', branches, HERE / 'join.cpp', '-o', exe], check=True)
    return exe


def assemble(half):
    if len(half) == 22:
        if half[0] != (0, 0) or any(x for x, y in half[:3]):
            raise ValueError('Expected three shared seam points')
        return half + [(-x, y) for x, y in half[3:]]
    end = 2 + 2 * (len(half) - 21)
    if half[:2] != [(0, 0), (100000, 0)] or any(
            half[i + 1] != (-half[i][0], -half[i][1]) for i in range(2, end, 2)):
        raise ValueError('Expected fixed terminals followed by half-turn pairs')
    return half + [(-x, -y) for x, y in half[1:2] + half[end:]]


def replay(tag, tmp):
    n, steps, ridge, load = FITS[tag]
    checkpoint = (HERE / f'{tag}.txt').read_text()
    header = f'{steps} {ridge} {load}\n'
    result = subprocess.check_output([build(tmp, n)], input=header + checkpoint, text=True)
    half = [tuple(map(int, line.split())) for line in result.splitlines()]
    if len(half) != n:
        raise RuntimeError(f'{tag}: wrong fitted half size')
    points = assemble(half)
    if len(set(points)) != 41:
        raise RuntimeError(f'{tag}: expected 41 distinct points')
    return '41\n' + ''.join(f'{x} {y}\n' for x, y in points)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('tag', nargs='?', choices=list(FITS), help='default: replay all three')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        for tag in [args.tag] if args.tag else FITS:
            print(f'Replaying {tag} ...', flush=True)
            result = replay(tag, Path(tmp))
            saved = HERE.parents[1] / 'constructions' / tag / 'points.txt'
            if result.split() != saved.read_text().split():
                raise SystemExit(f'{tag}: numerical result differs from construction:\n{result}')
            print(f'{tag}: all coordinate pairs match.', flush=True)


if __name__ == '__main__':
    main()
