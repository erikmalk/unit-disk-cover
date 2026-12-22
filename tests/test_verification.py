import contextlib
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import unittest
from fractions import Fraction
from itertools import combinations
from unittest.mock import patch

from constructions import gallery
from verification import verify38
import verify


class Checks(unittest.TestCase):
    @unittest.skipUnless(sys.version_info >= (3, 11), 'reading archived reports needs tomllib')
    def test_published_verifier_reports(self):
        # Check the archived evidence, not a substitute for rerunning the verifier.
        import tomllib
        for name in (*verify.SIZES, *verify.ALTERNATES):
            with self.subTest(name=name), contextlib.redirect_stdout(io.StringIO()):
                points, _, _ = verify.load(name)
                path = verify.ROOT / 'constructions' / str(name) / 'bundo-nakai.report.toml'
                report = tomllib.loads(path.read_text(encoding='utf-8'))
                self.assertEqual(report['status'], 'non_coverable')
                self.assertIs(report['center_discharge'], True)
                self.assertGreater(report['partitions_evaluated'], 0)
                factor = 1000 if name == '39-E' else 1
                self.assertEqual(report['input'], {
                    'scale': verify.UNIT * factor,
                    'points': [dict(x=x*factor, y=y*factor) for x, y in points]})

    @unittest.skipUnless(shutil.which(os.environ.get('CXX', 'c++')), 'needs C++17')
    def test_conditional_modes_and_cutoff(self):
        with TemporaryDirectory() as tmp:
            verify.build_native(Path(tmp), arrangement=False)

            def run(raw, *args, budget='1000000'):
                command = [Path(tmp) / 'tiles', budget, '100000', *args]
                return json.loads(subprocess.check_output(command, input=raw))

            # Two sites one unit apart can have the same or different owners.
            pair = b'2\n0 0\n100000 0\n'
            for take in ('0', '2'):
                result = run(pair, '--owner', '2', take)
                self.assertEqual(result['status'], 'covered')
                u = result['unit']
                owners = [next(j for j, c in enumerate(result['centers'])
                               if verify.square((x, 0), c) < u*u) for x in (0, u)]
                self.assertEqual(owners[0] == owners[1], take == '2')
            self.assertEqual(run(b'1\n0 0\n', '--left')['status'], 'covered')
            self.assertEqual(run(b'1\n100000 0\n', '--left')['status'], 'excluded')
            cutoff = run(pair, budget='1')
            self.assertTrue(cutoff['stopped'])
            self.assertEqual(cutoff['status'], 'inconclusive')

    def test_gallery_and_inputs(self):
        labels = [name for _, _, row in gallery.ROWS for name, _ in row]
        for _, _, row in gallery.ROWS:
            counts = [int(label.split('-')[0]) for label, _ in row]
            self.assertEqual(counts, sorted(counts, reverse=True))
        self.assertCountEqual(labels, [f'{n}-A' for n in verify.SIZES] + list(verify.ALTERNATES))
        # Rigid motions, relabeling and uniform scaling preserve this ratio.
        seen = set()
        for label in labels:
            name = int(label[:2]) if label.endswith('-A') else label
            with contextlib.redirect_stdout(io.StringIO()):
                points, _, _ = verify.load(name)
            distances = [verify.square(p, q) for p, q in combinations(points, 2)]
            key = len(points), Fraction(min(distances), max(distances))
            self.assertNotIn(key, seen)
            seen.add(key)
        for file, render in [('gallery.svg', gallery.render), ('triangle.svg', gallery.detail)]:
            self.assertEqual((gallery.HERE / file).read_text(encoding='utf-8'), render())

    def test_witness_scale_and_open_rim(self):
        data = {'unit': 6400000, 'omissions': [[[0, 0]], [[12800000, 0]]]}
        points = [(200000, 0), (0, 0)]
        verify.check_witnesses(points, data, 6400000)
        with self.assertRaises(ValueError):
            verify.check_witnesses(points, data, 100000000)
        data['omissions'][0] = [[6400000, 0]]
        with self.assertRaises(ValueError):
            verify.check_witnesses(points, data, 6400000)

    def test_incomplete_native_run_rejected(self):
        for status, stopped, unresolved in [('inconclusive', False, 0), ('excluded', True, 0),
                                            ('excluded', False, 1), ('covered', False, 0)]:
            output = json.dumps(dict(status=status, stopped=stopped, unresolved=unresolved))
            with patch('subprocess.check_output', return_value=output), self.assertRaises(ValueError):
                verify.exclude([], b'', 'control')

    def test_tangency_allowed_overlap_rejected(self):
        self.assertEqual(verify.distances([(0, 0)], [(-5, 0), (5, 0)], 5), [25])
        with self.assertRaises(ValueError):
            verify.distances([(0, 0)], [(-4, 0), (5, 0)], 5)

    def test_corrupt_omission_rejected(self):
        folder = verify.ROOT / 'constructions/38'
        points = [tuple(map(int, row.split())) for row in (folder / 'points.txt').read_text().splitlines()[1:]]
        data = json.loads((folder / 'witnesses.json').read_text())
        data['omissions'][0] = data['omissions'][1]
        with self.assertRaisesRegex(ValueError, 'deletion witness 0'):
            verify.check_witnesses(points, data)

    def test_coverable_input_never_excluded(self):
        for motion in (None, 0, 1):
            output = io.StringIO()
            with contextlib.redirect_stdout(output), self.assertRaisesRegex(RuntimeError, 'Inconclusive'):
                verify38.verify([(0, 0)], 1024, motion)
            self.assertNotIn('EXCLUDED:', output.getvalue())

    def test_population_seed_has_a_cover(self):
        rows = (verify.ROOT / 'search/seed38.txt').read_text().splitlines()[1:]
        points = [tuple(64 * int(x) for x in row.split()) for row in rows]
        centers = [(-1157509, 939400), (6536115, -9290368), (11548542, 2487391)]
        self.assertEqual(len(points), 38)
        self.assertLess(max(verify.distances(points, centers, 6400000)), 6400000**2)


if __name__ == '__main__':
    unittest.main()
