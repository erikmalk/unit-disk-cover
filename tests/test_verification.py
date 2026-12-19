import contextlib
import io
import json
import unittest

from verification import verify38
import verify


class Checks(unittest.TestCase):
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
