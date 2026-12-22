"""Additional open-disk implications, never assumptions of the full checks."""
from itertools import combinations

UNIT = 100000


def squared(p, q):
    return (p[0] - q[0])**2 + (p[1] - q[1])**2


def check_mechanism(name, points, exclude):
    def require(condition):
        if not condition:
            raise ValueError(f'{name}: geometric condition failed')

    def restricted(labels, args, description):
        raw = f'{len(labels)}\n' + ''.join('%d %d\n' % points[i] for i in labels)
        exclude(args, raw.encode('ascii'), f'{name} {description}')

    def owner(pivot, omit, tips, take):
        # Put the pivot first; translate file labels to bits AFTER deletion.
        labels = [pivot] + [i for i in range(len(points)) if i not in (pivot, omit)]
        mask = sum(1 << labels.index(i) for i in tips)
        args = ['--owner', str(mask), str(mask if take else 0)]
        action = 'taking' if take else 'missing'
        restricted(labels, args, f'omit {omit}, owner of {pivot} {action} {tips}')

    if name in ('39-B', '39-D'):
        pivot, a, b, i, j = (19, 1, 37, 20, 18) if name == '39-B' else (0, 36, 32, 4, 9)
        require(squared(points[a], points[b]) > 4 * UNIT**2)
        owner(pivot, i, [a], False)
        owner(pivot, j, [b], False)

    if name == '39-E':
        require(max(squared(p, q) for p, q in combinations(points, 2)) == 39999510916 < 4 * UNIT**2)
        # Test the two negations on different deletions with the pair first.
        for omit, take in ((6, False), (38, True)):
            labels = [30, 32] + [i for i in range(39) if i not in (30, 32, omit)]
            restricted(labels, ['--owner', '2', '2' if take else '0'],
                       f'omit {omit}, 30 and 32 {"together" if take else "apart"}')

    if name == '40-E':
        require((0, 0) not in points and set(points) == {(-x, -y) for x, y in points})
    if name == '41-H':
        require((0, 0) in points and set(points) == {(-y, x) for x, y in points})

    if name == '40-B':
        require(max(squared(p, q) for p, q in combinations(points, 2)) == 39800500045 < 4 * UNIT**2)
        x, y, z = (points[i] for i in (30, 35, 37))
        a, b, c = squared(x, y), squared(y, z), squared(z, x)
        cross = (y[0]-x[0])*(z[1]-x[1]) - (y[1]-x[1])*(z[0]-x[0])
        # Acute, so the circumcircle is the smallest enclosing circle.
        require(2*max(a, b, c) < a+b+c and a*b*c > 4 * UNIT**2 * cross**2)
        for omit, tip in ((4, 30), (18, 35), (18, 37)):
            owner(0, omit, [tip], False)

    if name in ('39-C', '40-C'):
        require(points[0] == (0, 0))
        if name == '39-C':
            require(points[20:] == [(-x, -y) for x, y in points[1:20]])
            a, b, i, j, k = 19, 38, 1, 20, 16
        else:
            require(max(squared(p, q) for p, q in combinations(points, 2)) < 199000**2)
            a, b, i, j, k = 23, 36, 14, 27, 1
        owner(0, i, [a], True)
        owner(0, j, [b], True)
        owner(0, k, [a, b], False)

    if name in ('41-B', '41-C', '41-D'):
        size = {'41-B': 31, '41-C': 40, '41-D': 22}[name]
        half = points[:size]
        require(half[0] == (0, 0))
        other = {(-x, y if name == '41-D' else -y) for x, y in half}
        require(set(half) | other == set(points))
        if name == '41-D':
            restricted(range(size), ['--left'], 'half: pivot center x <= 0')
        else:
            require(half[1] == (UNIT, 0))
            restricted(range(size), ['--owner', '2', '0'], 'half: pivot missing tip 1')
