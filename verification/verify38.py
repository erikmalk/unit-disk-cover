"""Standalone 38-point exclusion. Python 3.9+, no files or packages needed.

Centers range over continuous closed boxes, not a grid.
Default: open unit disks. --robust: allow rim coverage and independent motion
of each point by up to 1/5000. Center separation is always at least two.
"""
from math import isqrt
import sys

# Add the negative of each entire vector. No separate axis reflections.
SEEDS = [(-86036,38520), (-61247,56543), (-27568,47419), (-223,51048),
         (28463,47968), (57245,53059), (86227,51979),
         (-99673,22715), (-60516,29456), (-41552,20359), (-19876,19134),
         (-2602,18357), (14947,17157), (32911,15806), (52696,25230),
         (80033,28365), (100277,16634), (-86399,2542), (-61857,406)]
R = 100000 * 1024


def points():
    step = R // 100000
    result = {(s*x*step, s*y*step) for x,y in SEEDS for s in (-1,1)}
    if len(result) != 38:
        raise ValueError('Expected 38 distinct dots')
    return sorted(result, key=lambda p: (p[0]**2 + p[1]**2, p))


def verify(dots, R, motion=None, fine_tiles=False):
    # None means strict coverage. An integer motion bound includes rims.
    robust = motion is not None
    error = motion if robust else 0
    SEP2 = 4 * R * R
    mandatory2 = (R - error)**2
    # Squared distances between integer endpoints are integers. Adding 1
    # keeps equality at R+error possible in the boundary-inclusive test.
    limit = (R + error)**2 + int(robust)
    envelopes = {}
    tiles = branches = partitions = nodes = 0

    def tile(l, r, b, t, must, possible):
        nonlocal tiles
        tiles += 1
        maybe = []
        for i in possible:
            x, y = dots[i]
            if max(x-l, r-x)**2 + max(y-b, t-y)**2 < mandatory2:
                must |= 1 << i
            elif max(l-x, x-r, 0)**2 + max(b-y, y-t, 0)**2 < limit:
                maybe.append(i)
        # Ambiguity may persist even at high resolution. Keep every subset.
        width = max(r-l, t-b)
        cutoff = 1 if fine_tiles else R//1024
        if maybe and (width > R//64 or (len(maybe) > 2 and width > cutoff)):
            m, n = (l+r)//2, (b+t)//2
            for left, right in ((l,m), (m,r)):
                for base, top in ((b,n), (n,t)):
                    tile(left, right, base, top, must, maybe)
            return
        masks = [must]
        for i in maybe:
            masks += [mask | (1 << i) for mask in masks]
        for mask in masks:
            if not mask:
                continue
            a, c, d, e = envelopes.get(mask, (l,r,b,t))
            envelopes[mask] = min(a,l), max(c,r), min(d,b), max(e,t)

    def contract(groups, boxes):
        # Outward bounds only. Stopping before convergence is safe.
        for _ in range(5):
            old = boxes.copy()
            for i, group in enumerate(groups):
                l, r, b, t = boxes[i]
                for x, y in group:
                    dx, dy = max(l-x, x-r, 0), max(b-y, y-t, 0)
                    if dx*dx + dy*dy >= limit:
                        return False
                    w = isqrt(limit - dy*dy - 1) + 1
                    h = isqrt(limit - dx*dx - 1) + 1
                    l, r = max(l,x-w), min(r,x+w)
                    b, t = max(b,y-h), min(t,y+h)
                for j, (L,H,B,T) in enumerate(boxes):
                    if i == j:
                        continue
                    xx, yy = max(r-L,H-l)**2, max(t-B,T-b)**2
                    if xx + yy < SEP2:
                        return False
                    if yy < SEP2:
                        gap = isqrt(SEP2 - yy)
                        if r-L < gap: r = min(r,H-gap)
                        if H-l < gap: l = max(l,L+gap)
                    if xx < SEP2:
                        gap = isqrt(SEP2 - xx)
                        if t-B < gap: t = min(t,T-gap)
                        if T-b < gap: b = max(b,B+gap)
                if l > r or b > t:
                    return False
                boxes[i] = l, r, b, t
            if old == boxes:
                break
        return True

    def exclude(groups, boxes):
        nonlocal nodes
        nodes += 1
        if not contract(groups, boxes):
            return
        size, i, k = max((a[j+1]-a[j], i, j)
                         for i, a in enumerate(boxes) for j in (0,2))
        if size <= 1:
            raise RuntimeError('Inconclusive: surviving boxes', boxes)
        mid = boxes[i][k] + size//2
        for end in (k, k+1):
            child = boxes.copy()
            rect = list(child[i])
            rect[end] = mid
            child[i] = tuple(rect)
            exclude(groups, child)

    def visit(left, groups, boxes):
        nonlocal branches, partitions
        branches += 1
        if not left:
            partitions += 1
            exclude(groups, boxes)
            return
        for mask, group, rect in options[left & -left]:
            if mask & left != mask:
                continue
            l, r, b, t = rect
            if any(max(r-L,H-l)**2 + max(t-B,T-b)**2 < SEP2 for L,H,B,T in boxes):
                continue
            more, child = groups + [group], boxes + [rect]
            if contract(more, child):
                visit(left ^ mask, more, child)

    bound = max(abs(v) for p in dots for v in p) + R + error
    tile(-bound, bound, -bound, bound, 0, range(len(dots)))
    options = {1 << i: [] for i in range(len(dots))}
    for mask, rect in envelopes.items():
        group = [p for i,p in enumerate(dots) if mask & (1 << i)]
        options[mask & -mask].append((mask, group, rect))
    print(f'{len(dots)} points; {tiles} tile nodes; {len(envelopes)} possible groups', flush=True)
    visit((1 << len(dots))-1, [], [])
    label = 'partial/full partition' if fine_tiles else 'partition'
    print(f'EXCLUDED: {branches} {label} nodes; {partitions} full partitions reached; '
          f'{nodes} box nodes; 0 unresolved')


if __name__ == '__main__':
    if sys.argv[1:] not in ([], ['--robust']):
        raise SystemExit('Usage: python3 verify38.py [--robust]')
    verify(points(), R, R // 5000 if '--robust' in sys.argv else None)
