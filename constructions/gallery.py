"""Render the gallery at 86 SVG units per radius and the separate triangle detail."""
from cmath import phase, rect
from html import escape
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCALE = 86
NAMES = {'41-H': 'Twist', '40-E': 'Hollow', '40-F': 'Spur', '39-E': 'Short'}
ROWS = [
    ('Row-based formations', '#203f5c', [
        ('42-A', 'Staggered rows'), ('41-A', 'Seven-point middle row'),
        ('40-A', 'Two mirror axes'), ('39-A', 'One mirror axis'), ('38-A', 'Half-turn')]),
    ('Circular formations', '#00766e', [
        ('42-B', 'Distorted rings'), ('41-F', 'Four-point core'), ('41-G', 'Three-point core'),
        ('40-C', 'Central hub'), ('39-C', 'Half-turn')]),
    ('From round to elongated', '#265e95', [
        ('41-H', 'Quarter-turn symmetry'), ('40-E', 'No center point'),
        ('40-F', 'Offset tips'), ('39-E', 'Diameter below 2')]),
    ('Forced links and the deletion ladder', '#63489a', [
        ('42-C', '8 long pairs'), ('41-E', '4 long pairs'), ('40-D', '4 long pairs'),
        ('39-B', '3 long pairs')]),
    ('Forced assignments and joined constructions', '#a7441a', [
        ('41-B', '21 shared points'), ('41-C', '39 shared points'), ('41-D', 'Directional clasp'),
        ('40-B', 'Forced triangle'), ('39-D', 'Forced distant pair')]),
]


def read(label):
    folder = label.split('-')[0] if label.endswith('-A') else label
    count, *lines = (HERE / folder / 'points.txt').read_text().splitlines()
    points = [complex(*map(int, line.split())) / 100000 for line in lines]
    if len(points) != int(count):
        raise ValueError(label)
    return points


def render():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1320" height="1664" viewBox="0 0 1320 1664" role="img" aria-labelledby="title desc">',
           '<title id="title">23 point sets that cannot be covered by disjoint open unit disks</title>',
           '<desc id="desc">All 23 sets, with 38 to 42 points each, share one scale. The third row is ordered by the ratio of the principal standard deviations. The unit circle is a scale reference only.</desc>',
           '<rect width="100%" height="100%" fill="#fcfbf7"/>',
           '<g font-family="system-ui, sans-serif" fill="#203f5c">']

    def text(x, y, s, size, color, weight=450, anchor='start'):
        out.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" font-weight="{weight}" text-anchor="{anchor}">{escape(s)}</text>')

    def rule(y):
        out.append(f'<path d="M38 {y}H1282" stroke="#c9d1ce" stroke-width="1.3"/>')

    text(38, 48, '23 point sets that disjoint open unit disks cannot cover', 33, '#193850', 700)
    text(38, 83, 'All layouts share one scale. Each row runs from the most points on the left to the fewest on the right.', 20, '#486174')
    grey = '#506777'
    aspects = []
    for row, (title, color, items) in enumerate(ROWS):
        top = 110 + 300*row
        rule(top)
        text(38, top+35, title, 25, color, 700)
        if row == 2:
            text(1282, top+34, 'Aspect ratio = larger ÷ smaller principal standard deviation', 17, grey, 450, 'end')
        if row == 3:
            text(1282, top+34, 'A long pair is at least 2 units apart and cannot share an open unit disk.', 17, grey, 450, 'end')
        for col, (label, caption) in enumerate(items):
            x = 180+320*col if row == 2 else 156+252*col
            points = read(label)
            if row == 3:
                ticks = [(round(p.real*100000), round(p.imag*100000)) for p in points]
                count = sum((a-u)**2 + (b-v)**2 >= 200000**2 for (a,b),(u,v) in combinations(ticks, 2))
                if caption != f'{count} long pairs':
                    raise ValueError(label)
            center = sum(points) / len(points)
            moment = sum((p-center)**2 for p in points)
            # A quarter-turn symmetric set has no distinguished principal axis.
            axis = rect(SCALE, -phase(moment)/2) if abs(moment) > 1e-10 else SCALE
            out.append(f'<g transform="translate({x} {top+143})" fill="{color}">')
            for point in points:
                z = (point-center)*axis
                # Complex summation can change the sign of a rounded zero.
                cx, cy = (round(v, 3) or 0 for v in (z.real, -z.imag))
                out.append(f'<circle cx="{cx:.3f}" cy="{cy:.3f}" r="4.1"/>')
            out.append('</g>')
            heading = f'{label} · {NAMES[label]}' if label in NAMES else label
            text(x, top+254, heading, 20, color, 700, 'middle')
            text(x, top+280, caption, 18, grey, 450, 'middle')
            if row == 2:
                total = sum(abs(p-center)**2 for p in points)
                aspect = ((total+abs(moment))/(total-abs(moment)))**.5
                aspects.append(aspect)
                text(x+102, top+74, f'{aspect:.3f}', 17, color, 600, 'middle')
        if row == 3:
            out.append(f'<g transform="translate(1164 {top+143})" stroke="#617988" fill="none" stroke-width="1.6"><circle r="{SCALE}"/><path d="M0 0H{SCALE}"/><circle r="2.6" fill="#617988"/></g>')
            text(1207, top+134, '1', 18, grey, 550, 'middle')
            text(1164, top+254, 'Unit circle', 20, grey, 650, 'middle')
            text(1164, top+280, 'Scale reference', 18, grey, 450, 'middle')
    if aspects != sorted(aspects):
        raise ValueError('Aspect ratios out of order')
    rule(1610)
    text(38, 1644, 'A point must lie strictly inside a disk. Disk centers must be at least 2 units apart; tangency is allowed.', 18, grey)
    return '\n'.join(out + ['</g></svg>', ''])


def detail():
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="1100" height="410" viewBox="0 0 1100 410">',
           '<title>Sites forced into the disk covering point 0</title>',
           '<desc>40-B forces an acute triangle into one disk. In 39-D a pair already exceeds the diameter.</desc>',
           '<rect width="1100" height="410" fill="#fcfbf7"/>',
           '<g font-family="system-ui,sans-serif" fill="#203f5c" text-anchor="middle">',
           '<path d="M550 24V386" stroke="#c9d1ce"/>']
    for x, label, tips, caption in [(275, '40-B', [30, 35, 37], 'Circumradius ≈ 1.00109'),
                                    (825, '39-D', [36, 32], 'Endpoint distance ≈ 2.00480')]:
        p = [206*z.conjugate() for z in read(label)]
        out.append(f'<g transform="translate({x} 202)"><text y="-155" font-size="26" font-weight="600">{label}</text>')
        coords = ' '.join(f'{p[i].real:.3f},{p[i].imag:.3f}' for i in tips)
        out.append(f'<polygon points="{coords}" fill="#f7d9c3" stroke="#ab471a" stroke-width="2"/>')
        for i, z in enumerate(p):
            color = '#00766e' if not i else '#a7441a' if i in tips else '#8898a4'
            r = 8 if not i or i in tips else 5
            out.append(f'<circle cx="{z.real:.3f}" cy="{z.imag:.3f}" r="{r}" fill="{color}"/>')
            if i in tips or not i:
                dx = (23 if z.real > 0 else -23) if i else 0
                dy = 6 if i else 27
                out.append(f'<text x="{z.real+dx:.3f}" y="{z.imag+dy:.3f}" font-size="18" font-weight="700" fill="{color}">{i}</text>')
        out.append(f'<text y="178" font-size="21">{caption}</text></g>')
    return '\n'.join(out + ['</g></svg>', ''])


if __name__ == '__main__':
    (HERE / 'gallery.svg').write_text(render(), encoding='utf-8')
    (HERE / 'triangle.svg').write_text(detail(), encoding='utf-8')
