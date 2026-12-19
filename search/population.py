"""Replay the antipodal population through trial 1020."""

from math import atan2, copysign, cos, hypot, pi, sin
import random
import subprocess


def aligned(a):
    # Align principal axes. Pick one representative per antipodal pair.
    t = atan2(sum(2 * x * y for x, y in a), sum(x * x - y * y for x, y in a)) / 2
    z = [(x * cos(t) + y * sin(t), -x * sin(t) + y * cos(t)) for x, y in a]
    return [(x, y) if y > 0 else (-x, -y) for x, y in z]


def population(executable, base, encode):
    seed = 82926
    rng = random.Random(seed)
    choose, uniform, gauss = rng.choice, rng.uniform, rng.gauss

    def jitter(half, sigma):
        return [(round(x + gauss(0, sigma)), round(y + gauss(0, sigma))) for x, y in half]

    def fresh():
        # Keep five opposite pairs as a starting frame. Sample two sheared
        # superellipses, then allow the whole configuration to move.
        half = [base[i] for i in (0, 3, 4, 7, 8)]
        k = choose([7, 8, 9, 10])
        shear = uniform(-0.4, 0.4)
        for j, n in enumerate((k, 14 - k)):
            phase = uniform(0, 1)
            # Draw both alternatives to preserve the original random stream.
            w = [uniform(0.64, 0.8), uniform(0.28, 0.53)][j]
            h = [uniform(0.46, 0.595), uniform(0.12, 0.3)][j]
            power = uniform(0.52, 1.21)
            for i in range(n):
                t = pi * (i + phase) / n
                x = w * copysign(abs(cos(t)) ** power, cos(t))
                y = h * sin(t) ** power
                half.append(((x + shear * y) * 1e5, y * 1e5))
        return jitter(half, uniform(300, 2400))

    def child(a, b):
        a, b = aligned(a), aligned(b)
        x, y = a[rng.randrange(19)]
        width = uniform(19000, 51000)
        move = rng.randrange(6)
        dx, dy = gauss(0, 5000), gauss(0, 5500)
        scale = uniform(0.5, 1.55)
        out = []
        for X, Y in a:
            s = 1 if X * x + Y * y > 0 else -1
            if hypot(s * X - x, s * Y - y) < width:
                if move in (0, 1):
                    q, p = min(
                        b + [(-v, -w) for v, w in b], key=lambda z: hypot(X - z[0], Y - z[1])
                    )
                    X += scale * (q - X)
                    Y += scale * (p - Y)
                elif move == 2:
                    X += s * dx
                    Y += s * dy
                elif move == 3:
                    X += s * dx + gauss(0, 4000)
                    Y += s * dy + gauss(0, 4000)
                elif move == 4:
                    X += s * (x - s * X) * (1 - scale)
                    Y += s * (y - s * Y) * (1 - scale)
                else:
                    Y = -Y
            out.append((X, Y))
        return jitter(out, choose([230, 750, 1400, 2600]))

    pool = []
    with subprocess.Popen(
        [executable], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    ) as proc:
        for i in range(1021):
            if i < 96 or rng.random() < 0.2:
                half = fresh()
            else:
                half = child(
                    choose(pool[: choose([6, 16, 48])])[-1],
                    choose(pool)[-1] if rng.random() < 0.8 else base,
                )
            args = (
                choose([33, 41, 49]),
                choose([0.000004, 0.00025, 0.00055, -0.0001, 0.001]),
                choose([0.00008, 0.00028, 0.001]),
            )
            paired = half + [(-x, -y) for x, y in reversed(half)]
            proc.stdin.write(encode(paired) + "\n%d %.8f %.8f\n" % args)
            proc.stdin.flush()
            row = proc.stdout.readline().split()
            if len(row) != 80 or int(row[0]) != i:
                raise RuntimeError(f"Population stopped at {i}; use the saved checkpoint instead")
            loss = float(row[1])
            q = list(map(int, row[4:]))
            points = list(zip(q[::2], q[1::2]))
            dots = points[:19]
            if not pool or loss < pool[0][0]:
                print("Trial", i, "loss", loss, flush=True)
            key = sorted(round(hypot(x, y) / 700) for x, y in dots)
            # Don't let rotated copies of one basin fill the population.
            new = []
            for entry in sorted(pool + [(loss, i, key, dots)]):
                if all(sum(abs(f - g) for f, g in zip(entry[2], b[2])) > 21 for b in new):
                    new.append(entry)
                if len(new) >= 48:
                    break
            pool = new
        proc.stdin.close()
        if proc.wait():
            raise RuntimeError("Population trainer failed")
    return points
