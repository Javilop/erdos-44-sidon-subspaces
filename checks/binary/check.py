#!/usr/bin/env python3
"""Independent finite and rational-arithmetic checks for the quotient collision note.

Uses only the Python standard library. The finite checks do not prove
the asymptotic estimates. Run with assertions enabled.
"""
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations

if not __debug__:
    raise RuntimeError("Run without -O so assertions are active.")


def powers():
    a, b = Q(173, 104), Q(476, 285)
    assert a + Q(4, 3) == 3 - Q(1, 312)
    assert b + Q(4, 3) == 3 + Q(1, 285)
    for x, q_loss, goal in [(a, 0, Q(15267, 2)), (b, Q(2, 285), 6993)]:
        n_gain = 4 - Q(4, 3) - x
        q_gain = n_gain - 1 + q_loss
        r_loss = 3 + 12 * x + Q(3, 2) * n_gain
        assert r_loss / q_gain == goal < 8000
    delta = Q(1, 8000)
    assert 1 - 6 * delta > 0
    assert max(Q(2, 3), Q(1, 2) + Q(75, 2) * delta) < Q(51, 52) * (1 - Q(3, 2) * delta)


def arithmetic(k):
    q = 1 << k
    size = q * q
    modulus = {2: 0b10011, 3: 0b1000011, 4: 0b100011011}[k]

    def product(x, y):
        r = 0
        while y:
            if y & 1:
                r ^= x
            x <<= 1
            if x & size:
                x ^= modulus
            y >>= 1
        return r

    times = [[product(x, y) for y in range(size)] for x in range(size)]
    inv = [0] + [times[x].index(1) for x in range(1, size)]
    assert all(len(set(row)) == size for row in times[1:])
    quot = [[times[x][inv[y]] for y in range(size)] for x in range(size)]
    return q, times, inv, quot


def normalized_spaces(k, quot):
    # The normalized spaces contain 1. In reduced row-echelon form,
    # row 1 is the vector 1 and the other k-1 rows have zero first bit.
    for pivots in combinations(range(1, 2 * k), k - 1):
        active = [(i, j) for i in pivots for j in range(i + 1, 2 * k) if j not in pivots]
        for mask in range(1 << len(active)):
            rows = {i: 1 << i for i in pivots}
            for h, (i, j) in enumerate(active):
                if mask >> h & 1:
                    rows[i] ^= 1 << j
            space = [0, 1]
            for row in rows.values():
                space += [x ^ row for x in space]
            u = tuple(sorted(space[1:]))
            if all(tuple(sorted(quot[x][v] for x in u)) >= u for v in u):
                yield u


def counts(u, v, quot):
    return Counter(quot[x][y] for x in u for y in v if x != y)


def collisions(c):
    return sum(a * (a - 1) for a in c.values())


def largest_sidon(u, times):
    # Two distinct unordered pairs of points with the same product
    # cannot both survive. Branch on a point removed from a conflict.
    colors = {}
    conflicts = set()
    for i, x in enumerate(u):
        for j in range(i + 1):
            t = times[x][u[j]]
            pair = (1 << i) | (1 << j)
            for other in colors.setdefault(t, []):
                conflicts.add(pair | other)
            colors[t].append(pair)
    ordered = sorted(conflicts, key=lambda a: (a.bit_count(), a))

    @lru_cache(maxsize=None)
    def visit(mask):
        for c in ordered:
            if mask & c == c:
                return max(visit(mask ^ (1 << i)) for i in range(len(u)) if (c >> i) & 1)
        return mask.bit_count()

    return visit((1 << len(u)) - 1)


def walsh(values):
    out = list(values)
    step = 1
    while step < len(out):
        for start in range(0, len(out), 2 * step):
            for i in range(start, start + step):
                a, b = out[i], out[i + step]
                out[i], out[i + step] = a + b, a - b
        step *= 2
    return out


def check_trim(q, u, v, quot, missing):
    x = set(u) - set(v)
    m = len(x)
    a, b, d = (counts(*pair, quot) for pair in [(v, v), (x, v), (x, x)])
    original = counts(u, u, quot)
    assert all(t % 2 for t in original.values())
    if max(a.values(), default=0) <= 2:
        lost = sum(original.values()) - sum(a.values())
        assert all(original[z] >= 3 for z, t in a.items() if t == 2)
        assert collisions(a) <= 2 * lost <= 4 * (q - 1) * m
    if max(a.values(), default=0) <= 1:
        excess = sum(t - 1 for t in original.values())
        assert max(original.values(), default=0) <= 1 + 2 * m
        assert excess <= 2 * (q - 1) * m
        assert collisions(original) <= (2 * m + 1) * excess
    s = a + b
    assert s == counts(u, v, quot)
    assert sum(t * t for t in b.values()) == m * len(v) + sum(d[z] * a[z] for z in d)
    f = [m + 2, m + 2] + [1 - s[z] for z in range(2, q * q)]
    assert all(f[z] == 1 for z in missing)
    mass = sum(t * t for t in f)
    assert mass == 3 * q + 4 + (q + 6) * m + 2 * m * m + collisions(s)
    if m * m <= q:
        assert mass <= 16 * (q * (1 + m) + collisions(a))
    spectrum = walsh(f)
    assert all(t % q == 0 for t in spectrum)
    assert sum(t * t for t in spectrum) == q * q * mass
    assert sum(t != 0 for t in spectrum) <= mass
    return mass


def finite(k):
    q, times, inv, quot = arithmetic(k)
    total = 0
    trim_cases = 0
    best, min_d, min_dist4 = 0, None, None
    distribution = Counter()
    for u in normalized_spaces(k, quot):
        total += 1
        r = counts(u, u, quot)
        missing = set(range(2, q * q)) - r.keys()
        assert {z ^ 1 for z in missing} == {inv[z] for z in missing} == missing
        assert len(missing) >= 3 * q - 4
        d = collisions(r)
        min_d = d if min_d is None else min(d, min_d)
        if max(r.values()) == 3:
            lam2 = sum(t == 3 for t in r.values())
            assert d == 6 * lam2
            min_dist4 = lam2 if min_dist4 is None else min(min_dist4, lam2)
        b = largest_sidon(u, times)
        assert (b == q - 1) == (d == 0)
        best = max(best, b)
        distribution[(d, b)] += 1
        if k <= 3:
            masks = range(1 << len(u))
        else:
            masks = [0, 1, 7, 85, 0x7FF, (1 << len(u)) - 1]
        for mask in masks:
            v = tuple(x for i, x in enumerate(u) if (mask >> i) & 1)
            mass = check_trim(q, u, v, quot, missing)
            trim_cases += 1
            if v == u:
                assert mass == 3 * q + 4 + d
    # Orbit counts by stabilizer. k=2,3 have a single short spread orbit.
    # At k=4 there is also a collection of 357 F4-linear spaces, of
    # which 17 are F16-linear and 340 split into four orbits of size 85.
    expected = {2: 1 + (35 - 5) // 15, 3: 1 + (1395 - 9) // 63,
                4: 1 + (357 - 17) // 85 + (200787 - 357) // 255}
    assert total == expected[k]
    print(f"k={k}, q={q}, orbits={total}, min D={min_d}, "
          f"largest Sidon size={best}, fewest deletions={q-1-best}, "
          f"min lambda_2 at max intersection two={min_dist4}, "
          f"trimming cases={trim_cases}")
    print("  (D, max Sidon size) with orbit counts:", sorted(distribution.items()))


if __name__ == "__main__":
    powers()
    print("Incidence exponents and subfield cutoff passed.")
    for dim in [2, 3, 4]:
        finite(dim)
