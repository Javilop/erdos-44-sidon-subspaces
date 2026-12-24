#!/usr/bin/env python3
"""Small-field and exact-arithmetic tests. These do not prove the limiting gap."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from seed import verify

if not __debug__:
    raise RuntimeError("The tests require assertions to be active.")


class Field:
    def __init__(self, p, k):
        self.p = p
        self.q = q = p ** k
        self.size = size = q * q
        self.n = n = size - 1
        self.u = range(1, size)
        degree = 2 * k

        def digits(x):
            return [(x // (p ** i)) % p for i in range(degree)]

        def pack(row):
            return sum((c % p) * p ** i for i, c in enumerate(row))

        coords = [digits(x) for x in range(size)]
        self.add = [[pack(x + y for x, y in zip(v, w)) for w in coords] for v in coords]
        self.neg = [row.index(0) for row in self.add]

        # Find a monic polynomial for which the indeterminate generates
        # all nonzero residues. Hence the quotient ring is a field.
        for poly in product(range(p), repeat=degree):
            if poly[0] == 0:
                continue
            powers = []
            x = 1
            while x and x not in powers:
                powers.append(x)
                a = coords[x]
                x = pack(t - a[-1] * c for t, c in zip([0] + a[:-1], poly))
            if x == 1 and len(powers) == n:
                break
        assert x == 1 and len(powers) == n
        self.L = L = {x: j for j, x in enumerate(powers)}
        self.mul = [[powers[(L[x] + L[y]) % n] if x and y else 0
                     for y in range(size)] for x in range(size)]
        self.quot = [[powers[(L[x] - L[y]) % n] if x and y else 0
                      for y in range(size)] for x in range(size)]


def representatives(F, k):
    p = F.p
    for pivots in combinations(range(1, 2 * k), k - 1):
        active = [(i, j) for i in pivots for j in range(i + 1, 2 * k) if j not in pivots]
        for values in product(range(p), repeat=len(active)):
            rows = {i: p ** i for i in pivots}
            for (i, j), c in zip(active, values):
                rows[i] += c * p ** j
            space = list(range(p))
            for row in rows.values():
                space = [F.add[x][F.mul[row][t]] for x in space for t in range(p)]
            u = tuple(sorted(space[1:]))
            if all(tuple(sorted(F.quot[x][v] for x in u)) >= u for v in u):
                yield set(space)


def affine_cosets(F, U):
    done = set(U)
    for x in F.u:
        if x not in done:
            d = {F.add[x][y] for y in U}
            assert not done.intersection(d)
            done.update(d)
            yield d


def pairs(F, D):
    return Counter(F.quot[x][y] for x in D for y in D if x != y)


def line_check(F, D, scalars, R, X):
    r, q = len(scalars), len(D)
    lines = set()
    for x, y in combinations(D, 2):
        v = F.add[x][F.neg[y]]
        lines.add(frozenset(F.add[x][F.mul[t][v]] for t in scalars))
    assert len(lines) * r * (r - 1) == q * (q - 1)
    mean = Q(r * len(X), q)
    variance = Q(0)
    bad = []
    for line in lines:
        assert line <= D and len(line) == r
        status = {F.quot[x][y] in R for x, y in combinations(line, 2)}
        assert len(status) == 1
        i = len(line & X)
        variance += (i - mean) ** 2
        if status.pop():
            bad.append(i)
    p = Q(len(X), q)
    assert variance == Q(q * (q - r), r - 1) * p * (1 - p)
    assert len(bad) * r * r * (r - 1) >= q * (q - r)
    if bad:
        assert sum(i * (i - 1) for i in bad) <= 2 * (r - 1) * len(bad)


def test_fields(p, k):
    F = Field(p, k)
    n, q = F.n, F.q
    h = n // 5
    short = {z for z in range(2, n + 1) if min(F.L[z], n - F.L[z]) <= h}
    orbit_count = coset_count = 0
    cases = Counter()
    for U in representatives(F, k):
        orbit_count += 1
        r0 = pairs(F, U - {0})
        R = set(r0) | {1}
        S = set(F.u) - R
        scalars = {s for s in range(F.size) if {F.mul[s][u] for u in U} <= U}
        r = len(scalars)
        assert len(S) * r <= q * q * (r - 1)
        assert {F.add[1][F.neg[z]] for z in S} == {F.quot[1][z] for z in S} == S
        if r == 2:
            weights = {
                z: (z in short) + (F.add[1][z] in short)
                   + (F.quot[z][F.add[1][z]] in short)
                for z in range(2, F.size)}
            assert 3 * len(short & S) == sum(weights[z] for z in S)
            assert 3 * len(short & S) <= len(S) + sum(max(0, w - 1) for w in weights.values())
        for D in affine_cosets(F, U):
            coset_count += 1
            cases[r] += 1
            s = pairs(F, D)
            assert {z for z in s if s[z] == 1} == S
            assert all(s[z] == 1 or s[z] >= r for z in s)
            # Greedy integer Sidon subset in positive representatives.
            A, diffs, X = [], set(), set()
            for a, x in sorted((F.L[x] or n, x) for x in D):
                fresh = {a - b for b in A}
                if not fresh.intersection(diffs):
                    A.append(a)
                    X.add(x)
                    diffs.update(fresh)
            sx = pairs(F, X)
            assert max(sx.values(), default=0) <= 2
            assert len(diffs) == len(X) * (len(X) - 1) // 2
            for z in range(2, n + 1):
                d = F.L[z]
                sign = (d <= h) - (d >= n - h)
                term = sign * ((d in diffs) - (n - d in diffs))
                assert int(z in S and z in short) >= term - int(z in short) * (s[z] - sx[z])
            y = D - X
            cross = sum(F.quot[v][w] in short for v in y for w in X)
            internal = sum(F.quot[v][w] in short for v in y for w in y)
            loss = sum(s[z] - sx[z] for z in short)
            assert loss == 2 * cross + internal
            if r >= 3:
                line_check(F, D, scalars, R, X)
            if r == q:
                assert len(X) == q
    print(f"p={p}, k={k}: {orbit_count} scalar orbits, {coset_count} proper translates,"
          f" counts by scalar field order {dict(sorted(cases.items()))}")


def constants():
    h = Q(1, 5)
    lower_mass = Q(299, 300)
    assert 1 - lower_mass ** 2 < Q(1, 150)
    assert 8 * h ** 3 / 3 - 4 * h ** 4 == Q(28, 1875)
    assert (Q(1, 2) + 9 * h ** 2) / 3 == Q(43, 150)
    assert 4 * Q(28, 1875) / 150 < Q(1, 50) ** 2
    assert Q(8, 25) - Q(43, 25 * 150) - Q(1, 50) > Q(43, 150)
    print("Rational gap inequalities passed.")


def window_constants():
    h = Q(1, 5)
    lam = Q(9, 10)
    p = Q(9999, 10000)
    d = Q(2, 10000)
    rt_d = Q(15, 1000)
    eta = Q(52, 1000)
    assert Q(8, 9) < lam * p * p
    assert (Q(93, 100) - Q(5, 8)) ** 2 > Q(93, 100) * Q(7, 100)
    assert Q(93, 100) ** 2 < p * p * lam
    assert (2 * 6 * Q(5, 8) - 1) ** 2 > 8 * 6 - 7
    assert 1 - p ** 2 < d < rt_d ** 2
    assert (1 - eta) ** 2 < p ** 2 * lam
    assert 1 / lam < Q(19, 18) ** 2
    assert 4 * h * Q(19, 18) < 1
    assert 1 - 2 + Q(17, 25) + Q(2, 5) == Q(2, 25)
    b = 2 * h - (h ** 2 + (lam + h - 1) ** 2) / lam
    assert b == 2 - lam - Q(17, 25) / lam == Q(31, 90)
    assert b - 4 * h / 18 - eta ** 2 - Q(43, 150) > Q(1, 100)
    assert Q(1, 100) ** 2 > 2 * h * d
    assert 4*h*d + 2*h*rt_d + 3*(1-p) + 2*eta/100 < Q(8, 1000)
    assert 2 - 1 - Q(17, 25) - Q(43, 150) == Q(1, 30)
    assert 1 - Q(999, 1000) ** 2 < Q(2, 1000) < Q(45, 1000) ** 2
    assert 2 * h * Q(2, 1000) < Q(3, 100) ** 2
    assert 4*h*Q(2,1000) + 2*h*Q(45,1000) + Q(3,1000) + Q(6,100000) < Q(23,1000)
    tail = Q(21, 100000)
    assert 1 / p ** 2 - 1 < tail and d < tail
    assert 2 * tail < Q(5, 10000) < p - Q(999, 1000)
    assert Q(96, 100) + (Q(96, 100) - Q(1, 2)) / 4 > 1
    print("Rational window estimates, localized loss, and tail reduction passed.")


if __name__ == "__main__":
    verify()
    constants()
    window_constants()
    for pair in [(2, 2), (2, 3), (2, 4), (3, 2)]:
        test_fields(*pair)
