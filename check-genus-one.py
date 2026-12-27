#!/usr/bin/env python3
"""Finite checks for the four-mark guide. Standard library only, no input."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations
from math import factorial, gcd, isqrt

if not __debug__:
    raise SystemExit("Run without -O so that all checks are enabled.")


def branches_disjoint(q, beta, exponent):
    # F_q[u]/(u^3-u-beta). A cubic with no root is irreducible.
    assert all((t**3 - t - beta) % q for t in range(q))
    zero, one, u = (0, 0, 0), (1, 0, 0), (0, 1, 0)

    def add(x, y):
        return tuple((a + b) % q for a, b in zip(x, y))

    def scale(n, x):
        return tuple(n * a % q for a in x)

    def mul(x, y):
        a, b, c = x
        d, e, f = y
        t = b*f + c*e
        return ((a*d + beta*t) % q, (a*e + b*d + t + beta*c*f) % q,
                (a*f + b*e + c*d + c*f) % q)

    def power(x, n):
        if n == 0:
            return one
        t = power(mul(x, x), n // 2)
        return mul(x, t) if n % 2 else t

    def determinant(matrix):
        answer = zero
        for perm in permutations(range(4)):
            parity = sum(perm[i] > perm[j] for i, j in combinations(range(4), 2))
            term = one
            for row, i in zip(matrix, perm):
                term = mul(term, row[i])
            answer = add(answer, scale((-1)**parity, term))
        return answer

    # In the paper's x coordinate, J(x)=-(B*x+C)/(A*x+B).
    a = power(u, exponent)
    b, c = power(a, q), power(a, q*q)
    assert power(c, q) == a and add(add(a, b), c) != zero
    A, B, C = mul(b, add(b, c)), mul(a, b), mul(a, add(a, c))
    assert A != zero and mul(A, C) != mul(B, B)
    # H(x) cleared of denominators, in descending order.
    h, k, l = mul(A, A), add(scale(2, mul(A, C)), scale(-4, mul(B, B))), mul(C, C)

    def transformed(x, y):
        m = scale(-1, add(mul(B, x), mul(C, y)))
        n = add(mul(A, x), mul(B, y))
        return add(add(mul(h, mul(m, m)), mul(k, mul(m, n))), mul(l, mul(n, n)))

    r, t = transformed(one, zero), transformed(zero, one)
    s = add(transformed(one, one), scale(-1, add(r, t)))
    return determinant([[h, k, l, zero], [zero, h, k, l],
                        [r, s, t, zero], [zero, r, s, t]]) != zero


def example(q, a, b, d, sign):
    assert q > b > 2*a > 0 and 0 < d < b and sign in (-1, 1)
    assert all(q % n for n in range(2, isqrt(q) + 1))
    L = q*q + q + 1
    v = 1 if sign == 1 else b + 1
    prefix = {v + sign*i for i in (0, a, b, d)}
    N, star = max(prefix), v + sign*d
    assert len({x+y for x, y in combinations_with_replacement(prefix, 2)}) == 10

    # Find a Singer line via the trace recurrence, then independently
    # search for an affine embedding of 0,a,b with d external.
    for beta in range(1, q):
        if any((t**3 - t - beta) % q == 0 for t in range(q)):
            continue
        x, y, z = 3, 0, 2
        line = set()
        for i in range(L):
            if x == 0:
                line.add(i)
            x, y, z = y, z, (y + beta*x) % q
        if len(line) == q+1 and len({(i-j) % L for i in line for j in line}) == L:
            break
    else:
        raise AssertionError("no suitable polynomial")
    for h in sorted(line):
        for t in range(1, L):
            if (h+a*t) % L not in line or (h+b*t) % L not in line or gcd(t, L) != 1:
                continue
            alpha = (h+d*t) % L
            if alpha not in line and branches_disjoint(q, beta, alpha):
                inv = pow(t, -1, L)
                D = {(v + sign*(i-h)*inv - 1) % L + 1 for i in line}
                assert prefix - D == {star}
                print(f"q={q} beta={beta} h={h} t={t}", end=" ")
                return replay(L, q, D, prefix, N, star)
    raise AssertionError("no suitable embedding")

def replay(L, q, D, prefix, N, star):
    # Derive J and P using modular sums. Count the curve independently.
    J, P = {}, {}
    for x in D:
        y, = (y for y in D if (x+y-star-1) % L + 1 in D)
        J[x] = y
        P[x] = (x+y-star-1) % L + 1
    assert all(J[J[x]] == x and P[J[x]] == P[x] for x in D)
    curve = [(x, y) for x in D for y in D if P[y] == J[P[x]]]
    assert (len(curve) - q - 1)**2 <= 4*q

    # Brute integer conflicts indexed by their result, including doubles.
    marks = {x for x in D if x > 2*N}
    pair = {}
    for x, y in combinations_with_replacement(sorted(marks), 2):
        for a in prefix:
            z = x + y - a
            if z in marks:
                assert a == star and z not in pair and z > max(x, y)
                pair[z] = (x, y)
    parent = {}
    for z, xy in pair.items():
        for w in set(xy).intersection(pair):
            assert w not in parent
            parent[w] = z
    depth = {}
    for z in sorted(pair, reverse=True):
        depth[z] = 0 if z not in parent else depth[parent[z]] + 1
    forks = {z for z, (x, y) in pair.items() if x != y and x in pair and y in pair}
    height = max(depth.values())

    # Ordered path counts, with multiplicity two at each non-diagonal
    # child and multiplicity one at each diagonal child.
    def path(x, j):
        if min(x, J[x]) <= 2*N:
            return False
        total = x + J[x] - star
        for _ in range(j):
            x = P[x]
            if J[x] <= 2*N:
                return False
            total += J[x] - star
        return total <= L

    def mult(z):
        x, y = pair[z]
        return 1 if x == y else 2

    A, B = [], [0]
    for j in range(height+2):
        initial = [z for z in pair if depth[z] >= j]
        A.append(len(initial))
        assert Counter(P[x] for x in D if path(x, j)) == Counter(
            {z: mult(z) for z in initial})
        if j == 0:
            continue
        parents = [z for z in forks if depth[z]+1 >= j]
        B.append(len(parents))
        # P(x) != J(P(x)) removes parents with only one distinct child.
        count = Counter(P[P[x]] for x, y in curve
                        if path(x, j) and P[x] != J[P[x]]
                        and 2*N < y < J[P[x]] + star - 2*N)
        assert count == Counter({z: 2*mult(pair[z][0])*mult(pair[z][1]) for z in parents})

    # Verify the matching, its exact count and the integer Sidon conclusion.
    matched, deleted = set(), set()
    for z, xy in pair.items():
        if depth[z] % 2:
            continue
        children = set(xy).intersection(pair)
        if children:
            w = min(children)
            assert z not in matched and w not in matched
            matched.update((w, z))
            deleted.add(w)
    saved = sum(A[j]-A[j+1]-B[j]+B[j+1] for j in range(1, height+1, 2))
    assert len(matched) == 2*saved == 2*len(deleted)
    deleted.update(pair[z][0] for z in set(pair)-matched)
    assert len(deleted) <= A[0]-saved
    diff = {abs(x-y) for x, y in combinations(prefix, 2)}
    extra = {x for x, y in combinations(sorted(marks-deleted), 2) if y-x in diff}
    assert len(extra) <= 6
    final = prefix | (marks - deleted - extra)
    assert len({x+y for x, y in combinations_with_replacement(final, 2)}) == len(final)*(len(final)+1)//2
    diagonal_forks = sum(any(mult(w) == 1 for w in pair[z]) for z in forks)
    print(f"|C|={len(curve)} A={A} B={B[1:]} saved={saved} size={len(final)}")
    return len(curve), A, B[1:], saved, len(final), diagonal_forks


def constants():
    # Bound e^(-1) by consecutive alternating partial sums.
    a = lambda j: Fraction(1, 2*factorial(j+2))
    H = lambda j: sum(Fraction((-1)**i, factorial(i)) for i in range(j+1))
    value = lambda t: Fraction(25, 24) - Fraction(5, 8)*t
    lo, hi = value(H(20)), value(H(21))
    cutoff = Fraction(3, 4)
    for j in range(1, 12, 2):
        # The extra simplex variable is integrated with weight t_3.
        n = j + 2
        integral = (Fraction(1, n) - Fraction(1, n+1)) / factorial(n-1)
        assert integral / 8 == a(j+1) / 4
        cutoff += a(j)-a(j+1)-(a(j+1)-a(j+2))/4
    assert Fraction("0.8117420159") < cutoff < lo < hi < Fraction("0.8117420160")
    print(f"cutoff(11)={cutoff}, exact constant in (0.8117420159, 0.8117420160)")


if __name__ == "__main__":
    constants()
    # A negative control with intersecting branch sets.
    assert not branches_disjoint(79, 4, 13)
    # First test has a fork with one diagonal child.
    assert example(61, 1, 12, 4, 1) == (64, [14, 5, 1, 0], [1, 0, 0], 3, 48, 1)
    # A nontrivial gcd and reflection.
    assert example(107, 2, 12, 8, -1) == (88, [25, 8, 3, 0], [1, 1, 0], 5, 86, 0)
    # Includes two competing deletions at depth three.
    assert example(317, 2, 9, 5, -1) == (320, [82, 30, 7, 2, 0], [3, 1, 1, 0], 22, 256, 0)
