#!/usr/bin/env python3
"""Finite checks for the excess and deletion arguments, using the standard library."""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations
from random import Random
from check import arithmetic, normalized_spaces, walsh

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


class Field:
    def __init__(self, k, primitive):
        self.q = 1 << k
        self.n = n = self.q * self.q
        self.order = 2 * k

        def mul(x, y):
            answer = 0
            while y:
                if y & 1:
                    answer ^= x
                y >>= 1
                x <<= 1
                if x & n:
                    x ^= primitive
            return answer

        # The small-field checker normalizes coordinates with fixed
        # irreducible polynomials. Some bases need a generator other than X.
        for g in range(2, n):
            log = {1: 0}
            p = [1]
            x = g
            while x and x not in log:
                log[x] = len(p)
                p.append(x)
                x = mul(x, g)
            if x == 1 and len(p) == n - 1:
                break
        assert x == 1 and len(p) == n - 1
        self.p = p * 2
        self.log = log

    def times(self, x, y):
        return self.p[self.log[x] + self.log[y]] if x and y else 0

    def ratio(self, x, y):
        return self.p[self.log[x] - self.log[y]] if x else 0

    def subfield(self, degree):
        assert self.order % degree == 0
        return {0, *self.p[:self.n-1:(self.n-1)//((1<<degree)-1)]}

    def trace(self, x, degree):
        total = 0
        for _ in range(degree):
            total ^= x
            x = self.times(x, x)
        assert total in (0, 1)
        return total

    def annihilator(self, subset, base, degree):
        return {a for a in base if all(not self.trace(self.times(a, x), degree) for x in subset)}


def random_space(rng, ground, target, initial=None):
    space = {0} if initial is None else set(initial)
    assert 0 in space and len(space) <= target
    while len(space) < target:
        x = rng.choice(ground)
        if x not in space:
            space |= {t ^ x for t in space}
    return space


def quotient_columns(F, U):
    columns = defaultdict(set)
    for x in U:
        for y in U:
            if x != y:
                columns[F.ratio(x, y)].add(y)
    return columns


def greedy(F, U):
    chosen, differences = set(), set()
    for i in sorted(F.log[x] for x in U):
        new = {i-j for j in chosen}
        if new.isdisjoint(differences):
            chosen.add(i)
            differences.update(new)
    return {F.p[i] for i in chosen}


def grid(F, U, columns, V, stats):
    X = U - V
    ratios = Counter(F.ratio(x, y) for x in V for y in V if x != y)
    products = Counter(F.times(x, y) for x in V for y in V)
    if max(ratios.values(), default=0) > 2 or max(products.values(), default=0) > 4:
        return
    stats["valid subsets"] += 1
    m = len(X)
    b = 0
    excess = 0
    grids = set()
    for z, params in columns.items():
        r = len(params)
        if r < 2:
            continue
        excess += r - 1
        cols = {t: (t, F.times(t, z), t ^ F.times(t, z)) for t in params}
        assert all(len(set(col)) == 3 and set(col) <= U for col in cols.values())
        bz = sum(len(X.intersection(col)) >= 2 for col in cols.values())
        b += bz
        assert r <= 6 + bz
        if bz:
            assert r-1 <= 6*bz
            continue
        for s in params:
            for t in params - {s}:
                a = list(zip(cols[s], cols[t], cols[s ^ t]))
                rows = [i for i in range(3) if X.intersection(a[i])]
                assert len(rows) >= 2
                i, j = rows[:2]
                u = next(l for l in range(3) if a[i][l] in X)
                v = next(l for l in range(3) if a[j][l] in X)
                assert u != v and a[i][v] in V and a[j][u] in V
                assert F.times(a[i][u], a[j][v]) == F.times(a[i][v], a[j][u])
                key = (i, j, u, v, a[i][u], a[j][v], a[i][v], a[j][u])
                assert key not in grids
                grids.add(key)
    assert b <= 3*m*m and len(grids) <= 72*m*m and excess <= 42*m*m
    stats["grids with sparse columns"] += len(grids)
    stats["two-hole columns"] += b


def check_degree(F, U, columns):
    B = sum(len(v) - 1 for v in columns.values())
    degrees = Counter(F.times(z, t) for z, v in columns.items() if len(v) > 1 for t in v)
    assert 2*sum(degrees.values()) <= 3*B
    for z, v in columns.items():
        assert all(degrees[F.times(z, t)] >= len(v) - 1 for t in v)
        assert 2*len(v)*(len(v)-1) <= 3*B
    assert (F.n - 2) - len(columns) == 3*F.q - 4 + B
    return B


def check_directions(F, U, columns, stats):
    q, n = F.q, F.n
    B = check_degree(F, U, columns)
    K = range(n)
    dual = F.annihilator(U, K, F.order) - {0}
    assert len(dual) == q-1
    assert {z: len(c) for z, c in columns.items()} == {
        z: len(c) for z, c in quotient_columns(F, dual).items()}
    e = [max(0, len(columns.get(z, ())) - 1) for z in K]
    P = [2, 2] + [int(z not in columns) for z in range(2, n)]
    f = [p-h for p, h in zip(P, e)]
    assert sum(e) == B
    assert all(w % q == 0 for w in walsh(f))
    if B < Q(q, 2):
        assert all(abs(a) <= 2 * abs(b) for a, b in zip(walsh(f), walsh(P)))
    annihilators = []
    fields = []
    for index in (3, 4):
        if F.order % index:
            continue
        G = F.subfield(F.order // index)
        l = len(G)
        seen = set()
        rc = Counter()
        c = Q(0)
        error = 0
        size_sum = 0
        for x in U:
            if x in seen:
                continue
            W = U.intersection({F.times(x, t) for t in G})
            seen.update(W)
            w = len(W)+1
            r = Counter(F.ratio(a, b) for a in W for b in W)
            rc.update(r)
            size_sum += (w-1)*(w-2)
            if w*w > l:
                cj = Q(w*w, l) - 1
                assert all(r[z] >= cj for z in G if z)
                assert sum(r[z]-cj for z in G if z) == Q((l-w)**2, l)
                c += cj
                error += l
            else:
                error += (w-1)*(w-2)
        assert seen == U
        assert size_sum <= l+B
        assert all(rc[z] == len(columns.get(z, ())) for z in G if z > 1)
        assert sum(abs(e[z]-c) for z in G) <= error + l+2*c
        d = round(c*l/q) * (q//l)
        assert abs((c-d)*l) <= Q(q, 2)
        add = [int(x in G)*d for x in K]
        w = walsh([int(x in G) for x in K])
        assert all(y in (0,l) for y in w)
        annihilators.append({i for i,t in enumerate(w) if t})
        fields.append(G)
        f = [x+y for x,y in zip(f,add)]
        stats["direction partitions"] += 1
    spectrum = walsh(f)
    assert all(y % q == 0 for y in spectrum)
    assert sum(y*y for y in spectrum) == n * sum(x*x for x in f)
    assert all(f[z] >= 1 for z in range(2,n) if z not in columns)
    if len(annihilators) == 2:
        assert len(annihilators[0] & annihilators[1]) == q
        assert len(fields[0] & fields[1]) ** 6 == q
        stats["two-field overlaps"] += 1
    stats["dual spaces"] += 1


def endpoint(F, stats):
    G = F.subfield(4)
    elements = G - {0}
    A4 = {frozenset({0,x,y,x^y}) for x,y in combinations(elements,2)}
    A8 = {frozenset({x for x in G if not F.trace(F.times(x,a),4)}) for a in elements}
    assert (len(A4), len(A8)) == (35,15)
    dual = {A:F.annihilator(A,G,4) for A in A4|A8}
    for A in A4|A8:
        for C in A4:
            I, J, multA, multC = {}, {}, {}, {}
            for t in elements:
                I[t] = A.intersection(F.times(t,c) for c in C)
                J[t] = {F.ratio(x,t) for x in I[t]}
                assert J[t] <= C
                ip = {x for x in dual[A] if F.times(x,t) in dual[C]}
                assert len(ip)*len(A)*len(C) == len(G)*len(I[t])
                multA[t] = len(A.intersection(F.times(t,x) for x in A))
                multC[t] = len(C.intersection(F.times(t,x) for x in C))
                cp = len(dual[C].intersection(F.times(t,x) for x in dual[C]))
                assert multC[t]*len(G) == cp*len(C)**2
            for t in elements:
                for u in elements-{t}:
                    z = F.ratio(t,u)
                    assert len(I[t] & I[u]) <= multC[z]
                    assert len(J[t] & J[u]) <= multA[z]
                    stats["ordered rectangle comparisons"] += 1
    # Plane duality with the trace from the ambient field.
    K = range(F.n)
    P = {x ^ F.times(F.p[1],y) for x in G for y in G}
    line = F.annihilator(P,K,F.order)
    assert len(P) == 256 and len(line) == 16
    assert all(F.times(t,x) in line for x in line for t in G)
    return P,line


def run():
    rng = Random(44117)
    for k, polynomial in ((2,0b10011),(3,0b1000011),(4,0b100011011),(6,0x1053)):
        F = Field(k, polynomial)
        stats = Counter()
        if k <= 4:
            _, _, _, quot = arithmetic(k)
            spaces = [set(u) for u in normalized_spaces(k,quot)]
        else:
            P,line = endpoint(F,stats)
            spaces = []
            K = range(F.n)
            inits = [{0}, line, F.subfield(3), F.subfield(4), F.subfield(6)]
            for j in range(36):
                if j % 3 == 0:
                    init = random_space(rng, sorted(P), 1 << (j // 3 % 5 + 2))
                else:
                    init = inits[j % len(inits)]
                U0 = random_space(rng,K,F.q,init)
                dual = F.annihilator(U0,K,F.order)
                assert len(U0 & line)*F.n == len(dual & P)*len(U0)*len(line)
                spaces.append(U0-{0})
        for U in spaces:
            columns = quotient_columns(F,U)
            check_directions(F,U,columns,stats)
            candidates = [greedy(F,U)]
            if k <= 3:
                u = sorted(U)
                candidates += [{x for i,x in enumerate(u) if (mask>>i)&1}
                               for mask in range(1<<len(u))]
            for V in candidates:
                grid(F,U,columns,V,stats)
        print(f"k={k}, q={F.q}, {dict(sorted(stats.items()))}",flush=True)


if __name__ == "__main__":
    run()
