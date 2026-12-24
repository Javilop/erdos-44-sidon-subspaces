#!/usr/bin/env python3
"""Exact tests of the finite part of the window lemma, using only the standard library."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement
from math import isqrt


def need(ok, label):
    if not ok:
        raise ArithmeticError(label)


def sidon(B):
    return len({y-x for x,y in combinations(B,2)}) * 2 == len(B) * (len(B)-1)


def window(B, M, N, b):
    """Count all ordered pairs of marks, then test the two endpoint sets."""
    h, s = M - N, len(B)
    J = set(range(1, M+b))
    A = {j for j in J if j <= h+b or j > N-1}
    ends = {x for x in B if x <= h or x > N}
    r = Counter(j for x in B for j in range(x, x+b))
    need(all(r[j] == sum(j-b < x <= j for x in B) for j in J), "shifted count")
    need(sum(r.values()) == b*s, "first moment")
    pairs = b*s + 2*sum(max(0,b-y+x) for x,y in combinations(B,2))
    need(sum(t*t for t in r.values()) == pairs, "pair identity")
    need(pairs <= b*s + b*(b-1), "second moment")
    need(sum(r[j] for j in A) >= len(ends)*b, "endpoint allocation")
    need(len(A) <= 2*(h+b), "endpoint area")
    # Integer scale d stands for the denominator of a rational centre b/d.
    for d in {isqrt(M), isqrt(M)+1}:
        var = sum((d*r[j]-b)**2 for j in J)
        bound = d*d*(b*s+b*(b-1))-2*d*b*b*s+len(J)*b*b
        need(var <= bound, "centred moment")
        need(max(0,d*b*len(ends)-b*len(A))**2 <= len(A)*var, "Cauchy")
    residues = Counter(x % N for x in B)
    repeats = sum(t*(t-1)//2 for t in residues.values())
    need(repeats <= (M-1)//N, "repeated residues")
    first = len([x for x in B if x <= N])
    last = len([x for x in B if x > h])
    if 2*h <= M:
        need(len(ends) >= 2*(s-max(first,last)), "two one-period comparisons")


def test():
    sets = tests = 0
    M = 14
    for length in range(1,7):
        for B in combinations(range(1,M+1),length):
            valid = sidon(B)
            need(valid == (len({x+y for x,y in combinations_with_replacement(B,2)}) ==
                           length*(length+1)//2), "Sidon definitions disagree")
            if not valid:
                continue
            sets += 1
            for N in (5,8,11,13,14):
                for b in (1,2,4,9):
                    window(B,M,N,b)
                    tests += 1
    need(tests > 10000, "coverage")
    try:
        window((1,2,3), M, 12, 3)
    except ArithmeticError as e:
        need(str(e) == "second moment", "wrong rejection")
    else:
        raise RuntimeError("arithmetic progression accepted")
    need(Q(29289,100000) < Q(1,2), "test range")
    # Rational enclosure for 1-1/sqrt(2).
    need(2*(1-Q(29289,100000))**2 > 1 > 2*(1-Q(29290,100000))**2, "coefficient")
    print(f"Sidon sets {sets}, exact window tests {tests}, non-Sidon control rejected.")


if __name__ == "__main__":
    test()
