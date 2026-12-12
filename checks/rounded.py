#!/usr/bin/env python3
"""Exact tests for inclusion, rounding, and unitary point formulas.

A matroid is specified by its rank table on bit masks. A weight is a
pair (M, op) with M loopless and op=1 indicating pullback by Cremona.
The support tables given to rounded() already contain the rounded-down
integer values, including an integer total. Common lattice translation
does not change the result.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb, prod
from random import Random
import json

import chambers as A
import core as C
import permutohedral as P
import speyer as S
from matroids import rank_functions


counts = Counter()


def dimension(n, mats):
    return n - 1 - sum(n - M[-1] for M, op in mats)


def rounded(s, mats):
    """Direct localization using BEST's substitution for the twist."""
    n = C.nlabels(s)
    m = dimension(n, mats)
    if m < 0:
        return {}
    ans = Counter()
    for order, w in P.charts(n):
        ex = list(P.weights(s, order))
        ex[order[-1].bit_length()-1] -= 1
        R = tuple((-1)**i*z for i, z in enumerate(P.character(tuple(ex), m)))
        for terms in product(*(A.factor(M, op, order, m) for M, op in mats)):
            a, b, c = zip(*terms)
            if sum(a) <= m:
                ans[b] += w * P.coeff(R, m-sum(a)) * prod(c)
    return {k: P.divide(v, n) for k, v in ans.items() if v}


@lru_cache(None)
def all_cells(n, k):
    """All transverse translated braid cells, including unbounded ones."""
    vectors = tuple(tuple(1 << (j * (n + 2) + i) for i in range(n))
                    for j in range(k - 1)) + ((0,) * n,)
    orders = tuple(S.ordered_partitions((1 << n) - 1))
    prefix = {X: S.prefixes(X) for X in orders}
    out = []
    for candidate in product(orders, repeat=k):
        if sum(n - len(X) for X in candidate) > n - 1:
            continue
        z = A.intersection(candidate, vectors, n)
        if z:
            recession = set.intersection(*(prefix[X] for X in candidate))
            out.append((candidate, z, recession))
    return tuple(out)


def test_rounding(p, b, mats):
    """R = P + eps H with H strict and lower support b of total zero."""
    n = C.nlabels(p)
    assert b[-1] == 0
    m = dimension(n, mats)
    s = tuple(a - int(w < 0) for a, w in zip(P.lower(p), b))
    actual = rounded(s, mats)
    cells = all_cells(n, len(mats) + 1)
    table = A.face_table(p)
    byface = defaultdict(Counter)
    for orders, sign, recession in cells:
        if any(b[S] >= 0 for S in recession):
            continue
        face, multiplicity = table[orders[-1]]
        if not multiplicity:
            continue
        values = [A.flag_weight(M, Y[::-1] if op else Y)
                  for (M, op), Y in zip(mats, orders)]
        if any(not polynomial for polynomial in values):
            continue
        if recession:
            counts['contributing_unbounded_braid_cells'] += 1
        for term in product(*(enumerate(x) for x in values)):
            powers, coeffs = zip(*term)
            byface[face][powers] += (-1)**m * sign * multiplicity * prod(coeffs)
    aggregate = Counter()
    for z in byface.values():
        assert all(t >= 0 for t in z.values()), (p, b, mats, z)
        aggregate.update(z)
    assert {i: z for i, z in aggregate.items() if z} == actual
    counts['rounded_chamber_equalities'] += 1
    if not P.connected(p):
        counts['lower_dimensional_lattice_limits'] += 1


def test_wall(s, F, mats):
    """Integer-level wall for F with free lower support values elsewhere."""
    E = len(s) - 1
    J = E ^ F
    old = rounded(s, mats)
    reduced = list(s)
    reduced[F] -= 1
    new = rounded(tuple(reduced), mats)
    actual = {k: new.get(k, 0) - old.get(k, 0) for k in set(old) | set(new)}
    actual = {k: v for k, v in actual.items() if v}
    active = all(P.flat(M, J if op else F) for M, op in mats)
    expected = Counter()
    if active:
        first = tuple((P.minor(M, F, J if op else 0), op) for M, op in mats)
        second = tuple((P.minor(M, J, 0 if op else F), op) for M, op in mats)
        left = rounded(P.minor(s, F), first)
        right = rounded(P.minor(s, J, F), second)
        for (a, x), (b, y) in product(left.items(), right.items()):
            expected[C.add(a, b)] += x*y
    assert actual == {a: z for a, z in expected.items() if z}
    counts['wall_equalities'] += 1
    counts['nonzero_wall_equalities'] += int(bool(actual))


def randpoint(n, rng):
    denom = 100003
    while True:
        v = [rng.randrange(1, denom) for _ in range(n-1)]
        v.append((-sum(v)) % denom)
        rng.shuffle(v)
        y = C.sums(v)
        if all(z % denom for z in y[1:-1]):
            break
    return tuple(z//denom for z in y)


def hodge(s, mats):
    n = C.nlabels(s)
    m = dimension(n, mats)
    values = rounded(s, mats)
    out = Counter()
    for a, v in values.items():
        out[sum(a)] += v
    return tuple(sum(out[j] * (-1)**(p-j) * comb(m-j, p-j)
                     for j in range(p+1)) for p in range(m+1))


def test_point(n, mats, rng):
    s = randpoint(n, rng)
    minus = tuple(-a - int(i not in (0, len(s)-1)) for i, a in enumerate(s))
    z = hodge(s, mats)
    opposite = hodge(minus, mats)
    assert z == opposite[::-1] and min(z, default=0) >= 0
    counts['unitary_sign_and_duality'] += 1


def test_lines(M, s):
    E = len(M)-1
    ans = comb(s[E]-1, 2) - sum(comb(s[S], 2) for S in range(1, E)
                                if M[S] == 2 and P.flat(M, S))
    assert ans == rounded(s, ((M, 0),)).get((0,), 0)
    counts['rank_three_line_formulas'] += 1
    return ans


def test_inclusion(A, B, mats):
    old = rounded(P.lower(A), mats)
    new = rounded(P.lower(B), mats)
    assert all(new.get(k, 0) >= old.get(k, 0) for k in set(old) | set(new))
    counts['unit_gap_monotonicity'] += 1


def run(extended):
    rng = Random(903552)
    for n in range(2, 6):
        E = (1 << n)-1
        family = [M for M in rank_functions(n, 1) if P.loopless(M)]
        full = [M for M in family if P.connected(M)]
        pairs = [(U, V) for U in full for V in full if U[-1] == V[-1] and
                 U != V and all(0 <= v-u <= 1 for u, v in zip(U, V))]
        high = [M for M in family if M[E] >= n-1]
        polys = family + [(0,)*(E+1), C.covers(n, [E, E, 1]),
                          C.covers(n, [E^i for i in C.bits(E)])]
        for M in family:
            if M[E] == 3 and all(M[F] == 2 for F in C.many(E, 2)):
                test_lines(M, randpoint(n, rng))
        for _ in range(300 if extended else 50):
            k = rng.choice([1, 2, min(n, 3)])
            mats = tuple((rng.choice(family if k == 1 else high), rng.randrange(2))
                         for _ in range(k))
            if dimension(n, mats) < 0:
                continue
            test_point(n, mats, rng)
            arbitrary = tuple([0] + [rng.randrange(-2, 4) for _ in range(E)])
            test_wall(arbitrary, rng.randint(1, E-1), mats)
            if pairs:
                test_inclusion(*rng.choice(pairs), mats)
            if k > max(1, 6-n):
                continue
            w = [rng.randint(-n*n, n*n) for _ in range(n-1)]
            w.append(-sum(w))
            rng.shuffle(w)
            b = tuple(a + i.bit_count() * (i.bit_count()-n)
                      for i, a in enumerate(C.sums(w)))
            test_rounding(rng.choice(polys), b, mats)
    fano = C.binary([[i] for i in range(1, 8)])
    s = tuple(5*i.bit_count()//7 for i in range(128))
    assert test_lines(fano, s) == -1
    h = hodge(s, ((fano, 0),))
    assert h == (-1, 4, 0)
    if extended:
        for _ in range(15):
            test_lines(fano, randpoint(7, rng))
    result = dict(sorted(counts.items()))
    result['fano_point_hodge_coefficients'] = h
    return result


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true')
    args = parser.parse_args()
    print(json.dumps(run(args.extended), indent=2))
