#!/usr/bin/env python3
"""Exact tests for Pointed chambers and Speyer's polynomial.

The chamber side enumerates bounded intersections of translated cones.
The Chow side performs fixed point summation at all permutations. Neither
side uses the other one's formulas. All choices are deterministic.
"""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
import json
from math import comb, prod
import random

import core as C
import permutohedral as P
import speyer as S
from matroids import rank_functions


counts = Counter()


def trim(x):
    return S.reduce_poly(x)


def multiply(a, b):
    if not a or not b:
        return ()
    return trim(P.mul(a, b, len(a) + len(b) - 2))


@lru_cache(maxsize=50000)
def weight(M, X, Y):
    """t^r chi((1+t)/t) on the interval [X,Y], by the subset formula."""
    r = M[Y] - M[X]
    out = [0] * (r + 1)
    for U in C.subsets(X ^ Y):
        j = M[X | U] - M[X]
        for k in range(j, r + 1):
            out[k] += (-1)**U.bit_count() * comb(r - j, k - j)
    return trim(out)


@lru_cache(maxsize=50000)
def flag_weight(M, order):
    out = (1,)
    prefix = 0
    for block in order:
        out = multiply(out, weight(M, prefix, prefix | block))
        prefix |= block
    return out


def local_test(M, values):
    """Compare the positive-cone Euler sum with the signed Chow expansion."""
    E = len(M) - 1
    h = M[E] - 1
    signs = C.sums(values)
    assert signs[E] == 0 and all(signs[1:E])
    flats = [s for s in range(1, E) if P.flat(M, s)]

    @lru_cache(None)
    def hilbert(X, Y):
        z = (1,)
        for F in flats + [E]:
            if X != F and F & X == X and F | Y == Y:
                a = M[F] - M[X] - 1
                if a:
                    z = P.add(z, multiply((0,) + (1,) * a, hilbert(F, Y)))
        return trim(z)

    @lru_cache(None)
    def calc(X, direction):
        # Group a chain by its first flat greater than X.
        q = weight(M, X, E)
        b = tuple((-1)**(M[E] - M[X] - 1) * x for x in hilbert(X, E))
        for F in flats:
            if X != F and F & X == X:
                tailq, tailb = calc(F, direction)
                if direction * signs[F] > 0:
                    q = P.add(q, multiply(weight(M, X, F), tailq), -1)
                    shift = 0
                else:
                    shift = 1
                term = (0,) * shift + multiply(hilbert(X, F), tailb)
                b = P.add(b, term, (-1)**(M[F] - M[X] - 1))
        return trim(q), trim(b)

    bvalues = []
    for direction in [1, -1]:
        q, b = calc(0, direction)
        b = tuple(P.coeff(b, k) for k in range(h + 1))
        from_local = tuple((-1)**h * sum(P.coeff(q, j) * (-1)**(k - j) *
                                         comb(h - j, k - j) for j in range(k + 1))
                           for k in range(h + 1))
        assert b == from_local, (M, values, b, from_local)
        assert min(b) >= 0 and sum(b) == S.beta(M)
        bvalues.append(b)
        counts["halfspace_signs_and_chow_expansions"] += 1
    assert bvalues[0] == bvalues[1][::-1]


def check_minor(M):
    n = C.nlabels(M)
    E = (1 << n) - 1
    G = S.g(M)
    Z = tuple(P.coeff(G, M[-1] - i) for i in range(M[-1]))
    assert Z == diagonal(M, P.matroid_dual(M))
    counts["reversed_g_formulas"] += 1
    for e in C.bits(E):
        N = P.minor(M, E ^ e)
        if not P.connected(N):
            continue
        A = P.minor(M, E ^ e, e)
        diff = S.reduce_poly(P.add(G, S.g(N), -1))
        L = diagonal(A, P.matroid_dual(N)) if P.loopless(A) else ()
        assert min(L, default=0) >= 0 and diff == multiply((0, 1, 1), L[::-1])
        counts["divisible_minor_differences"] += 1
        if not P.connected(A):
            continue
        F = len(N) - 1
        for U in range(len(N)):
            if P.flat(N, U) and A[U] < N[U]:
                F &= U
        if A[F] < N[F]:
            assert min(P.add(diff, S.g(A), -1)) >= 0
            counts["principal_superadditivity"] += 1


@lru_cache(maxsize=10000)
def Rweights(p, order, degree):
    x = list(P.weights(P.lower(p), order))
    x[order[-1].bit_length() - 1] -= 1
    return tuple((-1)**i * z for i, z in enumerate(P.character(tuple(x), degree)))


@lru_cache(maxsize=2500)
def diagonal(A, p):
    m = A[-1] - 1
    ans = [0] * (m + 1)
    for order, w in P.loc(A):
        basis = P.greedy(A, order)
        e = P.elementary(basis)
        R = Rweights(p, order, m)
        for k in range(m + 1):
            ans[k] += w * P.coeff(R, m - k) * e[k]
    return tuple(P.divide(x, C.nlabels(A)) for x in ans)


@lru_cache(maxsize=20000)
def factor(M, opposite, order, m):
    E = len(M) - 1
    B = P.greedy(M, order[::-1] if opposite else order)
    a = prod(j.bit_length() * (1 if opposite else -1) for j in C.bits(E ^ B))
    entries = []
    for i, z in enumerate(P.elementary(B)[:m + 1]):
        for j in (range(i + 1) if opposite else [i]):
            entries.append((i, j, a * z * (-1 if opposite else 1)**i * comb(i, j)))
    return tuple(entries)


def chow(p, mats):
    """Literal fixed point expansion for a multivariate Chow integral."""
    n = C.nlabels(p)
    m = n - 1 - sum(n - M[-1] for M, _ in mats)
    if m < 0:
        return {}
    ans = Counter()
    for order, w in P.charts(n):
        R = Rweights(p, order, m)
        for terms in product(*(factor(M, op, order, m) for M, op in mats)):
            a, b, c = zip(*terms)
            ans[b] += w * P.coeff(R, m - sum(a)) * prod(c)
    return {k: P.divide(v, n) for k, v in ans.items() if v}


def intersection(orders, displacements, n):
    """Solve all equalities, then the strict difference constraints."""
    assert len(orders) == len(displacements)
    graph = [[] for _ in range(n)]
    inequalities = []
    for order, weights in zip(orders, displacements):
        previous = None
        for block in order:
            head = (block & -block).bit_length() - 1
            for a in C.bits(block ^ (1 << head)):
                j = a.bit_length() - 1
                delta = weights[j] - weights[head]
                graph[head].append((j, delta))
                graph[j].append((head, -delta))
            if previous is not None:
                inequalities.append((previous, head, weights[previous] - weights[head]))
            previous = head

    component = [-1] * n
    values = [0] * n
    k = 0
    for root in range(n):
        if component[root] >= 0:
            continue
        todo = [root]
        component[root] = k
        while todo:
            i = todo.pop()
            for j, delta in graph[i]:
                if component[j] < 0:
                    component[j] = k
                    values[j] = values[i] + delta
                    todo.append(j)
                elif values[j] != values[i] + delta:
                    return 0
        k += 1

    bounds = [[None] * k for _ in range(k)]
    for i, j, w in inequalities:
        a, b = component[i], component[j]
        bound = w + values[j] - values[i]
        if bounds[a][b] is None or bound > bounds[a][b]:
            bounds[a][b] = bound
    for v in range(k):
        for i in range(k):
            for j in range(k):
                if bounds[i][v] is not None and bounds[v][j] is not None:
                    w = bounds[i][v] + bounds[v][j]
                    if bounds[i][j] is None or w > bounds[i][j]:
                        bounds[i][j] = w
        if any(bounds[i][i] is not None and bounds[i][i] >= 0 for i in range(k)):
            return 0
    return (-1)**(k - 1)


@lru_cache(None)
def cells(n, k):
    if k == 2:
        return tuple(((X, Y), sign) for X, Y, sign in S.bounded_cells(tuple(1 << i for i in range(n))))
    # Rapidly separated displacements and a final factor left fixed.
    vectors = tuple(tuple(1 << (j * (n + 2) + i) for i in range(n))
                    for j in range(k - 1)) + ((0,) * n,)
    out = []
    orders = list(S.ordered_partitions((1 << n) - 1))
    prefixes = {X: S.prefixes(X) for X in orders}
    for candidate in product(orders, repeat=k):
        if sum(n - len(X) for X in candidate) > n - 1:
            continue
        # Recession contains a nonzero ray iff all orders have a common prefix.
        if set.intersection(*(prefixes[X] for X in candidate)):
            continue
        sign = intersection(candidate, vectors, n)
        if sign:
            out.append((candidate, sign))
    return tuple(out)


@lru_cache(None)
def face_table(p):
    """Find relative interior points by equality of tight subset inequalities."""
    E = len(p) - 1
    lattice = tuple(C.bases(p))
    tight = tuple(frozenset(X for X, a in enumerate(C.sums(v)) if a == p[X])
                  for v in lattice)
    faces = {}
    table = {}
    for order in S.ordered_partitions(E):
        required = S.prefixes(order[::-1])
        key = tuple(i for i, sets in enumerate(tight) if required <= sets)
        if key not in faces:
            first = lattice[key[0]]
            dim = C.row_reduce(((i, dict(enumerate(C.sub(lattice[i], first))))
                                for i in key), None)
            common = frozenset.intersection(*(tight[i] for i in key))
            number = sum(tight[i] == common for i in key)
            faces[key] = (-1)**dim * number
        table[order] = (key, faces[key])
    return table


def signed_by_face(p, mats):
    """Sum the bounded braid cells with polynomial initial-matroid weights."""
    n = C.nlabels(p)
    m = n - 1 - sum(n - M[-1] for M, _ in mats)
    if m < 0:
        return {}
    table = face_table(p)
    ans = defaultdict(Counter)
    for orders, sign in cells(n, len(mats) + 1):
        face, multiplicity = table[orders[-1]]
        if not multiplicity:
            continue
        values = [flag_weight(M, Y[::-1] if opposite else Y)
                  for (M, opposite), Y in zip(mats, orders)]
        if any(not polynomial for polynomial in values):
            continue
        for term in product(*(enumerate(x) for x in values)):
            powers, coefficients = zip(*term)
            ans[face][powers] += (-1)**m * sign * multiplicity * prod(coefficients)
    return ans


@lru_cache(None)
def witnesses(n):
    return tuple(C.sums(v) for v in product(range(-2, 3), repeat=n) if sum(v) == 0)


def test_mixed(p, mats):
    actual = chow(p, mats)
    faces = signed_by_face(p, mats)
    aggregate = Counter()
    for f in faces.values():
        aggregate.update(f)
    aggregate = {k: v for k, v in aggregate.items() if v}
    assert aggregate == actual, (p, mats, aggregate, actual)
    counts["mixed_chow_and_chamber_equalities"] += 1

    E = len(p) - 1
    split = lambda K, s: K[s] + K[E ^ s] == K[E]
    # An exact witness suffices for the hemisphere criterion. The finite
    # search with small coordinates need not find all possible witnesses.
    lineality = {s for s in range(E + 1) if split(p, s) and
                 all(split(M, s) for M, _ in mats)}
    rays = [s for s in range(1, E) if s not in lineality and split(p, s)
            and all(P.flat(M, E ^ s if op else s) for M, op in mats)]
    good = not rays or any(all(w[s] == 0 for s in lineality) and
                           all(w[s] > 0 for s in rays) for w in witnesses(C.nlabels(p)))
    if good:
        if rays:
            counts["nonvacuous_hemisphere_witnesses"] += 1
        dim = len(lineality).bit_length() - 2
        assert len(lineality) == 2**(dim + 1)
        for f in faces.values():
            assert all((-1)**dim * v >= 0 for v in f.values()), (p, mats, f)
        counts["mixed_sign_checks"] += 1
        counts["nonzero_face_polynomials_checked"] += sum(any(x.values()) for x in faces.values())
        if dim:
            counts["positive_dimensional_common_linealities"] += 1


def run(extended):
    rng = random.Random(192241)
    for n in range(1, 6):
        family = [M for M in rank_functions(n, 1) if P.loopless(M)]
        for M in family:
            if n >= 3 and P.connected(M):
                check_minor(M)
            for _ in range(5 if extended else 2):
                w = [rng.randint(-100, 100) * (1 << (n + 2)) + (1 << i) for i in range(n - 1)]
                w.append(-sum(w))
                rng.shuffle(w)
                local_test(M, w)
        E = (1 << n) - 1
        polys = family + [C.covers(n, [E] * n), C.covers(n, [E, 1, 3 & E]),
                          C.covers(n, [E ^ i for i in C.bits(E)]), (0,) * (E + 1)]
        for _ in range((1700 if extended else 180) if n >= 3 else 40):
            m = rng.randint(1, max(1, 5 - n + int(extended)))
            mats = tuple((rng.choice(family), rng.randrange(2)) for j in range(m))
            test_mixed(rng.choice(polys), mats)
        if n <= 4:
            for A in family:
                for p in polys:
                    test_mixed(p, ((A, 0),))
    fano = C.binary([[i] for i in range(1, 8)])
    vamos = tuple(3 if s in (15, 51, 195, 60, 204) else min(4, s.bit_count())
                  for s in range(256))
    for M in [fano, vamos, P.matroid_dual(fano)]:
        C.validate(M)
        E = len(M) - 1
        n = C.nlabels(M)
        if n <= 7 or extended:
            check_minor(M)
        for _ in range(24 if extended else 4):
            w = [rng.randint(-500, 500) * (E + 1) + (1 << i) for i in range(n - 1)]
            w.append(-sum(w))
            rng.shuffle(w)
            local_test(M, w)
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    options = parser.parse_args()
    print(json.dumps(run(options.extended), indent=2))
