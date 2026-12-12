#!/usr/bin/env python3
"""Compare tropical cell counts, K-localization, and the identities in the paper."""
from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from math import factorial
import argparse
import json
import random

import core as C
import permutohedral as P
from matroids import rank_functions

counts = Counter()


def ordered_partitions(E):
    for pi in C.partitions(E):
        yield from permutations(pi)


def prefixes(order):
    s = 0
    out = set()
    for block in order[:-1]:
        s |= block
        out.add(s)
    return out


def cell(X, Y, weights):
    """Signed ordinary contribution of a bounded open cell.

    X and Y list equal-coordinate blocks of x and x-w, in decreasing
    order.  Solve equalities first, then apply a strict difference-
    constraints test to the unknown shift of each connected component.
    """
    if len(X)+len(Y) < len(weights)+1 or prefixes(X) & prefixes(Y):
        return 0
    k = len(X)
    nodes = X + Y
    graph = [[] for _ in nodes]
    for i, a in enumerate(X):
        for j, b in enumerate(Y, k):
            if a & b:
                if (a & b).bit_count() > 1:
                    return 0
                w = weights[(a & b).bit_length()-1]
                graph[i].append((j, -w))
                graph[j].append((i, w))
    labels = [-1] * len(nodes)
    offsets = [0] * len(nodes)
    num = 0
    for root in range(len(nodes)):
        if labels[root] >= 0:
            continue
        labels[root] = num
        todo = [root]
        while todo:
            a = todo.pop()
            for b, w in graph[a]:
                if labels[b] < 0:
                    labels[b] = num
                    offsets[b] = offsets[a] + w
                    todo.append(b)
                elif offsets[b] != offsets[a] + w:
                    return 0
        num += 1
    d = [[None] * num for _ in range(num)]
    for i in range(len(nodes)-1):
        if i == k-1:
            continue
        a, b = labels[i], labels[i+1]
        x = offsets[i+1]-offsets[i]
        d[a][b] = x if d[a][b] is None else max(x, d[a][b])
    for h in range(num):
        for i in range(num):
            for j in range(num):
                if d[i][h] is not None and d[h][j] is not None:
                    alt = d[i][h]+d[h][j]
                    d[i][j] = alt if d[i][j] is None else max(alt, d[i][j])
    if any(d[i][i] is not None and d[i][i] >= 0 for i in range(num)):
        return 0
    return (-1)**(num-1)


@lru_cache(None)
def bounded_cells(weights):
    orders = list(ordered_partitions((1 << len(weights))-1))
    return [(X, Y, z) for X in orders for Y in orders if (z := cell(X, Y, weights))]


@lru_cache(maxsize=70000)
def loops(M, order):
    start = 0
    out = 0
    for block in order:
        for j in C.bits(block):
            if M[start | j] == M[start]:
                out |= j
        start |= block
    return out


def tropical(A, Cmat, w):
    out = Counter()
    for X, Y, z in bounded_cells(tuple(w)):
        if loops(A, X) == 0:
            I = loops(Cmat, Y[::-1])
            out[I] += z * (-1)**I.bit_count()
    return {I: c for I, c in out.items() if c}


def reduce_poly(x):
    x = tuple(x)
    while x and x[-1] == 0:
        x = x[:-1]
    return x


@lru_cache(maxsize=3000)
def F(A, Cmat):
    return reduce_poly(P.mixed_F(A, Cmat))


def test_tropical(A, Cmat, w):
    f = tropical(A, Cmat, w)
    g = [0] * (len(w)+1)
    for I, c in f.items():
        g[I.bit_count()] += c
    assert reduce_poly(g) == F(A, Cmat), (A, Cmat, g, F(A, Cmat))
    assert F(A, Cmat) == F(Cmat, A)
    counts["tropical_pairs"] += 1
    return f


def uniform_g(n, r):
    return (0,) + tuple(factorial(n-i-1) // (factorial(r-i)*factorial(n-r-i)*factorial(i-1))
                        for i in range(1, min(r, n-r)+1))


def g(M):
    return tuple(-x for x in F(M, P.matroid_dual(M)))


def beta(M):
    return sum((-1)**(s.bit_count()+M[-1])*r for s, r in enumerate(M))


def check_connected(M):
    E = len(M)-1
    n = C.nlabels(M)
    assert P.connected(M) and n >= 2
    Mstar = P.matroid_dual(M)
    G = g(M)
    assert G == g(Mstar)
    assert G[1] == beta(M) and G[0] == 0
    assert len(G) <= 1 + min(M[-1], n-M[-1])
    assert P.coeff(G, 2) >= beta(M)-1
    assert min(G) >= 0
    three = n >= 4 and all(M[s] + M[E^s] >= M[E]+2 for s in range(1, E)
                            if min(s.bit_count(), n-s.bit_count()) >= 2)
    for i in C.bits(E):
        N = P.minor(M, E ^ i)
        D = P.minor(M, E ^ i, i)
        assert G == (0,) + F(N, P.matroid_dual(D))
        counts["one_deletion_formulas"] += 1
        if n >= 3 and P.connected(N) and P.connected(D):
            remainder = F(D, P.matroid_dual(N))
            assert G == reduce_poly(P.add(P.add(g(N), g(D)), remainder))
            counts["deletion_contraction"] += 1
            if three:
                assert P.coeff(remainder, 2) >= 1
                assert P.coeff(remainder, 3) >= 0
                counts["three_connected_inequalities"] += 1
        elif n >= 4:
            assert not three
    if n <= 5:
        w = [1 << i for i in range(n)]
        full = tropical(M, Mstar, w)
        deleted = tropical(P.minor(M, E ^ 1), P.minor(Mstar, E ^ 1), w[1:])
        assert full == {1 + (I << 1): -v for I, v in deleted.items()}
        counts["labelwise_deletion"] += 1
    counts["connected_matroids"] += 1


def main(extended):
    rng = random.Random(85311)
    for n in range(1, 6):
        family = [M for M in rank_functions(n, 1) if P.loopless(M)]
        for M in family:
            if n >= 2 and P.connected(M):
                check_connected(M)
        w = [1 << i for i in range(n)]
        if n <= 4:
            for A, Cmat in product(family, repeat=2):
                test_tropical(A, Cmat, w)
        else:
            for _ in range(1000 if extended else 50):
                test_tropical(*rng.choices(family, k=2), w)
    U = C.uniform(3, 2)
    assert test_tropical(U, U, [0, 1, 3]) == {0: 2, 1: 1}
    for n in range(2, 9 if extended else 8):
        for r in range(1, n):
            M = C.uniform(n, r)
            assert g(M) == uniform_g(n, r)
            counts["uniform_formulas"] += 1
    fano = C.binary([[i] for i in range(1, 8)])
    assert g(fano) == (0, 3, 5, 3)
    check_connected(fano)
    for _ in range(120 if extended else 25):
        n = rng.choice([6, 7])
        r = rng.randint(2, n-2)
        M = C.binary([[rng.randrange(1, 1 << r)] for _ in range(n)])
        if P.connected(M):
            check_connected(M)
    return dict(sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("These checks need assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--extended", action="store_true")
    args = parser.parse_args()
    print(json.dumps(main(args.extended), indent=2))
