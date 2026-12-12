"""Finite checks for the polymatroid manuscript. Uses only the Python standard library.

A rank function is a tuple indexed by bit masks. A Koszul chain in a
fixed multidegree is a sparse dictionary from wedge masks to coefficients.
All row reductions are exact over a chosen prime field or over Q.
"""
from collections import defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import comb


def bits(s):
    while s:
        i = s & -s
        yield i
        s -= i


def subsets(s):
    t = s
    while True:
        yield t
        if not t:
            return
        t = (t - 1) & s


def many(s, k):
    for labels in combinations(tuple(bits(s)), k):
        yield sum(labels)


@lru_cache(None)
def partitions(s):
    if not s:
        return ((),)
    x = s & -s
    return tuple((a | x,) + tail for a in subsets(s ^ x)
                 for tail in partitions(s ^ x ^ a))


def nlabels(p):
    n = len(p).bit_length() - 1
    assert len(p) == 1 << n
    return n


def indicator(s, n):
    return tuple((s >> i) & 1 for i in range(n))


def units(n):
    return [indicator(0, n)] + [indicator(1 << i, n) for i in range(n)]


def add(u, v):
    return tuple(x + y for x, y in zip(u, v))


def sub(u, v):
    return tuple(x - y for x, y in zip(u, v))


def scale(p, k):
    return tuple(k * x for x in p)


def sums(u):
    a = [0] * (1 << len(u))
    for s in range(1, len(a)):
        a[s] = a[s & (s - 1)] + u[(s & -s).bit_length() - 1]
    return a


def validate(p):
    nlabels(p)
    m = len(p) - 1
    assert p[0] == 0
    for s in subsets(m):
        for a in bits(m ^ s):
            assert p[s] <= p[s | a]
            for b in bits(m ^ (s | a)):
                assert p[s] + p[s | a | b] <= p[s | a] + p[s | b]


def rank_of(vertices, n):
    return tuple(max(v) for v in zip(*(sums(u) for u in vertices))) if vertices else (0,) * (1 << n)


def uniform(n, r):
    return tuple(min(r, s.bit_count()) for s in range(1 << n))


def covers(n, edges):
    return tuple(sum(bool(s & a) for a in edges) for s in range(1 << n))


def dual(p, cage=None):
    m = len(p) - 1
    if cage is None:
        cage = tuple(p[i] for i in bits(m))
    c = sums(cage)
    return tuple(c[s] + p[m ^ s] - p[m] for s in range(m + 1))


def binary_rank(vectors):
    piv = {}
    for x in vectors:
        while x:
            a = x & -x
            if a not in piv:
                piv[a] = x
                break
            x ^= piv[a]
    return len(piv)


def binary(blocks):
    return tuple(binary_rank(x for i in bits(s) for x in blocks[i.bit_length() - 1])
                 for s in range(1 << len(blocks)))


def feasible(p, u):
    return min(u, default=0) >= 0 and all(x <= y for x, y in zip(sums(u), p))


def lattice(p, total=None):
    n = nlabels(p)
    # Enumerating directly avoids relying on any augmentation statement.
    for u in product(*(range(p[1 << i] + 1) for i in range(n))):
        if (total is None or sum(u) == total) and feasible(p, u):
            yield u


def bases(p):
    return tuple(lattice(p, p[-1]))


def cave(p):
    """Direct inclusion-exclusion over the independent vectors."""
    n = nlabels(p)
    D = set(lattice(p))
    values = {}
    for a in D:
        v = sum((-1) ** (p[-1] - sum(a) - s.bit_count()) for s in range(1 << n)
                if add(a, indicator(s, n)) in D)
        if v:
            values[a] = v
    return values


def product_bases(A, B):
    return tuple(sorted({add(a, b) for a in A for b in B}))


def squarefree_masks(n, i):
    return tuple(many((1 << n) - 1, i))


def top_chains(B, i):
    """All possible degree d+i Koszul chains from degree-d monomials."""
    chains = defaultdict(list)
    n = len(B[0])
    for s in squarefree_masks(n, i):
        shift = indicator(s, n)
        for b in B:
            chains[add(b, shift)].append(s)
    return chains


def inverse(x, prime):
    return pow(x, -1, prime) if prime else Fraction(1, x)


def axpy(v, c, w, prime):
    for i, x in w.items():
        t = v.get(i, 0) + c * x
        if prime:
            t %= prime
        if t:
            v[i] = t
        else:
            v.pop(i, None)


def row_reduce(vectors, prime, relations=False):
    """Return pivots (or all kernel vectors), using the first nonzero pivot."""
    piv = {}
    kernel = []
    for label, raw in vectors:
        col = {}
        axpy(col, 1, raw, prime)
        vec = {label: 1} if relations else {}
        while col:
            k = min(col)
            c = col[k]
            if k not in piv:
                v, w = {}, {}
                axpy(v, inverse(c, prime), col, prime)
                if relations:
                    axpy(w, inverse(c, prime), vec, prime)
                piv[k] = v, w
                break
            axpy(col, -c, piv[k][0], prime)
            if relations:
                axpy(vec, -c, piv[k][1], prime)
        else:
            if relations:
                kernel.append(vec)
    return kernel if relations else len(piv)


def boundary(s):
    return {s ^ j: (-1) ** i for i, j in enumerate(bits(s))}


def homology(B, i, prime=2):
    groups = {}
    for u, faces in top_chains(B, i).items():
        cycles = row_reduce(((s, boundary(s)) for s in faces), prime, True)
        if cycles:
            groups[u] = cycles
    return groups


def exterior(v, w, prime):
    product = {}
    for a, x in v.items():
        for b, y in w.items():
            if a & b:
                continue
            inv = sum((b & (j - 1)).bit_count() for j in bits(a))
            axpy(product, x * y * (-1) ** inv, {a | b: 1}, prime)
    return product


def products(groups, prime=2):
    images = defaultdict(list)
    for left, right in groups:
        for u, V in left.items():
            for v, W in right.items():
                z = add(u, v)
                for a in V:
                    for b in W:
                        y = exterior(a, b, prime)
                        if y:
                            images[z].append(y)
    return {u: row_reduce(enumerate(vectors), prime) for u, vectors in images.items()}


def dimensions(H):
    return {u: len(v) for u, v in H.items()}


def predicted_shift(p, i):
    """Compute the partition formula independently of chains."""
    h = tuple(min(sum(p[b] + b.bit_count() - 1 for b in pi)
                  for pi in partitions(s)) for s in range(len(p)))
    if h[-1] < p[-1] + i:
        return None
    return tuple(min(r + i, t) for r, t in zip(p, h))


def threshold(p, i):
    out = 1
    for s in range(1, len(p)):
        Q = [(sum(p[b] for b in pi) - p[s], len(pi)) for pi in partitions(s)]
        c = max(k for d, k in Q if d == 0)
        w = min(i, s.bit_count() - c)
        for d, k in Q:
            if d:
                out = max(out, (w - s.bit_count() + k + d - 1) // d)
    return out


def psd(A):
    """Symmetric elimination with integer entries and no rounding."""
    while A:
        if any(row[i] < 0 for i, row in enumerate(A)):
            return False
        i = next((i for i, row in enumerate(A) if row[i]), None)
        if i is None:
            return not any(x for row in A for x in row)
        order = [k for k in range(len(A)) if k != i]
        A = [[A[i][i] * A[j][k] - A[i][j] * A[i][k] for k in order] for j in order]
    return True


def one_positive(H):
    # For nonzero nonnegative H, take the Schur complement along the vector of ones.
    sums_h = [sum(row) for row in H]
    s = sum(sums_h)
    return psd([[sums_h[i] * sums_h[j] - s * entry for j, entry in enumerate(row)]
                for i, row in enumerate(H)])


def hessian(values, u):
    E = units(len(u))
    return [[values.get(add(u, add(x, y)), 0) for y in E] for x in E]


def hessian_points(values):
    points = set()
    for a in values:
        E = units(len(a))
        for x in E:
            for y in E:
                b = sub(sub(a, x), y)
                if min(b) >= 0:
                    points.add(b)
    return points

