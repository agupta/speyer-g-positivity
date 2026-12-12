"""Exact nonequivariant Euler characteristics via torus fixed points.

Put T_i = 1 + (i+1) z and evaluate the constant term at z=0.  Clearing
denominators by the Vandermonde product keeps every operation integral.
The matroid rank tables below use bit masks.  Polynomial coefficients
are stored starting with the constant term.
"""
from functools import lru_cache
from itertools import permutations
from math import comb, prod

import core as C


def coeff(a, k):
    return a[k] if 0 <= k < len(a) else 0


def add(a, b, sign=1):
    return tuple(coeff(a, i) + sign * coeff(b, i) for i in range(max(len(a), len(b))))


def mul(a, b, degree):
    out = [0] * (degree + 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            if i+j > degree:
                break
            out[i+j] += x*y
    return tuple(out)


def minor(p, S, X=0):
    masks = [X]
    for b in C.bits(S):
        masks += [x | b for x in masks]
    return tuple(p[s] - p[X] for s in masks)


def matroid_dual(p):
    return C.dual(p, (1,) * C.nlabels(p))


def loopless(M):
    return all(M[x] for x in C.bits(len(M)-1))


def connected(M):
    E = len(M)-1
    return all(M[s] + M[E ^ s] > M[E] for s in range(1, E))


def flat(M, s):
    return all(M[s | j] > M[s] for j in C.bits(len(M)-1-s))


def truncation(M):
    return tuple(min(r, M[-1]-1) for r in M)


def lower(p):
    E = len(p)-1
    return tuple(p[E] - p[E ^ s] for s in range(E+1))


def greedy(M, order):
    prefix = 0
    out = 0
    for j in order:
        if M[prefix | j] > M[prefix]:
            out |= j
        prefix |= j
    return out


def weights(p, order):
    """Greedy vector, also used on a table of lower bounds."""
    prefix = 0
    out = [0] * len(order)
    for j in order:
        out[j.bit_length() - 1] = p[prefix | j] - p[prefix]
        prefix |= j
    return tuple(out)


@lru_cache(None)
def vandermonde(n):
    return prod(j-i for j in range(n) for i in range(j))


@lru_cache(maxsize=12)
def charts(n):
    E = (1 << n)-1
    return tuple((order, vandermonde(n)//prod(a.bit_length()-b.bit_length()
                           for a, b in zip(order, order[1:])))
                 for order in permutations(C.bits(E)))


@lru_cache(maxsize=120)
def loc(M):
    E = len(M)-1
    if not loopless(M):
        return ()
    out = []
    for order, d in charts(C.nlabels(M)):
        basis = greedy(M, order)
        factor = d * prod(-i.bit_length() for i in C.bits(E ^ basis))
        out.append((order, factor))
    return tuple(out)


def divide(x, n):
    q, r = divmod(x, vandermonde(n))
    assert r == 0
    return q


@lru_cache(None)
def elementary(mask):
    out = (1,)
    for b in C.bits(mask):
        out = mul(out, (1, b.bit_length()), len(out))
    return out


def mixed_F(A, Cmat):
    """The coefficients of F(A,C) by K-localization, with loopless inputs."""
    assert len(A) == len(Cmat) and loopless(A) and loopless(Cmat)
    dual = matroid_dual(Cmat)
    n = C.nlabels(A)
    E = len(A)-1
    r, d = A[-1], dual[-1]
    ans = [0] * (d+1)
    for order, w in loc(A):
        basis = greedy(dual, order)
        assert (order[-1] & basis) == 0
        x = elementary(basis)
        y = elementary(E ^ basis ^ order[-1])
        for i in range(d+1):
            ans[i] += w * (-1)**i * x[d-i] * coeff(y, r-1-d+i)
    return tuple(divide(a, n) for a in ans)


def generalized_binomial(a, j):
    return comb(a, j) if a >= 0 else (-1)**j * comb(j-1-a, j)


@lru_cache(maxsize=24000)
def power(i, a, degree):
    return tuple(i**j * generalized_binomial(a, j) for j in range(degree + 1))


def character(exponents, degree):
    out = (1,)
    for i, a in enumerate(exponents):
        if a:
            out = mul(out, power(i+1, a, degree), degree)
    return out


@lru_cache(maxsize=24000)
def wedge_character(mult, a, eta, degree):
    t = [[1]] + [[]] * a
    for j, count in enumerate(mult):
        for _ in range(count):
            for u in reversed(range(a)):
                t[u+1] = add(t[u+1], mul(t[u], (1, j+1), degree))
    if eta:
        for u in range(1, a+1):
            t[u] = add(t[u], t[u-1], -1)
    return tuple(t[a])


def chi(M, p, aux=(), differences=(), sign=1):
    """chi(M, L_p^sign tensor auxiliary) with optional mixed differences.

    Each auxiliary entry is (polymatroid rank table, exterior degree, eta),
    where eta=1 requests division of lambda_t by 1+t.
    """
    if not loopless(M):
        return 0
    degree = M[-1]-1
    n = C.nlabels(M)
    s = lower(p)
    dif = tuple(map(lower, differences))
    total = 0
    for order, w in loc(M):
        u = weights(s, order)
        # Product (1 + (i+1)z) over all but the last element comes
        # from clearing the cotangent denominator at the fixed point.
        exponents = tuple(int((1 << i) != order[-1]) - sign*u[i] for i in range(n))
        factor = character(exponents, degree)
        for q, a, eta in aux:
            factor = mul(factor, wedge_character(weights(q, order), a, eta, degree), degree)
        for sp in dif:
            f = character(tuple(-a for a in weights(sp, order)), degree)
            factor = mul(factor, add(f, (1,), -1), degree)
        total += w * coeff(factor, degree)
    return divide(total, n)
