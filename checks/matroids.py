"""Enumerate rank functions on a labeled ground set indexed by bit masks."""
from itertools import combinations

import core as C


def rank_functions(n, cap):
    """All labeled integral ranks with p({i}) <= cap by successive extension."""
    p = [0] * (1 << n)

    def extend(s):
        if s == len(p):
            yield tuple(p)
            return
        labels = tuple(C.bits(s))
        lo = max(p[s ^ i] for i in labels)
        hi = min((p[s ^ i] + p[s ^ j] - p[s ^ i ^ j]
                  for i, j in combinations(labels, 2)), default=cap)
        for r in range(lo, hi + 1):
            p[s] = r
            yield from extend(s + 1)
    yield from extend(1)
