"""Compute the two domination and matching bounds from graph adjacency bit masks."""
from functools import cache
from itertools import combinations

def evaluate(rows):
    n = len(rows)
    vertices = (1 << n) - 1
    assert all(rows)
    leaves = sum(1 << i for i, row in enumerate(rows) if row.bit_count() == 1)
    delta = min(row.bit_count() for row in rows)
    minima = sum(1 << i for i, row in enumerate(rows) if row.bit_count() == delta)
    def neighbors(subset):
        return sum(1 << i for i, row in enumerate(rows) if row & subset)
    def two_dominates(subset):
        return all(subset & (1 << i) or (rows[i] & subset).bit_count() >= 2 for i in range(n))
    gamma = min(s.bit_count() for s in range(vertices + 1) if two_dominates(s))
    @cache
    def match(s):
        if not s:
            return 0
        v = (s & -s).bit_length() - 1
        rest = s ^ (1 << v)
        best = match(rest)
        choices = rows[v] & rest
        while choices:
            bit = choices & -choices
            best = max(best, 1 + match(rest ^ bit))
            choices ^= bit
        return best
    whole = match(vertices)
    residual = match(vertices ^ neighbors(neighbors(leaves)))
    sharp = whole + residual + leaves.bit_count()
    original = whole + residual + minima.bit_count()
    assert gamma <= sharp <= original
    return gamma, sharp, original

def exhaustive(max_n=6):
    passed = tight = strict = 0
    for n in range(2, max_n + 1):
        edges = list(combinations(range(n), 2))
        for mask in range(1 << len(edges)):
            rows = [0] * n
            for i, (u, v) in enumerate(edges):
                if mask & (1 << i):
                    rows[u] |= 1 << v
                    rows[v] |= 1 << u
            if not all(rows):
                continue
            gamma, sharp, original = evaluate(rows)
            passed += 1
            tight += gamma == sharp
            strict += sharp < original
    print(f'{passed} labeled graphs of orders 2 through {max_n} without isolates verified; '
          f'{tight} attain the leaf bound; {strict} give a strict improvement over the catalog bound.')

if __name__ == '__main__':
    exhaustive()
