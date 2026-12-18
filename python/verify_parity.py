"""Small exhaustive checks for Sections 1 and 2 of PARITY_PROOF.md.

The direct count uses labelled signs and follows each path. The second
count generates rooted reduced diagrams and fills the faces by ballot
numbers. Compare every coefficient, keeping both port counts separate.
Only the Python standard library is needed.
"""

import sys
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import comb, prod

from verify_annulus import circle, cross


def direct(n):
    diagrams = [circle(w) for w in product((-1, 1), repeat=n) if sum(w) < 0]
    totals = Counter()
    for lower, ports in diagrams:
        r = len(ports)
        for upper, top in diagrams:
            m = cross(lower, upper, ports)
            s = len(top)
            assert m <= min(r, s) and m % 2 == n % 2
            totals[n, 1, r, s] += m
            totals[n, 2, r, s] += comb(m, 2)
    return +totals, len(diagrams) ** 2


def reduced(layer1, layer2, k):
    # All sites must lie on paths from bottom to top.
    lower, ports, _ = layer1
    upper, _, _ = layer2
    visited = 0
    layers = (lower, upper)
    for i in ports:
        side = 1
        while True:
            visited += 1
            if i not in layers[side]:
                if side == 0:
                    return False
                break
            i = layers[side][i]
            side ^= 1
    return visited == k


def layer(w):
    # Name each ordinary face by the opening of its outer arc,
    # and each root by the port preceding it. Record the face
    # abutting the gap immediately AFTER each site.
    mates, ports = circle(w)
    k = len(w)
    faces = [None] * k
    stack = []
    for t in range(k):
        i = (ports[0] + t) % k
        if i not in mates:
            assert not stack
            root = i
        elif w[i] == 1:
            stack.append(i)
        else:
            assert stack.pop() == mates[i]
        faces[i] = stack[-1] if stack else root
    assert not stack
    return mates, ports, faces


def forest(bottom, top):
    _, lo, a = bottom
    _, hi, b = top
    k = len(a)
    up = [k + i for i in hi]
    incident = {}
    for e, (v, w) in enumerate(zip(a, b)):
        incident.setdefault(v, []).append((k + w, e))
        incident.setdefault(k + w, []).append((v, e))
    assert len(incident) == k + len(lo)
    seen = set()
    paths = []
    for start in lo:
        found = []
        todo = [(start, frozenset())]
        while todo:
            v, path = todo.pop()
            assert v not in seen  # would detect a cycle or two lower roots
            seen.add(v)
            if v in up:
                found.append(path)
            for u, e in incident[v]:
                if e not in path:
                    todo.append((u, path | {e}))
        assert len(found) == 1 and len(found[0]) % 2 == 1
        paths.extend(found)
    assert seen == incident.keys()
    ordinary = sorted(seen - set(lo + up))
    # Order the vertices so that the last 2j are the lower, then upper roots.
    groups = [tuple(e for _, e in incident[v]) for v in ordinary + lo + up]
    return groups, paths


@lru_cache(None)
def roots(lengths):
    # Integer counts by total number of additional ports.
    coeff = Counter({0: 1})
    for length in lengths:
        updated = Counter()
        for i in range(length // 2 + 1):
            count = comb(length, i) - (comb(length, i - 1) if i else 0)
            for r, value in coeff.items():
                updated[r + length - 2 * i] += count * value
        coeff = updated
    return tuple(coeff.items())


def fillings(groups, gaps, j):
    lengths = [sum(gaps[e] for e in group) for group in groups]
    if any(v % 2 for v in lengths[: -2 * j]):
        return None
    ordinary = prod(comb(v, v // 2) // (v // 2 + 1) for v in lengths[: -2 * j])
    return ordinary, roots(tuple(lengths[-2 * j : -j])), roots(tuple(lengths[-j:]))


def vectors(n, k):
    # All vectors of k nonnegative gap lengths summing to n-k.
    for cuts in combinations(range(1, n), k - 1):
        yield tuple(b - a - 1 for a, b in zip((0,) + cuts, cuts + (n,)))


@lru_cache(None)
def scaled_weights(data, limit):
    # Substitute y=t/(1+t) and return all coefficients of
    # (1+t)^limit 4^N W/y^j. Nonnegative coefficients in a difference
    # prove the required inequality everywhere on 0 < y < 1.
    ordinary, lower, upper = data
    factor = ordinary * sum(c for _, c in upper)
    return tuple(
        factor * sum(c * comb(limit - r, i - r) for r, c in lower if r <= i)
        for i in range(limit + 1)
    )


def by_faces(k, limit):
    j = 1 if k % 2 else 2
    layers = [layer(w) for w in product((-1, 1), repeat=k) if sum(w) == -j]
    candidates = [(n, g) for n in range(k, limit + 1) for g in vectors(n, k)]
    totals = Counter()
    shapes = comparisons = 0
    for bottom in layers:
        if bottom[1][0] != 0:
            continue
        for top in layers:
            if not reduced(bottom, top, k):
                continue
            shapes += 1
            groups, paths = forest(bottom, top)
            preimages = Counter()
            for n, gaps in candidates:
                data = fillings(groups, gaps, j)
                if data is None:
                    continue
                ordinary, lower, upper = data
                for r, left in lower:
                    for s, right in upper:
                        totals[n, j, j + r, j + s] += ordinary * left * right
                odd = frozenset(e for e, g in enumerate(gaps) if g % 2)
                assert odd == frozenset().union(*(p for p in paths if p & odd))
                if (n - j) % 2 == 0:
                    continue
                assert odd in paths
                smaller = tuple(g - g % 2 for g in gaps)
                preimages[smaller] += 1
                assert preimages[smaller] <= j
                new = fillings(groups, smaller, j)
                assert new is not None
                d = len(odd)
                for x, y in zip(scaled_weights(data, limit), scaled_weights(new, limit)):
                    assert n * x <= (n - d) * 4**d * y
                comparisons += 1
    return totals, shapes, comparisons


if __name__ == "__main__":
    if not __debug__:
        sys.exit("Run without -O so that all assertions are enabled.")
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 12
    assert 1 <= limit
    brute = Counter()
    rooted = Counter()
    total_pairs = total_shapes = total_comparisons = 0
    for n in range(1, limit + 1):
        counts, pairs = direct(n)
        brute.update(counts)
        total_pairs += pairs
        counts, shapes, comparisons = by_faces(n, limit)
        rooted.update(counts)
        total_shapes += shapes
        total_comparisons += comparisons
        for key in brute.keys() | rooted.keys():
            if key[0] == n:
                _, j, r, s = key
                assert n * rooted[key] == j * brute[key], (key, rooted[key], brute[key])
        moments = [sum(value for key, value in brute.items() if key[:2] == (n, j)) for j in (1, 2)]
        print(f"N={n:2d} pairs={pairs:8d} sum(M)={moments[0]:8d} sum(binom(M,2))={moments[1]:8d}")
    print(
        f"Checked {total_pairs} pairs, {total_shapes} reduced diagrams, "
        f"{total_comparisons} odd-gap reductions."
    )
