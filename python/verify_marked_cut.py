"""Finite checks for the tagged-cut argument. Standard library only."""

from functools import lru_cache
from itertools import product
from math import prod


@lru_cache(None)
def planar(ports):
    if not ports:
        return ((),)
    return tuple(
        ((ports[0], ports[j]),) + a + b
        for j in range(1, len(ports), 2)
        for a in planar(ports[1:j])
        for b in planar(ports[j + 1 :])
    )


def size(e):
    if e is None:
        return 1
    x, y = sorted(e)
    return max(1, x * x + y * y - 2 if x < 0 < y else (x - y) ** 2 - 1)


def step(e, pi, s, t):
    # Directly follow a marked segment through the new vertex.
    def relabel(i):
        if i == 1 and s == 1:
            return -1
        if i == -1 and t == 1:
            return 1
        return i - s if i > 0 else i + t

    if s == t == 1 and (1 in e or -1 in e):
        if set(e) == {-1, 1}:
            return None
        e = (pi[1], pi[-1])
    return tuple(map(relabel, e))


def predicted(e, pi):
    x, y = sorted(e)
    if (x, y) == (-1, 1):
        return [1, 1, 1, 6]
    if x < 0 < y:
        return None  # product test only
    if -1 in e:
        return predicted(tuple(-i for i in e), {-k: -v for k, v in pi.items()})
    if 1 not in e:
        return [size(e)] * 4
    z = pi[-1]
    d = y - 1
    after = max(1, d * d + (z + 1) ** 2 - 2 if z < 0 else (z - y) ** 2 - 1)
    assert (after > size(e)) == (z <= -4 or z >= 2 * y + 1)
    return sorted([size(e)] * 3 + [after])


def check_moves():
    count = 0
    for n in range(1, 10):
        for pairs in planar(tuple(range(-n, 0)) + tuple(range(1, n + 1))):
            pi = dict(pairs) | {v: k for k, v in pairs}
            for e in pairs:
                values = sorted(size(step(e, pi, s, t)) for s, t in product((-1, 1), repeat=2))
                want = predicted(e, pi)
                if want is None:
                    assert prod(values) <= size(e) ** 4, (pairs, e, values)
                else:
                    assert values == want, (pairs, e, values, want)
                count += 1
    print("Marked chords checked:", count)


def mates(word):
    stack, defects, edges = [], [], {}
    for i, sign in enumerate(word):
        if sign == 1:
            stack.append(i)
        elif stack:
            j = stack.pop()
            edges[i], edges[j] = j, i
        else:
            defects.append(i)
    return edges, defects


def follow(m, start, layer):
    i = start
    path = []
    while i in m[layer]:
        path.append(i)
        i = m[layer][i]
        layer ^= 1
        if i == start and layer == 0:
            return path
    return None


def check_counts():
    # Finite version of (1). For length n, count only cycles with
    # max(site) - min(site) < n, wherever their minimum lies.
    for n in range(1, 9):
        left = right = 0
        for word in product((-1, 1), repeat=2 * n):
            top, bottom = word[:n], word[n:]
            m = (mates(top)[0], mates(bottom)[0])
            closed = follow(m, 0, 0)
            if closed:
                left += len(closed)
            if (top[0], bottom[0]) != (1, 1):
                continue
            (a, da), (b, db) = mates(top[1:]), mates(bottom[1:])
            if not da or not db:
                continue
            i, layer, length = da[0], 1, 1
            while i in (a, b)[layer]:
                i = (a, b)[layer][i]
                layer ^= 1
                length += 1
            if (i, layer) == (db[0], 1):
                right += 1 + length
        assert left == right, (n, left, right)
        print(f"n={n}: mass of finite components of span < n = {left}/{4**n}")


def port_path(words, i):
    layer = int(i < 0)
    if len(words[layer][1]) < abs(i):
        return None
    start = words[layer][1][abs(i) - 1]
    vertex = start
    arcs = [[], []]
    layer ^= 1
    while vertex in words[layer][0]:
        nxt = words[layer][0][vertex]
        arcs[layer].append(tuple(sorted((vertex, nxt))))
        vertex, layer = nxt, layer ^ 1
    if vertex not in words[layer][1]:
        return None
    port = (1 - 2 * layer) * (words[layer][1].index(vertex) + 1)
    return port, start, vertex, arcs, 1 + sum(map(len, arcs))


def free_half_length(layer, start, end, *paths):
    active = set(range(start + 1, end))
    for path in paths:
        for i, j in path[3][layer]:
            active.difference_update(range(i, j + 1))
    assert start < end and len(active) % 2 == 0
    return len(active) // 2


def check_recount(n):
    from collections import Counter
    from fractions import Fraction
    from math import comb

    def ratios(m):
        return [
            Fraction(comb(2 * m, m + j) - comb(2 * m, m + j + 1), comb(2 * m, m) // (m + 1))
            for j in range(m + 1)
        ]

    observed, predicted = Counter(), Counter()
    layers = [mates(w) for w in product((-1, 1), repeat=n)]
    for words in product(layers, repeat=2):
        a = port_path(words, 1)
        if a is None or a[0] < 0:
            continue
        y, s, t, _, length = a
        observed[y, 0] += length
        if y == 2:
            for i, ri in enumerate(ratios(free_half_length(0, s, t, a))):
                predicted[2 + 2 * i, 0] += length * ri
        b = port_path(words, -1)
        if b is None:
            continue
        z = b[0]
        observed[y, z] += length
        if y != 2 or z not in (-2, 3):
            continue
        m = free_half_length(0, s, t, a, b)
        r = free_half_length(int(z < 0), b[1] if z < 0 else t, b[2], a, b)
        for i, ri in enumerate(ratios(m)):
            for j, rj in enumerate(ratios(r)):
                predicted[2 + 2 * i, -2 - 2 * j if z < 0 else 3 + 2 * i + 2 * j] += length * ri * rj
    assert observed == predicted, observed - predicted
    print(f"Recount at n={n}: {len(observed)} weighted port events match exactly")


def check_segments(n):
    """Count unoriented simple segments by their minima in each finite word.

    Each word pair is scanned both directly and by its suffixes. A path
    ending at the right boundary is usable up to its last physical site.
    """

    def ray(edges, start, layer, left_limit=0):
        seen = {start}
        v = start
        while v in edges[layer]:
            v = edges[layer][v]
            if v < left_limit or v in seen:
                break
            seen.add(v)
            layer ^= 1
        return seen

    def predicted_segments(edges):
        ans = [0] * n
        for start in range(n):
            paths = [ray(edges, start, side, start) - {start} for side in range(2)]
            a, b = map(len, paths)
            shared = bool(paths[0] & paths[1])
            if shared:
                assert paths[0] == paths[1]
            for k in range(1, n):
                ans[k] += int(a >= k) + int(b >= k)
                if shared:
                    ans[k] += (k - 1) * int(a >= k)
                else:
                    ans[k] += max(0, min(a, k - 1) + min(b, k - 1) - k + 1)
        return ans

    layers = [mates(w)[0] for w in product((-1, 1), repeat=n)]
    for edges in product(layers, repeat=2):
        actual = [0] * n
        for v in range(n):
            for side in range(2):
                size = len(ray(edges, v, side))
                for k in range(1, size):
                    actual[k] += 1
        assert actual == [2 * x for x in predicted_segments(edges)], edges
    print(f"Segment identity at n={n}: all {4**n} word pairs, all lengths")


if __name__ == "__main__":
    check_moves()
    check_counts()
    check_recount(8)
    check_recount(9)
    check_segments(7)
