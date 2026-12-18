"""Finite tests for passing from two circular words to an iid exterior."""

from collections import Counter
from itertools import product
from math import comb

from verify_marked_cut import mates


def circle(w):
    # Read a negative-excess word on the circle. An opening finds
    # a closing within one turn. Use a direct search to avoid relying
    # on the conversion to a linear word in the check below.
    assert sum(w) < 0
    n = len(w)
    m = {}
    for i, a in enumerate(w):
        if a == 1:
            h = 1
            j = i
            while h:
                j = (j + 1) % n
                h += w[j]
            assert j not in m
            m[i], m[j] = j, i
    return m, [i for i in range(n) if i not in m]


def cross(a, b, d):
    count = 0
    pair = (a, b)
    for i in d:
        side = 1
        while i in pair[side]:
            i = pair[side][i]
            side ^= 1
        count += side
    return count


def splits(w, ports):
    for k in range(len(ports) + 1):
        linear = list(w)
        for i in ports[k:]:
            linear[i] = 1
        yield tuple(linear)


def recover(v, cut, inner, p, q):
    """Reconstruct the rotated lower input using only the output data."""
    word = tuple(v[:cut]) + inner + tuple(v[cut:])
    match, free = mates(word)
    assert not free and len(match) == len(word)
    right = cut + len(inner)
    # Increasing left endpoint gives outermost pairs first.
    spans = [(i, match[i] - len(inner)) for i in range(cut) if match[i] >= right]
    assert len(spans) == p + q
    result = list(v)
    for i, j in spans[:q]:
        result[i], result[j] = -1, 1
    for i, j in spans[q:]:
        result[i] = result[j] = -1
    for i in range(cut, right):
        j = match[i]
        if j < cut:
            result[j] = -1
        elif j >= right:
            result[j - len(inner)] = -1
    return tuple(result)


def outside(w, left, right):
    m, d = circle(w)
    p = (len(d) - left - right) // 2
    assert p >= 1 and len(d) == 2 * p + left + right
    cut = d[p + left - 1] + 1
    # Non-defect arcs straddling this cut are precisely arcs about
    # the outer seam. Their orientation must be reversed.
    q = 0
    v = list(w)
    target = {}
    for i, j in m.items():
        target[i] = j
        if i < j and j >= cut > i:
            q += 1
            assert v[i] == -1 and v[j] == 1
            v[i], v[j] = 1, -1
    for i in d[: p + left]:
        v[i] = 1
    for i, j in zip(d[:p], reversed(d[-p:])):
        target[i], target[j] = j, i
    # Erase the internal Dyck factors of the old lower interval.
    # In the odd model the missing site is skipped from the outset.
    inner = (-1,) * left + (1,) * right
    word = tuple(v[:cut]) + inner + tuple(v[cut:])
    actual, free = mates(word)
    assert not free and len(actual) == len(word)

    def shift(i):
        return i if i < cut else i + len(inner)

    for i, j in target.items():
        assert actual[shift(i)] == shift(j)
    for i in d[p : len(d) - p]:
        assert cut <= actual[shift(i)] < cut + len(inner)
    for half, old in (([-x for x in reversed(v[:cut])], left), (v[cut:], right)):
        assert len(mates(half)[1]) == old + p + q
        assert sum(half) == -(old + p + q)
    assert recover(v, cut, inner, p, q) == w
    return (cut, tuple(v), q)


def check(n):
    tests = shifts = 0
    seen = set()
    bridges = Counter()
    for w in product((-1, 1), repeat=n):
        if sum(w) >= 0:
            continue
        m, d = circle(w)
        s = len(d)
        assert s == -sum(w)
        q = sum(1 for i in m if w[i] == 1 and m[i] < i)
        linear, _ = mates(w)
        assert q == (len(m) - len(linear)) // 2
        bridges[s, q] += 1
        if d[0] == 0:
            shifts += 1
            for k, a in enumerate(splits(w, d)):
                actual, closings = mates(a)
                assert (actual, closings) == (m, d[:k])
                assert tuple(a[i] if i in actual else -1 for i in range(n)) == w
        for r0 in range(s % 2, s, 2):
            for left in range(r0 + 1):
                right = r0 - left
                cut, v, reversed_arcs = outside(w, left, right)
                assert q == reversed_arcs
                key = left, right, s, cut, v, q
                assert key not in seen
                seen.add(key)
                tests += 1
    for s in range(n % 2 or 2, n + 1, 2):
        tail = 0
        for a in range((n - s) // 2, -1, -1):
            tail += bridges[s, a]
            assert tail == comb(n, (n - s) // 2 - a)
    assert shifts == sum(
        s * comb(n, (n - s) // 2) // n for s in range(1, n + 1) if (n - s) % 2 == 0
    )
    print(f"n={n}: {shifts} rooted upper diagrams, {tests} lower insertions")


def check_exits(n):
    """Test (12) in PARITY_PROOF.md without completing the infinite tails.

    Follow every departure from I until it returns or reaches a free upper
    site. Last exits of infinite tails must be in the latter group.
    Test each pair of unmatched counts with an extra internal Dyck pair.
    """
    examples = 0
    words = [w for w in product((-1, 1), repeat=n) if sum(w) < 0]
    uppers = []
    for w in words:
        edges, ports = circle(w)
        if ports[0] == 0:
            uppers.extend((edges, a) for a in splits(w, ports))
    for w in words:
        base, ports = circle(w)
        r = len(ports)
        for r0 in range(n % 2, r, 2):
            for left in range(r0 + 1):
                right = r0 - left
                cut, v, q = outside(w, left, right)
                inner = (-1,) * left + (1, -1) + (1,) * right
                assert recover(v, cut, inner, (r - r0) // 2, q) == w
                # The missing lower site, if any, is the first site of I.
                width = len(inner) + n % 2
                window = range(cut, cut + width)
                positions = [i for i in range(n + width) if n % 2 == 0 or i != cut]
                lower, _ = mates(v[:cut] + inner + v[cut:])
                lower = {positions[i]: positions[j] for i, j in lower.items()}
                dyck = (1,) * (width // 2) + (-1,) * (width // 2)
                for original, a in uppers:
                    upper, _ = mates(a[:cut] + dyck + a[cut:])
                    assert all(upper[i] in window for i in window)
                    reached = set()
                    for start in window:
                        if start not in lower:
                            continue
                        i = lower[start]
                        while i not in window:
                            if i not in upper:
                                assert i not in reached
                                reached.add(i)
                                break
                            i = lower[upper[i]]
                    assert len(reached) <= cross(base, original, ports)
                    examples += 1
    print(f"n={n}: {examples} tests of access to the upper boundary")


def census(n):
    diagrams = [circle(w) for w in product((-1, 1), repeat=n) if sum(w) < 0]
    table = Counter(cross(a, b, d) for a, d in diagrams for b, _ in diagrams)
    assert all(x % 2 == n % 2 for x in table)
    print(f"n={n}: M={n % 2} in {table[n % 2]} of {len(diagrams) ** 2} ordered pairs")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are enabled.")
    for n in range(1, 15):
        check(n)
        if n <= 10:
            census(n)
        if n <= 9:
            check_exits(n)
