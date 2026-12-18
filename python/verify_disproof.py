"""
Exact verification of the combinatorial core of the disproof of the CKST two-matching
conjecture (golden highway {3,5} -> {2,3}).

Everything is exact: rotation orbits are computed in Q(phi) with integer sign tests,
and the contraction is checked for EVERY pair of perfect matchings (crossing or not) of
the leftover index set on finite windows. No floating point, no Monte Carlo.

Setting: phi = (1+sqrt5)/2, alpha = 1/phi, u, v in [0,1), delta = v - u.
  C^+ = {n : u + n alpha in [-phi^-4/2, phi^-3 + phi^-4/2)}   (length phi^-2, gaps {2,3})
  C^- = {n : v + n alpha in [0, phi^-3)}                        (gaps {3,5})
For |delta| < phi^-4/2:  C^- subset C^+.

Checks
  A. Return times, inclusion C^- in C^+ and gap splitting (3 -> 3, 5 -> 2+3 or 3+2), exact.
     Plus sharpness: inclusion fails for some delta just outside (-phi^-4/2, phi^-4/2).
  B. Exact contraction: for windows of m consecutive gaps of C^- and ALL pairs (M+, M-) of
     perfect matchings of the m leftover indices, the graph F^+ U F^- restricted to the
     window is: one highway path + 2-cycles + components in bijection with the components of
     M^+ U M^- on {0..m-1}, each index k replaced by a chain with 1 or 3 vertices.
"""

from __future__ import annotations

import itertools
import sys
import time
from fractions import Fraction
from math import isqrt


class QPhi:
    """p + q*phi with p, q rational; exact sign via integer comparison."""

    __slots__ = ("p", "q")

    def __init__(self, p, q=0):
        self.p = Fraction(p)
        self.q = Fraction(q)

    def __add__(self, o):
        o = o if isinstance(o, QPhi) else QPhi(o)
        return QPhi(self.p + o.p, self.q + o.q)

    def __sub__(self, o):
        o = o if isinstance(o, QPhi) else QPhi(o)
        return QPhi(self.p - o.p, self.q - o.q)

    def __neg__(self):
        return QPhi(-self.p, -self.q)

    def scale(self, k):
        k = Fraction(k)
        return QPhi(self.p * k, self.q * k)

    def sign(self):
        A = self.p + self.q / 2  # p + q*phi = A + B*sqrt5
        B = self.q / 2
        sA = (A > 0) - (A < 0)
        sB = (B > 0) - (B < 0)
        if sB == 0:
            return sA
        if sA == 0 or sA == sB:
            return sB
        return sA if A * A > 5 * B * B else sB

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __le__(self, o):
        return (self - o).sign() <= 0


ONE, ZERO = QPhi(1), QPhi(0)


def phi_neg(n):
    """phi^-n = (-1)^n (F_{n+1} - F_n phi)."""
    F = [0, 1]
    while len(F) < n + 3:
        F.append(F[-1] + F[-2])
    s = 1 if n % 2 == 0 else -1
    return QPhi(s * F[n + 1], -s * F[n])


P2, P3, P4 = phi_neg(2), phi_neg(3), phi_neg(4)
H4 = P4.scale(Fraction(1, 2))  # phi^-4 / 2


def frac_orbit(u: Fraction, n: int) -> QPhi:
    """Exact frac(u + n alpha), alpha = phi - 1 (differs from u + n phi - floor(n phi) by an integer)."""
    fl = (n + isqrt(5 * n * n)) // 2 if n > 0 else 0
    x = QPhi(u - fl, n)
    return x - ONE if ONE <= x else x


def in_mod1(x: QPhi, lo: QPhi, hi: QPhi) -> bool:
    if lo.sign() >= 0:
        return lo <= x < hi
    return (lo + ONE) <= x or x < hi


def sets(u: Fraction, delta: Fraction, W: int):
    v = (u + delta) % 1
    Cp = [n for n in range(W) if in_mod1(frac_orbit(u, n), -H4, P3 + H4)]
    Cm = [n for n in range(W) if in_mod1(frac_orbit(v, n), ZERO, P3)]
    return Cp, Cm


# ----------------------------------------------------------------------------
# Check A
# ----------------------------------------------------------------------------

U_LIST = [
    Fraction(1234567, 10**7),
    Fraction(31415926, 10**8),
    Fraction(7, 9),
    Fraction(1, 2),
    Fraction(0),
]
# phi^-4 / 2 = 0.07294...; choose rationals strictly inside
D_LIST = [
    Fraction(-729, 10**4),
    Fraction(-1, 20),
    Fraction(-1, 1000),
    Fraction(0),
    Fraction(1, 1000),
    Fraction(1, 20),
    Fraction(729, 10**4),
]


def check_A():
    W = 4000
    for d in D_LIST:
        assert (QPhi(d) - H4).sign() < 0 and (QPhi(d) + H4).sign() > 0
    n5 = {"23": 0, "32": 0}
    n3 = 0
    for u in U_LIST:
        for d in D_LIST:
            Cp, Cm = sets(u, d, W)
            assert {b - a for a, b in itertools.pairwise(Cp)} == {2, 3}
            assert {b - a for a, b in itertools.pairwise(Cm)} == {3, 5}
            sCp = set(Cp)
            assert all(c in sCp for c in Cm)
            for a, b in itertools.pairwise(Cm):
                inner = [x - a for x in range(a + 1, b) if x in sCp]
                if b - a == 3:
                    assert inner == []
                    n3 += 1
                else:
                    assert inner in ([2], [3])
                    n5["23" if inner == [2] else "32"] += 1
    # Sharpness: just outside the admissible range, inclusion fails for some u
    W2 = 2000
    fails = 0
    for d in [Fraction(74, 1000), Fraction(-74, 1000), Fraction(1, 10)]:
        assert (QPhi(abs(d)) - H4).sign() > 0
        for u in U_LIST:
            Cp, Cm = sets(u, d, W2)
            if not set(Cm) <= set(Cp):
                fails += 1
    assert fails > 0
    print(
        f"[Check A] PASS: {len(U_LIST) * len(D_LIST)} exact (u, delta) configs (|delta| < phi^-4/2), W={W}: "
        f"C+ gaps {{2,3}}, C- gaps {{3,5}}, C- in C+; {n3} 3-gaps unsplit, 5-gaps split 2+3: {n5['23']}, "
        f"3+2: {n5['32']}; inclusion fails in {fails}/15 configs with |delta| > phi^-4/2"
    )


# ----------------------------------------------------------------------------
# Check B
# ----------------------------------------------------------------------------


def perfect_matchings(idx):
    if not idx:
        yield []
        return
    a = idx[0]
    for i in range(1, len(idx)):
        rest = idx[1:i] + idx[i + 1 :]
        for m in perfect_matchings(rest):
            yield [(a, idx[i])] + m


def components(vertices, adj):
    """adj: vertex -> list of neighbours (inside window). Returns list of (set, is_cycle)."""
    seen = set()
    out = []
    for s in vertices:
        if s in seen:
            continue
        comp = {s}
        stack = [s]
        seen.add(s)
        while stack:
            x = stack.pop()
            for y in adj[x]:
                if y not in seen:
                    seen.add(y)
                    comp.add(y)
                    stack.append(y)
        # degree-2 everywhere (counting multi-edges) <=> closed cycle
        is_cycle = all(len(adj[x]) == 2 for x in comp)
        out.append((comp, is_cycle))
    return out


def check_B():
    W = 600
    total_pairs = 0
    total_windows = 0
    for u in U_LIST[:3]:
        for d in [Fraction(-1, 20), Fraction(0), Fraction(729, 10**4)]:
            Cp, Cm = sets(u, d, W)
            sCp = set(Cp)
            for start in (3, 17, 40):
                for m in (4, 6, 8):
                    total_windows += 1
                    c = Cm[start : start + m + 1]  # gaps k = 0..m-1 : [c_k, c_{k+1})
                    lo, hi = c[0], c[m]
                    V = list(range(lo, hi))
                    # base edges (u-part of F+, v-part of F-) inside the window
                    Fp, Fm = {}, {}
                    Op, Om, chain = [], [], []
                    for k in range(m):
                        a, b = c[k], c[k + 1]
                        # F^- : highway edge (a+1, b) -- b may be outside window (open end)
                        Fm[a + 1] = b
                        # F^- interior pairs and leftover
                        x = a + 2
                        while x + 1 < b:
                            Fm[x], Fm[x + 1] = x + 1, x
                            x += 2
                        assert x == b - 1
                        om = x
                        # F^+ : C+ points in [a, b)
                        pts = [y for y in range(a, b) if y in sCp] + [b]
                        opk = None
                        for p, q in itertools.pairwise(pts):
                            Fp[p], Fp[p + 1] = p + 1, p
                            if q - p == 3:
                                assert opk is None
                                opk = p + 2
                            else:
                                assert q - p == 2
                        assert opk is not None
                        Op.append(opk)
                        Om.append(om)
                        chain.append(om - opk)
                        assert om - opk in (0, 2)
                    # the F^- edge entering c_0 comes from outside: c_0 is an open highway end
                    for M_plus in perfect_matchings(list(range(m))):
                        for M_minus in perfect_matchings(list(range(m))):
                            total_pairs += 1
                            fp = dict(Fp)
                            fm = dict(Fm)
                            for i, j in M_plus:
                                fp[Op[i]], fp[Op[j]] = Op[j], Op[i]
                            for i, j in M_minus:
                                fm[Om[i]], fm[Om[j]] = Om[j], Om[i]
                            # sanity: perfect matchings on the window (except highway ends)
                            adj = {x: [] for x in V}
                            for x in V:
                                for mate in (fp.get(x), fm.get(x)):
                                    if mate is not None and lo <= mate < hi:
                                        adj[x].append(mate)
                            hw = {c[k] for k in range(m)} | {c[k] + 1 for k in range(m)}
                            comps = components(V, adj)
                            hw_comps = [cc for cc in comps if cc[0] & hw]
                            assert (
                                len(hw_comps) == 1 and hw_comps[0][0] == hw and not hw_comps[0][1]
                            )
                            rest = [cc for cc in comps if not (cc[0] & hw)]
                            assert all(is_cyc for _, is_cyc in rest)
                            two_cycles = [
                                cc
                                for cc in rest
                                if len(cc[0]) == 2 and not (cc[0] & (set(Op) | set(Om)))
                            ]
                            big = [cc for cc in rest if cc[0] & (set(Op) | set(Om))]
                            assert len(two_cycles) + len(big) == len(rest)
                            # contracted graph on {0..m-1}
                            cadj = {k: [] for k in range(m)}
                            for i, j in M_plus + M_minus:
                                cadj[i].append(j)
                                cadj[j].append(i)
                            ccomps = components(list(range(m)), cadj)
                            assert len(ccomps) == len(big)
                            # bijection with exact sizes: each index contributes chain+1 vertices
                            idx_of = {}
                            for k in range(m):
                                for y in range(Op[k], Om[k] + 1):
                                    idx_of[y] = k
                            for comp, _ in big:
                                ks = {idx_of[y] for y in comp if y in idx_of}
                                match = [cc for cc, _ in ccomps if cc == ks]
                                assert len(match) == 1
                                assert len(comp) == sum(chain[k] + 1 for k in ks)
    print(
        f"[Check B] PASS: {total_windows} windows (m = 4, 6, 8 gaps), {total_pairs} pairs (M+, M-) of perfect "
        f"matchings: union = one highway path + 2-cycles + exact copy of M+ U M- with chains of 1 or 3 vertices"
    )


def main():
    t0 = time.perf_counter()
    check_A()
    check_B()
    print(
        f"ALL CHECKS PASSED in {time.perf_counter() - t0:.2f}s (exact arithmetic, exhaustive, zero Monte Carlo)"
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
