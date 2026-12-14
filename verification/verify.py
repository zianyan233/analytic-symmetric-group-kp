#!/usr/bin/env python3
"""Exact finite checks for the analytic infinite KP candidate; Python 3.10+, stdlib only.

Usage: python3 verify.py
No filesystem writes, network access, external dependencies, floating-point
arithmetic, or randomized checks. These tests do not prove the limit theorem.
"""

from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations
from math import factorial


def check(ok, label):
    if not ok:
        raise AssertionError(label)


def mul(p, q):
    """Permutation product, p q applies q first."""
    return tuple(p[i] for i in q)


def inv(p):
    q = [0] * len(p)
    for i, j in enumerate(p):
        q[j] = i
    return tuple(q)


def support(p):
    return sum(1 << i for i, x in enumerate(p) if x != i)


def total_support(groups):
    out = 0
    for group in groups:
        out |= group
    return out


def bits(mask):
    while mask:
        one = mask & -mask
        yield one.bit_length() - 1
        mask ^= one


def deranged_supports(n):
    out = defaultdict(list)
    for p in permutations(range(n)):
        out[support(p)].append(p)
    return out


def last_multiplicity_budget(masks):
    """Upper bound from the free images left at each last-touch step."""
    later = 0
    out = 1
    for mask in reversed(masks):
        n_last = (mask & ~later).bit_count()
        out *= factorial(mask.bit_count() - n_last)
        later |= mask
    return out


def pair_count(left, right, invert=False):
    counter = Counter(mul(t, s) for s in left for t in right)
    return tuple((inv(g) if invert else g, w) for g, w in counter.items())


def verify_support():
    checked = nonzero = identity_words = transposition_pairs = 0
    for n in range(2, 8):
        full = (1 << n) - 1
        ident = tuple(range(n))
        words = deranged_supports(n)
        trans = [g for s, values in words.items() if s.bit_count() == 2
                 for g in values]
        transposition_pairs += len(trans) ** 2
        fibres = dict(pair_count(trans, trans))
        check(fibres[ident] == len(trans), "transposition identity fibre")
        check(all(g == ident or v <= 3 for g, v in fibres.items()), "transposition fibre")
        if n == 7:
            continue
        for m in range(2, min(n, 4) + 1):
            same_size = [s for s in sorted(words) if s.bit_count() == m]
            pairs = [(s, t, dict(pair_count(words[s], words[t])),
                      pair_count(words[s], words[t], invert=True))
                     for s in same_size for t in same_size]
            for s, t, counts, _ in pairs:
                for u, v, _, inverse_counts in pairs:
                    if s | t | u | v != full:
                        continue
                    masks = s, t, u, v
                    exact = sum(counts.get(g, 0) * k for g, k in inverse_counts)
                    if any(sum(bool(mask & (1 << i)) for mask in masks) == 1
                           for i in range(n)):
                        check(exact == 0, ("one occurrence", n, masks))
                    check(exact <= last_multiplicity_budget(masks),
                          ("factorial budget", n, masks, exact))
                    checked += 1
                    nonzero += bool(exact)
                    identity_words += exact
    check((checked, nonzero, identity_words, transposition_pairs)
          == (174151, 22239, 336400, 812), "support/multiplicity regression")
    return dict(support_quadruples=checked, with_identity_words=nonzero,
                identity_words=identity_words, transposition_pairs=transposition_pairs)


# Gaussian rational arithmetic for non-self-adjoint moment test cases.
ZERO = (F(0), F(0))


def plus(x, y):
    return x[0] + y[0], x[1] + y[1]


def times(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def star(x):
    return x[0], -x[1]


def abs_sq(x):
    return x[0] ** 2 + x[1] ** 2


def ga_prod(a, b):
    out = {}
    for p, x in a.items():
        for q, y in b.items():
            pq = mul(p, q)
            out[pq] = plus(out.get(pq, ZERO), times(x, y))
    return out


def star_ga(a):
    return {inv(g): star(x) for g, x in a.items()}


def cycle_lengths(p, s):
    ans = []
    while s:
        i = (s & -s).bit_length() - 1
        j, c = i, 0
        while True:
            check(bool(s & (1 << j)), ("cycle left declared support", p, i))
            s ^= 1 << j
            c += 1
            j = p[j]
            if j == i:
                break
        ans.append(c)
    return ans


def weights(n, salt):
    return [(F((i + 2) * (-1) ** i, 3 + i + salt), F(i - salt, 7 + i))
            for i in range(n)]


def verify_moments():
    trans_tests = block_tests = 0
    for n in range(2, 7):
        ident = tuple(range(n))
        words = deranged_supports(n)
        for seed in range(4):
            w = weights(n, seed)
            q = {}
            for i, j in combinations(range(n), 2):
                g = list(ident)
                g[i], g[j] = g[j], g[i]
                q[tuple(g)] = times(w[i], w[j])
            q2 = ga_prod(star_ga(q), q)
            tr2 = sum(map(abs_sq, q.values()))
            tr4 = sum(map(abs_sq, q2.values()))
            check(q2[ident] == (tr2, F(0)), "trace orthogonality")
            if n <= 4:
                check(ga_prod(q2, q2)[ident] == (tr4, F(0)), "trace equals moment")
            check(tr4 <= 4 * tr2 ** 2, ("transposition fourth moment", n, seed))
            trans_tests += 1
            if n > 5:
                continue
            # Rational signed weights and power sums; include the original
            # prefix fixed-point multiplier (no numerical exponentials).
            a = [F((-1) ** i * (i + 2), 5 + i + seed) for i in range(n)]
            p = [F(0)] + [F(seed - 2*k + 3, k + 4) for k in range(1, n+1)]
            for m in range(2, n+1):
                domain = [s for s in sorted(words) if s.bit_count() == m]
                values, per_support = {}, {}
                for s in domain:
                    first = F(1)
                    for i in range(n):
                        first *= a[i] if s & (1 << i) else 1 + p[1]*a[i]
                    per_support[s] = F(0)
                    for g in words[s]:
                        c = first
                        for k in cycle_lengths(g, s):
                            c *= p[k]
                        values[g] = (c, F(0))
                        per_support[s] = max(per_support[s], abs(c))
                # Discarding phases and then replacing the count in each
                # nonzero support fibre by the factorial branching bound.
                majorant = F(0)
                for s in domain:
                    for t in domain:
                        for u in domain:
                            for v in domain:
                                masks = s, t, u, v
                                union = total_support(masks)
                                if any(sum(bool(r & (1 << i)) for r in masks) < 2
                                       for i in bits(union)):
                                    continue
                                cap = F(last_multiplicity_budget(masks))
                                for r in masks:
                                    cap *= per_support[r]
                                majorant += cap
                x2 = ga_prod(star_ga(values), values)
                tr4 = sum(map(abs_sq, x2.values()))
                check(tr4 <= majorant, ("general fourth moment", n, m, seed))
                block_tests += 1
    check((trans_tests, block_tests) == (20, 40), "moment regression")
    return dict(transposition_moments=trans_tests, general_fourth_moments=block_tests)


def determinant(mat):
    """Independent rational row-reduction; no presumption of nonzero pivots."""
    a = [row.copy() for row in mat]
    n = len(a)
    ans = F(1)
    for j in range(n):
        p = next((i for i in range(j, n) if a[i][j]), None)
        if p is None:
            return F(0)
        if p != j:
            a[p], a[j] = a[j], a[p]
            ans = -ans
        pivot = a[j][j]
        ans *= pivot
        for i in range(j+1, n):
            if not a[i][j]:
                continue
            scale = a[i][j] / pivot
            for k in range(j+1, n):
                a[i][k] -= scale * a[j][k]
            a[i][j] = F(0)
    return ans


def fact_mon(u, n):
    return F(0) if n < 0 else u ** n / factorial(n)


def whook(u, a, b):
    return F((-1) ** b) * u ** (a+b+1) / ((a+b+1) * factorial(a) * factorial(b))


def verify_wronskian():
    tests = hooks = jets = 0
    for d in range(1, 6):
        # The hook matrix is rectangular with more positive powers than
        # negative modes, so the finite test covers actual extra columns.
        width = d + 2
        for seed in range(3):
            H = [[F((a*a+2*a*b+3*b*b+a+11*b+7*seed*(a+1)*(b+1))%17-8,
                    1+(a+b+seed)%5)
                  for b in range(d+1)] for a in range(width)]
            # Polynomial terms in the divided-powers basis, not already
            # differentiated. New largest negative mode is column d.
            def poly_data(j, dim):
                return {j: F(1), **{dim+a: H[a][dim-1-j] for a in range(width)}}
            for j in range(d):
                f = poly_data(j, d)
                G = poly_data(j+1, d+1)
                check({i+1: c for i, c in f.items()} == G, ("integral flag", d, j))
                jets += 1
            for numerator in range(-4, 5):
                u = F(numerator, 2)
                W = [[sum(c * fact_mon(u, k-i)
                          for k, c in poly_data(j, d).items())
                      for j in range(d)] for i in range(d)]
                for a in range(width):
                    for b in range(d):
                        h = sum((-1) ** i * fact_mon(u, i) * fact_mon(u, a+b-i+1)
                                for i in range(b+1))
                        check(h == whook(u, a, b), ("hook sign", a, b, u))
                        hooks += 1
                M = [[F(i == j)+sum(whook(u, a, i)*H[a][j] for a in range(width))
                      for j in range(d)] for i in range(d)]
                check(determinant(W) == determinant(M), ("Wronskian compression", d, seed, u))
                tests += 1
    check((tests, hooks, jets) == (135, 2295, 45), "Wronskian regression")
    return dict(wronskians=tests, hook_values=hooks, integrated_polynomials=jets)


if __name__ == "__main__":
    print(verify_support())
    print(verify_moments())
    print(verify_wronskian())
    print("Exact finite checks passed; no assertion about the analytic limit from tests alone.")
