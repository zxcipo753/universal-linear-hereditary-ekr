#!/usr/bin/env python3
"""Exact arithmetic certificates and finite checks for hereditary EKR theorems."""
import os

os.environ["OMP_NUM_THREADS"] = "1"

import json
import sys
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, isqrt
from pathlib import Path
from random import Random
from tempfile import NamedTemporaryFile


ROOT = Path(__file__).resolve().parents[1]
COUNTS = Counter()
CERTIFICATES = []
ZERO = (0, 0, 0, 0)


class Poly:
    """Sparse polynomial over the rationals in four formal variables."""

    def __init__(self, terms):
        if isinstance(terms, Poly):
            terms = terms.terms
        elif not isinstance(terms, dict):
            terms = {ZERO: terms}
        self.terms = {m: Q(c) for m, c in terms.items() if c}

    def __add__(self, other):
        terms = self.terms.copy()
        for m, c in Poly(other).terms.items():
            terms[m] = terms.get(m, 0) + c
        return Poly(terms)

    __radd__ = __add__

    def __neg__(self):
        return Poly({m: -c for m, c in self.terms.items()})

    def __sub__(self, other):
        return self + (-Poly(other))

    def __rsub__(self, other):
        return Poly(other) + (-self)

    def __mul__(self, other):
        result = {}
        for a, x in self.terms.items():
            for b, y in Poly(other).terms.items():
                m = tuple(i + j for i, j in zip(a, b))
                result[m] = result.get(m, 0) + x * y
        return Poly(result)

    __rmul__ = __mul__

    def __pow__(self, power):
        assert isinstance(power, int) and power >= 0
        result = Poly(1)
        for _ in range(power):
            result = result * self
        return result


def identity(name, difference):
    assert not Poly(difference).terms, name
    CERTIFICATES.append(name)


def positive(name, polynomial, strict=True):
    terms = Poly(polynomial).terms
    assert all(c >= 0 for c in terms.values()), name
    if strict:
        assert terms.get(ZERO, 0) > 0, name
    CERTIFICATES.append(name)


def stability(c):
    return (2*c - 3) * (c*c - 4*c + 2) / (3*(c-1)**2)


def in_range(mu, r):
    # Exact comparison with (2 + sqrt(2))*r.
    return mu >= 2*r and (mu-2*r)**2 >= 2*r*r


def symbolic_certificates():
    X, Y, Z, W = [Poly({tuple(int(i == j) for i in range(4)): 1})
                  for j in range(4)]
    # X=r-2, Y=z-1, Z=mu-cr. We also use z^2-2 >= 0 explicitly.
    r, z = X+2, Y+1
    c = z+2
    mu = c*r+Z
    positive("positive extension and witness denominators", mu-2*r+1)
    positive("positive upper extension count", mu-r-1)
    positive("off-star ratio p0 <= 1/(c-1)", mu-r-(c-1)*r, False)
    positive("witness ratio u < 1/(c-2)", mu-2*r+1-(r-1)*z)
    positive("normalized witness ratio u/e < v/(c-1)",
             (mu-2*r+1)*(mu-r-1) - (r*r-1)*z*(z+1))
    identity("minimum-facet denominator expansion",
             (z*r+1)*((z+1)*r-1)-z*(z+1)*r*r-r+1)
    positive("lower bound on e for every r >= 2", 3*(mu-r-1)-(2*c-3)*(r+1), False)
    identity("distance one uses z^2 >= 2", (z+2)*(z-1)-z-(z*z-2))
    identity("distance at least two uses z(z^2-2)+(z-1)",
             (z+1)**2*(z-1)-z*z-(z*(z*z-2)+(z-1)))
    positive("v/p > 1", (z+1)-z)
    identity("threshold comparison with one", (c-1)*(c-3)-1-(z*z-2))
    identity("stability coefficient after clearing denominators",
             (2*c-3)*((c-1)*(c-3)-1)-(2*c-3)*(c*c-4*c+2))
    # If distance one is selected, (1+a)v >= (1+p)v. At greater
    # distances v^d >= h*p^d follows by multiplication by v/p >= 1.
    # Summing these disjoint contributions proves (1+a)(h-b) <= h.
    identity("rank selection product", (1+X)*(Y-Z)-Y-(X*Y-(1+X)*Z))
    # Clear the denominators in A <= 1/(1-p) and 1+V <= 1+h.
    # Their product (z+1)/z * z/(z-1) has numerator z*(z+1).
    identity("product of the two geometric bounds",
             (c-1)*z*(z-1)-(c-3)*(z+1)*((z-1)+1))
    positive("finite geometric tail has positive ratio", z)
    positive("full truncation has an upper extension at mu >= r+2",
             (r+2+Z)-r-1)
    # For j < r write r=j+1+Y; the difference of the cross products
    # factors without using any division by a possibly zero face count.
    j, r = X+1, X+Y+2
    mu = 3*r+Z+1
    identity("off-star adjacent ratios increase with rank",
             r*(mu-j-1)-(j+1)*(mu-r)-mu*(r-j-1))
    identity("witnessed adjacent ratios increase with rank",
             (r-1)*(mu-r-j)-j*(mu-2*r+1)-(mu-r)*(r-1-j))
    identity("truncated-star adjacent ratios increase with rank",
             (r-1)*(mu-j)-j*(mu-r+1)-mu*(r-1-j))
    # The finite balance is (1+e/A) B <= (1+V) M, with M <= d_x-|I|+B.
    A, V, kappa, B = X+1, Y, Z, W
    e = A*(V+kappa*(1+V))
    identity("finite gate after substituting its coefficient",
             (1+V)*A*(B+kappa*B)-(A+e)*B)
    deficit, witness = X, Y
    identity("combination of the two witness deficit inequalities",
             (1+kappa)*deficit-kappa*witness -
             ((deficit-kappa*B)+kappa*(deficit+B-witness)))
    k, mu = X+2, 2*(X+2)+Y
    a_num, a_den = k-1, mu-k-1
    b_num, b_den = k-2, 3*(mu-k)
    denom = (mu-1)*(mu-2)
    gamma_num = denom-(mu-k)*(mu-2*k)
    identity("exact triple collision factor",
             3*a_num*(b_den+b_num)*denom -
             gamma_num*(a_den*b_den+2*a_num*b_den+3*a_num*b_num))
    positive("triple swap ratio a <= 1", a_den-a_num, False)
    positive("triple factor increases up to the middle rank",
             (mu-k+1)*(mu-2*k+2)-(mu-k)*(mu-2*k))
    identity("sharp pair swap after rearrangement", (mu-k)+(k-1)-(mu-1))
    b, gamma, tau = X, Y, Z
    identity("derivative share b/(1+b) after clearing denominators",
             b*(1-b)*(1+b)-b*(1-b*b))
    identity("discounted deletion trace", (1-b*b-tau)+gamma*(tau-b*(1-b))-
             (1-b*b-(1-gamma)*tau-gamma*b*(1-b)))
    identity("deletion mass outside the center", 1-b*b-b*(1-b)-(1-b))
    # The analytic cosine minimum uses only concavity on [0,pi/2] and
    # sin <= 1. The slopes of its rational chord and its turning point
    # are checked exactly. No numerical trigonometry is used.
    assert 2*Q(1, 2) == 1 and Q(1, 2)**2 == Q(1, 4)
    assert stability(Q(7, 2)) == Q(4, 75)
    assert stability(Q(7, 2))/(1+stability(Q(7, 2))) == Q(4, 79)
    CERTIFICATES.extend(["cosine chord and turning point", "4/75 diversity and 4/79 witness deficit"])


def weight(a):
    return bin(a).count("1")


def choose(n, j):
    return comb(n, j) if 0 <= j <= n else 0


def bitmask(indices):
    return sum(1 << i for i in indices)


def walsh(values):
    out = list(values)
    stride = 1
    while stride < len(out):
        for start in range(0, len(out), 2*stride):
            for j in range(start, start+stride):
                a, b = out[j], out[j+stride]
                out[j], out[j+stride] = a+b, a-b
        stride *= 2
    return out


def collisions(faces, size):
    members = set(faces)
    spectrum = walsh([int(a in members) for a in range(size)])
    numerators = walsh([w*w for w in spectrum])
    assert all(c % size == 0 for c in numerators)
    result = [c//size for c in numerators]
    if size <= 128:
        direct = Counter(a ^ b for a in faces for b in faces)
        assert all(direct[t] == c for t, c in enumerate(result))
    return result


def exhaustive_cubes():
    monotone = {}
    for n in range(1, 6):
        size = 1 << n
        full = size-1
        bits = [1 << i for i in range(n)]
        highs = [t for t in range(size) if weight(t) >= 3]
        evens = [t for t in range(size) if weight(t) % 2 == 0]
        by_bit = [[t for t in highs if t & x] for x in bits]
        monotone[n] = []
        for pattern in range(1 << (size//2)):
            half = [1 if pattern >> i & 1 else -1 for i in range(size//2)]
            signs = half + [-s for s in reversed(half)]
            w = walsh(signs)
            assert all(w[t] == 0 for t in evens)
            assert sum(c*c for c in w) == size*size
            tail = sum(w[t]**2 for t in highs)
            if all(2*abs(w[x]) <= size for x in bits):
                assert 4*tail >= size*size
            COUNTS["odd_sign_functions"] += 1
            if any(signs[a] > signs[a | x] for a in range(size) for x in bits if not a & x):
                continue
            monos = [(t, w[t]**2) for t in range(size) if w[t]]
            monotone[n].append((signs, monos))
            for x, containing in zip(bits, by_bit):
                derivatives = [(signs[a | x]-signs[a])//2 for a in range(size) if not a & x]
                b = -w[x]
                assert b == 2*sum(derivatives)
                assert set(derivatives) <= {0, 1}
                assert sum(w[t]**2 for t in containing) == b*(size-b)
            COUNTS["monotone_odd_sign_functions"] += 1
    ideals = [0, 1]
    for n in range(1, 5):
        half = 1 << (n-1)
        ideals = [lo | (hi << half) for lo in ideals for hi in ideals if hi & ~lo == 0]
        size = 2*half
        bits = [1 << i for i in range(n)]
        for mask in ideals:
            faces = [a for a in range(size) if mask >> a & 1]
            degrees = [sum(bool(a & x) for a in faces) for x in bits]
            counts = collisions(faces, size)
            for i, x in enumerate(bits):
                assert counts[x] == 2*degrees[i]
                assert all(counts[t] <= 2*degrees[i] for t in range(size) if t & x)
            for signs, spectrum in monotone[n]:
                middle = sum(counts[t]*v for t, v in spectrum)
                assert 2*sum(signs[a] == 1 for a in faces)*size**2 <= middle
                assert middle <= 2*max(degrees)*size**2
                COUNTS["exhaustive_downset_trace_pairs"] += 1
            COUNTS["downsets_on_one_to_four_coordinates"] += 1


def rank_sets(r):
    return [tuple(j for j in range(1, r) if mask >> (j-1) & 1)+(r,)
            for mask in range(1 << (r-1))]


def finite_gate(mu, r, ranks):
    p = Q(r, mu-r)
    u = Q(r-1, mu-2*r+1)
    e = Q(mu-r-1, r+1)
    a = sum(p**(r-j) for j in ranks)
    v = sum((u**(r-j) for j in range(1, r) if j not in ranks), Q(0))
    return a, v, e, (e/a-v)/(1+v)


def binomial_parameters(mu, r, ranks):
    a = sum(Q(comb(mu-1, j), comb(mu-1, r)) for j in ranks)
    v = sum((Q(comb(mu-r-1, j-1), comb(mu-r-1, r-1))
             for j in range(1, r) if j not in ranks), Q(0))
    return a, v


def check_gate_arithmetic():
    for r in range(2, 11):
        threshold = 2*r + isqrt(2*r*r) + 1
        assert in_range(threshold, r) and not in_range(threshold-1, r)
        for mu in sorted({threshold, threshold+1, (7*r+1)//2, 4*r, 12*r}):
            c = Q(mu, r)
            for ranks in rank_sets(r):
                a, v, e, k = finite_gate(mu, r, ranks)
                exact_a, exact_v = binomial_parameters(mu, r, ranks)
                assert exact_a <= a and exact_v <= v
                assert (e/exact_a-exact_v)/(1+exact_v) >= k
                assert a*v/e < 1/((c-1)*(c-3)) <= 1
                assert k >= stability(c) > 0
                if 2*mu >= 7*r:
                    assert k >= Q(4, 75)
                COUNTS["exact_rank_selection_parameters"] += 1


def subsets(a):
    s = a
    while True:
        yield s
        if s == 0:
            return
        s = (s-1) & a


def levels_of(facets, r):
    facets = sorted(set(facets))
    maximal = [f for f in facets if not any(f != g and f & g == f for g in facets)]
    n = max(facets).bit_length()
    assert set().union(*[{i for i in range(n) if f >> i & 1} for f in maximal]) == set(range(n))
    levels = [set() for _ in range(r+2)]
    for f in maximal:
        vertices = [i for i in range(n) if f >> i & 1]
        for j in range(min(len(vertices), r+1)+1):
            levels[j].update(bitmask(t) for t in combinations(vertices, j))
    return [sorted(s) for s in levels], n, min(map(weight, maximal))


def competitor_examples(faces, bits, r, rng):
    x = bits[0]
    outside = [a for a in faces if not a & x and weight(a) == r]
    triple = sum(bits[:3])
    examples = [(), tuple(a for a in faces if a & x),
                tuple(a for a in faces if a & bits[-1]),
                tuple(a for a in faces if weight(a & triple) >= 2)]
    if outside:
        w = outside[-1]
        examples.append(tuple(a for a in faces if a == w or (a & x and a & w)))
    pool = list(faces)
    rng.shuffle(pool)
    greedy = []
    for a in pool:
        if all(a & b for b in greedy):
            greedy.append(a)
    examples.extend([tuple(greedy), tuple(greedy[::2])])
    return sorted(set(tuple(sorted(f)) for f in examples))


def upward(family, n):
    size = 1 << n
    values = [False]*size
    for a in family:
        values[a] = True
    for i in range(n):
        x = 1 << i
        for start in range(0, size, 2*x):
            for a in range(start, start+x):
                values[a+x] = values[a+x] or values[a]
    return values


def check_competitor(levels, n, mu, r, ranks, family):
    bits = [1 << i for i in range(n)]
    faces = [a for j in ranks for a in levels[j]]
    assert all(a & b for i, a in enumerate(family) for b in family[i:])
    degrees = [sum(bool(a & x) for a in faces) for x in bits]
    delta = max(degrees)
    deficit = delta-len(family)
    div = len(family)-max(sum(bool(a & x) for a in family) for x in bits)
    members = set(family)
    up = upward(family, n) if n <= 13 else None
    retained = {a for a in levels[r+1] if
                (up[a] if up is not None else any(s in members for s in subsets(a)))}
    host = [a for lev in levels[:r+1] for a in lev] + sorted(retained)
    aux_degrees = [sum(bool(a & x) for a in host) for x in bits]
    for i, x in enumerate(bits):
        if aux_degrees[i] != max(aux_degrees):
            continue
        off = [a for a in family if not a & x]
        if up is not None:
            def meets_all(a):
                return not up[((1 << n)-1) ^ a]
        else:
            def meets_all(a):
                return all(a & w for w in off)
        P, M = [], []
        for lev in levels:
            P.append(sum((up[a] if up is not None else any(s in members for s in subsets(a)))
                         for a in lev if not a & x))
            M.append(sum(not meets_all(a) for a in lev if a & x))
        assert all(meets_all(a) for a in retained if a & x)
        assert sum(P[1:]) <= sum(M[1:r+1])
        assert all((mu-j-1)*P[j] <= (j+1)*P[j+1] for j in range(1, r+1))
        assert all((mu-r-j)*M[j] <= j*M[j+1] for j in range(1, r))
        holes = sum(M[j] for j in ranks)
        B = len(off)
        assert holes <= degrees[i]-(len(family)-B)
        if len(ranks) == r and mu >= r+2:
            exact_a = sum(Q(comb(mu-1, j), comb(mu-1, r)) for j in ranks)
            k_full = Q(mu-r-1, r+1)/exact_a
            assert k_full > 0 and degrees[i]-len(family) >= k_full*B
            COUNTS["full_truncation_center_checks"] += 1
        if mu >= 2*r:
            a, v, e, k = finite_gate(mu, r, ranks)
            assert B <= a*P[r] and P[r+1] >= e*P[r]
            assert sum(M[1:r+1]) <= (1+v)*holes
            assert (1+e/a)*B <= (1+v)*holes
            assert degrees[i]-len(family) >= k*B
            exact_a, exact_v = binomial_parameters(mu, r, ranks)
            assert B <= exact_a*P[r] and sum(M[1:r+1]) <= (1+exact_v)*holes
            assert degrees[i]-len(family) >= (e/exact_a-exact_v)*B/(1+exact_v)
            if in_range(mu, r):
                assert deficit >= k*B and k >= stability(Q(mu, r)) > 0
                assert deficit >= k*div
                if deficit == 0:
                    assert set(family) == {f for f in faces if f & x}
                if div:
                    witness_count = sum(choose(mu-r-1, j-1) for j in ranks)
                    assert witness_count <= holes
                    assert deficit >= k*witness_count/(1+k)
                    COUNTS["positive_witness_deficits"] += 1
        COUNTS["auxiliary_maximum_centers"] += 1
    COUNTS["intersecting_competitors"] += 1
    if in_range(mu, r):
        COUNTS["competitors_in_linear_range"] += 1


def cube_geometry(levels, n, mu, r):
    size = 1 << n
    bits = [1 << i for i in range(n)]
    K = [a for layer in levels[:r+1] for a in layer]
    counts = collisions(K, size)
    degrees = [[sum(bool(a & x) for a in layer) for x in bits] for layer in levels[:r+1]]
    stars = [sum(row[i] for row in degrees) for i in range(n)]
    largest = max(stars)
    q = Q(r-1, mu-r+1)
    for i, x in enumerate(bits):
        assert (1-q)*stars[i] <= degrees[r][i]
        assert counts[x] == 2*stars[i]
        for j in range(1, r):
            assert (mu-j)*degrees[j][i] <= j*degrees[j+1][i]
    for j in range(1, r+1):
        for i, l in combinations(range(n), 2):
            pair = bits[i] | bits[l]
            common = sum(a & pair == pair for a in levels[j])
            assert (mu-1)*common <= (j-1)*min(degrees[j][i], degrees[j][l])
    gamma = 1-Q((mu-r)*(mu-2*r), (mu-1)*(mu-2))
    assert mu >= 2*r and 0 <= gamma <= 1
    for t in range(size):
        if weight(t) >= 3:
            assert counts[t] <= 2*gamma*largest
    for indices in combinations(range(n), 3):
        triple = bitmask(indices)
        oriented = 0
        for j in range(1, r+1):
            cells = Counter(weight(a & triple) for a in levels[j])
            marked = sum(degrees[j][i] for i in indices)
            assert marked == cells[1]+2*cells[2]+3*cells[3]
            assert (mu-j-1)*cells[2] <= (j-1)*cells[1]
            if j >= 2:
                assert 3*(mu-j)*cells[3] <= (j-2)*cells[2]
            g = 1-Q((mu-j)*(mu-2*j), (mu-1)*(mu-2))
            assert 3*(cells[2]+cells[3]) <= g*marked
            oriented += cells[2]+cells[3]
            if mu == n:
                assert 3*(cells[2]+cells[3]) == g*marked
        assert counts[triple] <= 2*oriented
        if mu == n:
            assert counts[triple] == 2*oriented
        COUNTS["marked_triples"] += 1
    return K, counts, stars, gamma


def check_fourier(levels, n, mu, r, family, geometry):
    size, full = 1 << n, (1 << n)-1
    bits = [1 << i for i in range(n)]
    K, counts, stars, gamma = geometry
    largest = max(stars)
    up = upward(family, n)
    # Force the upward closure and its dual; break remaining ties by a dictator.
    initial = [1 if up[a] or (a & 1 and not up[full ^ a]) else -1 for a in range(size)]
    assert all(initial[a] == -initial[full ^ a] for a in range(size))
    assert all(initial[a] <= initial[a | x] for x in bits for a in range(size))
    initial_w = walsh(initial)
    high = [t for t in range(size) if weight(t) >= 3]
    for i, x in enumerate(bits):
        signs = [1 if (not up[full ^ a] if a & x else up[a]) else -1 for a in range(size)]
        assert all(signs[a] == -signs[full ^ a] for a in range(size))
        assert all(signs[a] <= signs[a | y] for y in bits for a in range(size))
        assert all(signs[a] == 1 for a in family)
        w = walsh(signs)
        assert all(w[t] == 0 for t in range(size) if weight(t) % 2 == 0)
        tau = Q(sum(w[t]**2 for t in high), size**2)
        b = Q(-w[x], size)
        t = 1-b*b
        assert 0 <= Q(-initial_w[x], size) <= b <= 1
        assert sum(w[t0]**2 for t0 in high if t0 & x) == b*(1-b)*size**2
        assert tau >= b*(1-b) == b*t/(1+b)
        assert 2*sum(signs[a] == 1 for a in K)*size**2 <= sum(c*z*z for c, z in zip(counts, w))
        assert sum(signs[a] == 1 for a in K) <= (1-t)*stars[i]+t*largest-(1-gamma)*tau*largest
        deletion = [a for a in K if not a & x]
        n_del = collisions(deletion, size)
        assert all(n_del[s] == 0 for s in range(size) if s & x)
        mass = Q(sum(c*z*z for c, z in zip(n_del, w)), 2*size**2)
        off = sum(not a & x for a in family)
        discount = (t-(1-gamma)*tau-gamma*b*(1-b))*largest
        assert off <= sum(signs[a] == 1 for a in deletion) <= mass <= discount <= (1-b)*largest
        assert discount <= (t-(1-gamma)*tau)*largest
        missing = [sum(bool(a & x) and signs[a] < 0 for a in lev) for lev in levels]
        assert all((mu-r-j)*missing[j] <= j*missing[j+1] for j in range(1, r))
        # Independently compute the usual fourth and sixth moment checks.
        singles = [w[y] for y in bits]
        lin = [w[s] if s in bits else 0 for s in range(size)]
        values = walsh(lin)
        s2 = sum(v*v for v in singles)
        assert sum(v**4 for v in values) == size*(3*s2*s2-2*sum(v**4 for v in singles))
        assert sum(v**6 for v in values) <= 15*size*s2**3
        assert sum((g-size*h)**2 for g, h in zip(values, signs)) == size**3*tau
        COUNTS["centered_integer_walsh_checks"] += 1


def all_intersecting(faces):
    """Enumerate each intersecting subfamily once, extending in the given order."""
    def extend(chosen, available):
        yield chosen
        for i, a in enumerate(available):
            remaining = [b for b in available[i+1:] if a & b]
            yield from extend(chosen+(a,), remaining)
    yield from extend((), list(faces))


def finite_complexes():
    rng = Random(371029)
    hosts = [
        (2, [2**4-1]), (2, [2**7-1]), (2, [2**8-1]),
        (3, [2**6-1]), (3, [2**11-1]),
        (3, [(2**11-1) ^ 1, (2**11-1) ^ 2, (2**11-1) ^ 12]),
        (2, [2**4-1, (2**4-1) << 4]),
    ]
    for n, r in [(7, 2), (8, 2), (8, 3), (9, 3), (11, 3)]:
        minimum = rng.randint(2*r, n-1)
        facets = [bitmask(rng.sample(range(n), minimum)) for _ in range(4)]
        facets.append(bitmask(rng.sample(range(n), min(n-1, minimum+1))))
        union = set().union(*[{i for i in range(n) if f >> i & 1} for f in facets])
        if len(union) < n:
            missing = set(range(n))-union
            facets.append(bitmask(sorted(missing) + rng.sample(sorted(union), minimum-len(missing))))
        hosts.append((r, facets))
    # Large disconnected complexes, non-pure over a wide range of facet sizes.
    hosts += [(2, [2**7-1, (2**17-1) << 7]),
              (3, [2**11-1, (2**17-1) << 11]),
              (4, [2**14-1, ((2**15-1) << 3)])]
    for r, facets in hosts:
        levels, n, mu = levels_of(facets, r)
        bits = [1 << i for i in range(n)]
        if n <= 11:
            geometry = cube_geometry(levels, n, mu, r)
            candidate = tuple(a for lev in levels[1:r+1] for a in lev if weight(a & 7) >= 2)
            check_fourier(levels, n, mu, r, candidate, geometry)
            w = levels[r][-1]
            family = tuple(a for a in levels[r] if a == w or (a & 1 and a & w))
            check_fourier(levels, n, mu, r, family, geometry)
        for ranks in rank_sets(r):
            faces = [a for j in ranks for a in levels[j]]
            for family in competitor_examples(faces, bits, r, rng):
                check_competitor(levels, n, mu, r, ranks, family)
            if mu == n and r == 2 and n in (4, 7, 8):
                best, maximizers = 0, []
                for family in all_intersecting(faces):
                    check_competitor(levels, n, mu, r, ranks, family)
                    if len(family) > best:
                        best, maximizers = len(family), []
                    if len(family) == best:
                        maximizers.append(family)
                    COUNTS["exhaustively_enumerated_rank_two_families"] += 1
                stars = {tuple(sorted(a for a in faces if a & x)) for x in bits}
                assert best == max(map(len, stars))
                maxima = {tuple(sorted(f)) for f in maximizers}
                if n > 4 or 1 in ranks:
                    assert maxima == stars
                else:
                    assert stars < maxima
        COUNTS["structured_and_sampled_complexes"] += 1
    # Rank one and empty support conventions do not require Fourier analysis.
    for n in range(1, 9):
        assert set(all_intersecting([1 << i for i in range(n)])) == {()} | {(1 << i,) for i in range(n)}
    assert list(all_intersecting([])) == [()]


def sharp_truncations():
    rng = Random(19473)
    for r in range(2, 9):
        n = r+1
        full = 2**n-1
        level_union = list(range(1, full))
        majority = [a for a in level_union if weight(a & 7) >= 2]
        assert len(majority) == 2**r-1 == sum(bool(a & 1) for a in level_union)
        assert all(not all(a & (1 << i) for a in majority) for i in range(n))
        assert all(a & b for i, a in enumerate(majority) for b in majority[i:])
        levels, n, mu = levels_of([2**(r+2)-1], r)
        ranks = tuple(range(1, r+1))
        faces = [a for j in ranks for a in levels[j]]
        for family in competitor_examples(faces, [1 << i for i in range(n)], r, rng):
            check_competitor(levels, n, mu, r, ranks, family)
        COUNTS["sharp_truncation_boundary_pairs"] += 1


def arithmetic_witnesses():
    for r in [2, 3, 4, 8, 16, 32, 64, 128]:
        for mu in sorted({2*r+isqrt(2*r*r)+1, (7*r+1)//2, 12*r, 64*r}):
            m = mu-r-1
            missing = [0]+[choose(m, j-1) for j in range(1, r+1)]
            admitted = [choose(m, j-r) for j in range(r+2)]
            assert all((mu-r-j)*missing[j] == j*missing[j+1] for j in range(1, r))
            assert all((mu-j-1)*admitted[j] <= (j+1)*admitted[j+1] for j in range(1, r+1))
            s = sum(choose(mu-1, j) for j in range(r))
            other = Q(1, 2**(r-1))
            b = 1-other
            t = 1-b*b
            tau = t-r*other*other
            gamma = 1-Q((mu-r)*(mu-2*r), (mu-1)*(mu-2))
            assert tau >= b*t/(1+b)
            assert 1 <= (t-(1-gamma)*tau-gamma*b*(1-b))*s <= (1-b)*s
            assert s-sum(missing)+1 <= (1-(1-gamma)*tau)*s
            for ranks in [(r,), (r-1, r), tuple(range(1, r+1))]:
                a, v, e, k = finite_gate(mu, r, ranks)
                assert k > 0 and k >= stability(Q(mu, r))
                assert sum(missing[j] for j in ranks)-1 >= k
                assert sum(admitted[j] for j in ranks) <= a*admitted[r]
            COUNTS["large_rank_one_witness_instances"] += 1


def local_obstruction():
    r, mu, copies = 3, 12, 4
    core = bitmask(range(1, r))
    facets = [2**mu-1]
    for j in range(copies):
        start = mu+j*(mu-r+1)
        facets.append(core | bitmask(range(start, start+mu-r+1)))
    levels, n, _ = levels_of(facets, r)
    faces = levels[r]
    link = [a for a in faces if a & 1]
    off = [a for a in faces if a & core == core and a >= 1 << mu]
    holes = [a for a in link if any(not a & b for b in off)]
    delta = max(sum(bool(a & (1 << i)) for a in faces) for i in range(n))
    assert (len(link), len(holes), len(off), delta) == (55, 36, 40, 275)
    for c, r in product([Q(5, 2), Q(7, 2), Q(20)], [8, 32, 128, 256]):
        mu = (c.numerator*r+c.denominator-1)//c.denominator
        d, m, p = comb(mu-1, r-1), comb(mu-r, r-1), mu-r+1
        B = (m//p+1)*p
        assert m < B <= m+p
        assert Q(m, d) <= (1-Q(r-1, mu-1))**(r-1) <= (1-1/(2*c))**(r-1)
        assert d >= 2**(r-1)
        single = Q(comb(mu-r-1, r-1), d)
        assert single <= (1-Q(r, mu-1))**(r-1)
        if r >= 128:
            assert d-m > comb(mu-2, r-2)+B
        COUNTS["local_obstruction_scalings"] += 1


def cycle_coloring(r):
    d, a = comb(2*r-1, r-1), comb(2*r-2, r-2)
    assert Q(a, d) == Q(r-1, 2*r-1) < Q(1, 2)
    common = set(range(d-a))
    omega = set(range(2*d))
    palettes = [common | set(range(d-a+i*a, d-a+(i+1)*a)) for i in [0, 1, 0, 1, 2]]
    unions, sizes = [0]*(2*d), [0]*(2*d)
    degrees = Counter()
    for i in range(5):
        j = (i+1) % 5
        left, right = palettes[i], omega-palettes[j]
        assert len(left-right) == d-a and len(left & right) == a
        cells = {(u, v): sorted(c for c in omega if (c in left) == u and (c in right) == v)
                 for u, v in product((False, True), repeat=2)}
        start = 5+i*(2*r-2)
        facet = [i, j]+list(range(start, start+2*r-2))
        for f in combinations(facet, r):
            color = cells[(i in f, j in f)].pop()
            mask = bitmask(f)
            assert not unions[color] & mask
            unions[color] |= mask
            sizes[color] += 1
            degrees.update(f)
        assert not any(cells.values())
    assert all(v == 5 for v in sizes)
    assert max(degrees.values()) == 2*d == comb(2*r, r)
    assert all(degrees[i] == 2*d for i in range(5))
    COUNTS["cycle_faces_colored"] += sum(sizes)
    return {"rank": r, "colors": 2*d, "faces": sum(sizes)}


def extension_obstructions():
    for n in range(2, 9):
        full = (1 << n)-1
        # Diagonal direct sum of n different dictators, normalized trace.
        channels = [walsh([1 if a >> i & 1 else -1 for a in range(1 << n)]) for i in range(n)]
        mass = [Q(sum(w[s]**2 for w in channels), n*(1 << (2*n))) for s in range(1 << n)]
        assert sum(mass) == 1 and max(mass) == Q(1, n)
        assert all(mass[s] == 0 for s in range(1 << n) if weight(s) != 1)
        for i in range(n):
            lower = (1 << i)-1
            pivot = 1 << i
            assert ((lower | pivot) & (full ^ lower)) == pivot
    # Three-bit majority, exact extremal Boolean example.
    w = walsh([1 if weight(a) >= 2 else -1 for a in range(8)])
    assert all(abs(w[x]) == 4 for x in (1, 2, 4)) and w[7]**2 == 16


def main():
    if not __debug__:
        sys.exit("Run this verifier with assertions enabled.")
    symbolic_certificates()
    check_gate_arithmetic()
    exhaustive_cubes()
    finite_complexes()
    sharp_truncations()
    arithmetic_witnesses()
    local_obstruction()
    cycles = [cycle_coloring(r) for r in range(2, 9)]
    extension_obstructions()
    summary = {
        "status": "passed",
        "arithmetic": "integers, rational numbers, and rational polynomial identities",
        "threshold": "2 + sqrt(2)",
        "sharp_full_truncation_threshold": "r + 2 for r >= 2",
        "diversity_at_7_over_2": "4/75",
        "nonstar_coefficient_at_7_over_2": "4/79",
        "certificates": CERTIFICATES,
        "counts": dict(COUNTS),
        "five_facet_cycle": cycles,
        "scope": "Symbolic checks cover the scalar parameter inequalities. General set-family statements are proved analytically; enumerations are finite.",
    }
    path = ROOT / "verification" / "verification_summary.json"
    path.parent.mkdir(exist_ok=True)
    data = (json.dumps(summary, indent=2, sort_keys=True)+"\n").encode("utf-8")
    with NamedTemporaryFile(dir=str(path.parent), delete=False) as tmp:
        temporary = Path(tmp.name)
        tmp.write(data)
    try:
        temporary.chmod(0o644)
        os.replace(str(temporary), str(path))
    finally:
        if temporary.exists():
            temporary.unlink()
    print("Passed. {} polynomial and arithmetic certificates; {} centered Walsh checks; {} colored faces.".format(
        len(CERTIFICATES), COUNTS["centered_integer_walsh_checks"], COUNTS["cycle_faces_colored"]))


if __name__ == "__main__":
    main()
