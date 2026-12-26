"""Exact interval certificates for README.md. Standard Python 3.

The polynomial convexity check comes from the companion research folder
https://github.com/Valdemar1703/open-math-agents/blob/5859f7c39d32383926845ebb3a0e9f8c335e0e09/research/oeis-a261725/PolynomialRate/check_rate.py. All assertions use exact
integer or rational arithmetic. Decimal output is for display only.
"""
from fractions import Fraction as Q
from bisect import bisect_right
from math import comb
from functools import lru_cache

T = Q(13, 10)
LAMBDA = Q(1539, 1000)
POINTS = [(0, 28721761),
          (1, 27409010),
          (2, 26114412),
          (3, 24821006),
          (4, 23549603),
          (5, 22310348),
          (6, 21071694),
          (7, 19835316),
          (8, 18614231),
          (9, 17433335),
          (10, 16523240),
          (11, 15692220),
          (12, 14863855),
          (15, 12416459),
          (16, 11698937),
          (28, 11698937)]
X = [Q(i, 10) - 1 for i, a in POINTS]
Y = [Q(a, 10**7) for i, a in POINTS]


def A(v):
    assert X[0] <= v <= X[-1]
    k = min(len(X) - 2, bisect_right(X, v) - 1)
    return Y[k] + (v - X[k]) * (Y[k + 1] - Y[k]) / (X[k + 1] - X[k])


def B(v):
    return A(v) + Q(56, 100) - Q(31, 100) * v


def potential():
    assert X[0] == -1 and X[-1] == Q(18, 10)
    assert all(a < b for a, b in zip(X, X[1:]))
    slopes = [(Y[i + 1] - Y[i]) / (X[i + 1] - X[i]) for i in range(len(X) - 1)]
    assert slopes == sorted(slopes) and slopes[-1] <= 0
    assert min(B(x) - A(x) for x in X) >= 0
    assert min(Y) >= 1 + B(Q(0)) / 14
    r = [LAMBDA / T**a for a in range(10)]
    for v in X:
        req = Q(0)
        nxt = []
        for a in range(10):
            z = min(X[-1], (1 + v - req) / r[a])
            assert z >= -1, (v, a, float(z))
            nxt.append(z)
            req = max(Q(0), 1 + r[a] * A(z) - A(v),
                      1 + r[a] * B(z) - B(v))
        assert req == 0, (v, float(req))
        payments = [1 + v - r[a] * nxt[a] for a in range(10)] + [Q(0)]
        assert min(payments) >= 0
        for a, z in enumerate(nxt):
            assert 1 + r[a] * A(z) <= A(v) + payments[a + 1]
            assert 1 + r[a] * B(z) <= B(v) + payments[a + 1]
            if a < 9:
                assert 1 + r[a] * A(z) <= B(v) + 1 + v, (v, a)
    print(len(X) * 10, "potential transitions verified")
# Polynomials use integer coefficients in increasing degree.
def add(*terms):
    out=[0]*max(map(len,terms))
    for f in terms:
        for i,a in enumerate(f):
            out[i]+=a
    return out

def prod(*terms):
    out=[1]
    for f in terms:
        h=[0]*(len(out)+len(f)-1)
        for i,a in enumerate(out):
            for j,b in enumerate(f):
                h[i+j]+=a*b
        out=h
    return out

def shift(f):
    return [sum(c*comb(i,j) for i,c in enumerate(f) if i>=j)
            for j in range(len(f))]

def convexity():
    Z=[1]*10
    M=list(range(10))
    Q2=[i*i for i in M]
    Q3=[i**3 for i in M]
    K=add(prod(Q2,Z),prod([-1],M,M))
    H=add(prod(Q3,Z,Z),prod([-3],Q2,M,Z),prod([2],M,M,M))
    D=add(prod(K,Z,M),prod([-1],H,M),prod([2],K,K))
    E=prod(K,M,M)
    J=add(prod([-81,117],D),prod([-11,-11],E))
    for label,f in [('D',D),('J',J)]:
        co=shift(f)
        assert co[0]>0 and min(co)>=0
        print(label,"positive coefficients in x-1:",sum(b>0 for b in co),
              "constant",co[0],"largest",max(co))

# Entries are (score cutoff, multiplier), both in thousandths.
STAGES = [(492, 326),
          (515, 315),
          (537, 306),
          (558, 297),
          (577, 290),
          (595, 283),
          (612, 277),
          (628, 271),
          (643, 266),
          (656, 261),
          (669, 256),
          (681, 252)]
THETA = Q(102, 1000)
PRECISION = 10**13


def round_down(x):
    return Q((x.numerator * PRECISION) // x.denominator, PRECISION)


def log_small(x):
    assert 1 <= x <= 2
    z = (x - 1) / (x + 1)
    z2 = z * z
    y = z
    total = Q(0)
    for k in range(12):
        total += 2 * y / (2 * k + 1)
        y *= z2
    return total, total + 2 * y / (25 * (1 - z2))


LOG2 = log_small(Q(2))


@lru_cache(None)
def logs(x):
    assert x >= 1
    n = 0
    while x > 2:
        x /= 2
        n += 1
    lo, hi = log_small(x)
    return (round_down(lo + n * LOG2[0]),
            -round_down(-hi - n * LOG2[1]))


@lru_cache(None)
def geom(x):
    # The law on 0,...,9 proportional to x^(-a).
    weights = [x ** (-j) for j in range(10)]
    total = sum(weights)
    m = sum(i * w for i, w in enumerate(weights)) / total
    var = sum(i * i * w for i, w in enumerate(weights)) / total - m * m
    assert 0 <= m < 9 and var > 0
    zl, zh = logs(total)
    xl, xh = logs(x)
    entropy = zl + m * xl
    # Return an entropy lower bound and both bounds for log(sum x^a).
    return m, var, entropy, zl + 9 * xl, zh + 9 * xh


@lru_cache(None)
def tangent(t, z):
    m, var, entropy, sl, sh = geom(t * z)
    factor = var / (z * (9 - m)**2)
    return (round_down(entropy / (9 - m)),
            round_down(sl * factor), -round_down(-sh * factor))


def test_interval(t, u, score, b, goal, left, right, depth=0):
    # y = weight(H) / weight(V) at the prefix, so 0 <= y <= 1/2.
    entropy = Q(0) if left == 0 else geom(1 / left - 1)[2]
    h = b * (1 - t * right)
    assert h > 0
    # Find a tangent with score times its absolute slope <= h.
    lo, hi = Q(1), Q(4)
    if score * tangent(t, lo)[2] <= h:
        hi = lo
    else:
        for _ in range(13):
            mid = (lo + hi) / 2
            if score * tangent(t, mid)[2] <= h:
                hi = mid
            else:
                lo = mid
    c, dl, dh = tangent(t, hi)
    assert score * dh <= h
    lower = score * (u + c + dl * (hi - 1)) + h - b + THETA * entropy
    if lower >= goal:
        return 1
    assert depth < 22, (t, float(left), float(goal - lower))
    mid = (left + right) / 2
    return (test_interval(t, u, score, b, goal, left, mid, depth + 1)
            + test_interval(t, u, score, b, goal, mid, right, depth + 1))


def prove():
    goal = (1 - THETA) * logs(LAMBDA)[0]
    count = 0
    t = T
    for i in range(len(STAGES), 0, -1):
        m, b = [Q(n, 1000) for n in STAGES[i - 1]]
        prev = 1 + Q(i - 1, 40)
        assert 1 <= prev < t and m > 0 and b >= 0
        goal -= m * logs(t / prev)[1]
        cells = test_interval(t, logs(prev)[0], m, b, goal, Q(0), Q(1, 2))
        count += cells
        print("stage", i, "cells", cells, "rate", float(goal))
        t = prev
    assert t == 1
    assert goal > Q(2317, 10000)
    assert logs(Q(10))[1] < Q(994, 100) * Q(2317, 10000)
    print("All", count, "intervals verified")
    print("Logarithmic scan growth above 0.2317")
    print("Power strictly below 9.94")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    potential()
    convexity()
    prove()
