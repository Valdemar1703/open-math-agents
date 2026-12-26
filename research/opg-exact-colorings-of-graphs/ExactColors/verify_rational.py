"""Verify the finite inequalities of Layers.md.

Run python -B verify_rational.py with rational.json alongside.
All calculations use integers and fractions. Python 3.10+ standard library.
"""
import json
import math
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from pathlib import Path


def check(ok):
    if not ok:
        raise ArithmeticError("invalid certificate")


STEPS = 12
UNIT = 1 << 40


@lru_cache(maxsize=None)
def g(a):
    """Produce and verify a rational u for which (1+u/K)^K >= a."""
    check(isinstance(a, Q) and a > 0)
    z = (a.numerator*UNIT+a.denominator-1)//a.denominator
    for _ in range(STEPS):
        z = 1+math.isqrt(z*UNIT)
    # This second calculation alone certifies the proposed coefficient.
    v = z
    for _ in range(STEPS):
        v = v*v//UNIT
    check(v*a.denominator >= a.numerator*UNIT)
    return Q((z-UNIT) << STEPS, UNIT)


def one_layer():
    # Right endpoint, t1, t2 and C. The last three columns use units 1/10000.
    rows = [
        (Q(1, 5), 2840, 492, 7880),
        (Q(1, 4), 2667, 378, 7490),
        (Q(3, 8), 2500, 304, 7180),
        (Q(1, 2), 2500, 324, 6050),
        (Q(1),    2143, 139, 4950)]
    lo = Q(0)
    for hi, t1, t2, C in rows:
        t1, t2, C = (Q(j, 10000) for j in (t1, t2, C))
        check(lo < hi and min(t1, t2, C) > 0)
        imax = min(Q(1, 3), hi/2)
        W = 4-2*hi
        U = 112*hi + 111*hi*hi/W + Q(1, 6)
        gamma = 1/(5+4*U/W)
        a = 4-hi-2*imax-(2-imax/2)*gamma
        b = 4-lo-2*gamma
        check(0 < a < b)

        def value(x, i):
            y = 4-x-2*i
            Z = y+112*x-111*i+(111*((lo+hi)*x-lo*hi)+223*hi*i)/W
            A = 1-x-(2-i/2)*gamma
            B = y-(2-i/2)*gamma
            return (y*g(1+t1)+(1-x)*g(1/t1)
                    + Z*g(1+t2)+g(6/(5*t2))
                    + 4*(A/C-1 + ((b-B)*g(C/a)+(B-a)*g(C/b))/(b-a)))

        for x, i in product((lo, hi), (Q(0), imax)):
            v = value(x, i)
            check(isinstance(v, Q) and v < 0)
        lo = hi
    check(lo == 1)


class Linear(tuple):
    """Affine forms, with constant term first."""
    def __add__(self, other):
        return Linear(a+b for a, b in zip(self, other, strict=True))

    def __sub__(self, other):
        return Linear(a-b for a, b in zip(self, other, strict=True))

    def __rmul__(self, n):
        return Linear(n*a for a in self)

    def __neg__(self):
        return (-1)*self


one, y, x, i, u, R, M, P = [Linear(Q(int(j == k)) for j in range(8)) for k in range(8)]
c, S = one-x, y+x+u+2*i
SCALE = 1 << 16
LIMIT = 1024


def gaps(ell, truncated, slots, a, b, l, h):
    B = R+Q(1, 2)*i-Q(2, ell)*one
    upper = h < LIMIT
    zero = 0*one
    return [
        x-2*i, c-i, i, y-c, y-(10 if truncated else 12)*i,
        S-16*i, S-Q(4, ell)*one, M-Q(4, ell)*one, R-M, R-S,
        112*(S+i)-R, y-2*u-2*x if truncated else R+y+i-2*S, u-i if truncated else u,
        P-one, P-Q(ell-1, 4)*(R-3*i), Q(ell, 4)*R-P,
        (2*y-x-2*u if truncated else R-x-3*i)-P,
        y+x+(2 if truncated else h)*(x-i)-P if upper else zero,
        R-l*y, h*y-R if upper else zero, M-l*c, h*c-M if upper else zero,
        R-M-l*(y-c), h*(y-c)-(R-M) if upper else zero,
        B-a*one, b*one-B, y, 64*one-y, M-S if slots else S-M,
        zero if truncated else -u,
        y+x+h*one-M-l*i-P if upper and not truncated else zero]


def ent(A, B, w):
    check(w > 0)
    return g(1+w)*A+g(1/w)*B


def cut(ell, slots, a, b, mode, w1, w2, w3, C):
    check(mode in (0, 1, 2) and (mode != 1 or slots))
    w1, w2, w3, C = (Q(v, SCALE) for v in (w1, w2, w3, C))
    check(C > 0)
    B = R+Q(1, 2)*i-Q(2, ell)*one
    A = (M if mode == 0 else S)+Q(1, 2)*i-Q(2, ell)*one
    check(w2 > 0)
    v = g(1+w2)*P+g(5/(4*w2))*one
    if mode != 2:
        v += ent(y, c, w1)
    if mode != 0:
        v += ent(M if mode == 1 else R, S, w3)
    v += (4/C)*A-4*one
    v += (4*g(C/a)/(b-a))*(b*one-B)+(4*g(C/b)/(b-a))*(B-a*one)
    return v


def verify_leaf(ell, tr, slots, a, b, l, h, gap_data, cut_data):
    rows = gaps(ell, tr, slots, a, b, l, h)
    v = 0*one
    for j, weight in gap_data:
        check(0 <= j < len(rows) and weight > 0)
        v += weight*rows[j]
    for *data, weight in cut_data:
        check(weight > 0)
        v += weight*cut(ell, slots, a, b, *data)
    check(len(v) == 8 and all(isinstance(z, Q) for z in v))
    rmax = b+Q(2, ell)
    ymax = min(Q(64), rmax/l)
    maximum = (ymax, 1, Q(1, 3), ymax/2 if tr else 0, rmax, rmax, rmax)
    check(v[0]+sum(m*max(0, z) for m, z in zip(maximum, v[1:], strict=True)) < 0)


def verify_tree(ell, tr, slots, a, b, l, h, node):
    if node[0] == 0:
        verify_leaf(ell, tr, slots, a, b, l, h, *node[1:])
        return 1
    kind, at, left, right = node
    if kind == 1:
        check(type(at) is int and l <= at < h)
        return (verify_tree(ell, tr, slots, a, b, l, at, left)
                + verify_tree(ell, tr, slots, a, b, at+1, h, right))
    mid = Q(at, SCALE)
    check(kind == 2 and a < mid < b)
    return (verify_tree(ell, tr, slots, a, mid, l, h, left)
            + verify_tree(ell, tr, slots, mid, b, l, h, right))


def roots():
    for tr, ell, slots in product((True, False), (2, 3, 4), (True, False)):
        yield ell, tr, slots, Q(2, ell), Q(192 if tr else 7400), 3, 3 if tr else LIMIT


if __name__ == "__main__":
    one_layer()
    print("Verified 5 one-layer intervals.")
    data = json.loads(Path(__file__).with_name("rational.json").read_text(encoding="ascii"))
    total = sum(verify_tree(*root, tree) for root, tree in zip(roots(), data, strict=True))
    print("Verified", total, "terminal boxes in 12 trees.")
