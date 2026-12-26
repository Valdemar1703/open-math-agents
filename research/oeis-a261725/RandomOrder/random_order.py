"""Exact arithmetic for RandomOrder.md. Requires nine.py and ten.py."""

from functools import lru_cache
from fractions import Fraction as Q

from nine import LAMBDA, T, potential
from ten import logs

THETA = Q(112, 1000)
SCALE = 10**12
# Score cutoffs multiplied by 100000, in increasing order of the tilt.
SCORES = [
    52066, 52288, 52510, 52731, 52952, 53171, 53390, 53607, 53824, 54039,
    54254, 54468, 54681, 54893, 55104, 55314, 55523, 55731, 55938, 56144,
    56349, 56553, 56756, 56958, 57159, 57359, 57558, 57756, 57953, 58149,
    58344, 58538, 58730, 58922, 59113, 59303, 59491, 59679, 59865, 60051,
    60235, 60419, 60601, 60782, 60963, 61142, 61320, 61497, 61674, 61849,
    62023, 62196, 62368, 62539, 62710, 62879, 63047, 63214, 63380, 63545,
    63709, 63872, 64035, 64196, 64356, 64515, 64674, 64831, 64987, 65143,
    65297, 65451, 65603, 65755, 65906, 66056, 66205, 66353, 66500, 66646,
    66791, 66936, 67079, 67222, 67364, 67505, 67645, 67784, 67922, 68060,
    68196, 68332, 68467, 68601, 68734, 68867, 68998, 69129, 69259, 69388,
    69517, 69645, 69772, 69898, 70023, 70147, 70271, 70394, 70517, 70638,
    70759, 70879, 70998, 71117, 71235, 71352, 71468, 71584, 71699, 71814,
]


def low_series(p, q):
    """Integer lower bound on SCALE times log(p / q), where 1 <= p/q <= 2."""
    assert q <= p <= 2 * q and q > 0
    a, b = p - q, p + q
    v = SCALE * a // b
    a2, b2 = a*a, b*b
    total = 0
    for j in range(12):
        total += v // (2*j + 1)
        v = v*a2 // b2
    return 2*total


LOG2 = low_series(2, 1)


def low_log(p, q):
    assert p >= q > 0
    n = 0
    while p > 2*q:
        n += 1
        q *= 2
    return n*LOG2 + low_series(p, q)


def geometric(p, q):
    """Integer lower bounds on SCALE times h(p/q) and c(p/q)."""
    weights = [q**j * p**(9-j) for j in range(10)]
    z = sum(weights)
    m = sum(j*a for j, a in enumerate(weights))
    assert m < 9*z
    total = z * low_log(z, p**9) + m * low_log(p, q)
    return total // z, total // (9*z - m)


@lru_cache(None)
def low_entropy(i, n):
    if i == 0:
        return 0
    return geometric(n - i, i)[0]


def check_stage(t, u, score, goal):
    p, q = t.numerator, t.denominator
    remainder = goal - score*u
    target = -((-remainder.numerator * SCALE * 100000)
               // remainder.denominator)
    factor = int(score * 100000)
    assert Q(factor, 100000) == score
    assert THETA == Q(11200, 100000)

    def visit(i, n):
        # The interval [i/n, (i+1)/n] is inside [0, 1/2].
        assert 0 <= i and 2*(i+1) <= n
        h = low_entropy(i, n)
        j = i + 1
        if j*(p+q) >= n*q:
            x, y = p*(p+q), q*q
        else:
            x, y = p*n, q*n - p*j
        c = geometric(x, y)[1]
        if 11200*h + factor*c >= target:
            return 1
        assert n < 2**24, (t, i, n)
        return visit(2*i, 2*n) + visit(2*i+1, 2*n)

    return visit(0, 2)


def prove():
    goal = (1 - THETA)*logs(LAMBDA)[0]
    t = T
    count = 0
    for i in range(len(SCORES), 0, -1):
        m = Q(SCORES[i-1], 100000)
        prev = 1 + (T-1)*Q(i-1, len(SCORES))
        assert m > 0 and 1 <= prev < t
        goal -= m*logs(t/prev)[1]
        count += check_stage(t, logs(prev)[0], m, goal)
        t = prev
    assert t == 1
    assert goal > Q(26022, 100000)
    assert logs(Q(10))[1] < Q(885, 100)*Q(26022, 100000)
    print(len(SCORES), "stages and", count, "intervals verified")
    print("Final lower bound above 0.26022")
    print("Power strictly below 8.85")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    potential()
    prove()
