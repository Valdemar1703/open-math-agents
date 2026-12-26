"""Checks for README.md. Uses only Python's standard library and symmetry.py."""
from fractions import Fraction as T
from symmetry import parameters, point, core, normalize

LAGRANGE = (T(63, 16), T(-5, 12), T(13, 8), T(65, 16), T(13, 12))


def nu(a):
    assert a
    n, d = a.as_integer_ratio()
    return (n & -n).bit_length()-(d & -d).bit_length()


def orbit(p, q, r, x, y):
    # y^2 = x^3+p*x^2+q*x+r
    while True:
        assert y*y == x**3+p*x*x+q*x+r
        yield x, y
        t = (3*x*x+2*p*x+q)/(2*y)
        z = t*t-p-2*x
        x, y = z, t*(x-z)-y


def slopes(t, count):
    assert t > 0 and t % 2 == 0
    u = T(2*t, 1-t*t)
    X = T(1+t*t, 1-t*t)
    k = nu(u)
    assert k >= 2
    gen = orbit(T(4), -4*u*u, T(0), u*u, u**3)
    for n in range(count):
        x, y = next(gen)
        v = u/x-x/(4*u)
        Y = u/x+x/(4*u)
        L = y/(2*x)
        if n > 0:
            assert nu(x) == 2-2*k-2*(n-1)
            assert nu(v) == nu(x)-k-2
        data = u, v, L, X, Y
        parameters(data)
        yield data


def pair(data, z, s):
    # Homogeneous versions of J and P_- at (z,s).
    u, v, L, X, Y, m, A, C, D = parameters(data)
    r = v/m
    f = z*z-2*L*z*s+r*s*s
    g = z*z-r*s*s
    h = -L*z*z+2*r*z*s-L*r*s*s
    J = X*f/(u*m*L)-Y*g/(v*m*L)+L*h/(u*v)
    return J, (f*f+g*g-2*A*f*g)/m**2


def quartic(data):
    u, v, L, X, Y, m, A, C, D = parameters(data)

    def zero(sign):
        F = A+sign*m
        H = (C*F-D)/m
        assert m*H*H == v*F*F+u
        z = (H-L)/(F-1)
        J, P = pair(data, z, 1)
        assert P == 0
        return z, J
    z0, a = zero(1)
    z1, j = zero(-1)

    def ev(t):
        w, p = pair(data, z0*t+1, t)
        return w*w+p
    e, s, t, w = ev(0), ev(1), ev(-1), ev(2)
    c = (s+t)/2-a*a-e
    b = ((w-e-16*a*a-4*c)/2-(s-t)/2)/3
    d = (s-t)/2-b
    assert all(a*a*k**4+b*k**3+c*k*k+d*k+e == ev(k)for k in range(-2, 4))
    return z0, z1, a, b, c, d, e, j


def second(data):
    z0, z1, a, b, c, d, e, j = quartic(data)
    B = b/(2*a)
    C = (c-B*B)/(2*a)
    D = d-2*B*C
    p = B*B-4*a*C
    q = 2*a*B*D+4*a*a*(C*C-e)
    r = a*a*D*D
    t = 1/(z1-z0)
    w = -j*t*t
    x = 2*a*(w+a*t*t+B*t+C)
    y = 2*a*x*t+B*x+a*D
    if data == LAGRANGE:
        assert (z0, z1, a, b, c, d, e) == (-1, 5, T(63, 16), T(-7371, 128),
                                           T(19521, 256), T(-4911, 112), T(1969, 196))
        l = T(16, 3)
        assert (p*l**2, q*l**4, r*l**6) == (225, -12400, 920**2)
        assert (x*l*l, y*l**3) == (-81, 1672)
    for x, y in orbit(p, q, r, x, y):
        t = (y-B*x-a*D)/(2*a*x)
        w = x/(2*a)-a*t*t-B*t-C
        assert w*w == a*a*t**4+b*t**3+c*t*t+d*t+e
        if not t:
            yield x, y, None
            continue
        z = z0+1/t
        J, P = pair(data, z, 1)
        assert (w/t**2)**2 == J*J+P
        yield x, y, z


def grid(data, z):
    u, v, L, X, Y, m, A, C, D = parameters(data)
    f, g, h = point(data, z)
    R, B, _, _ = core(data, (f, g, h))
    fQ, hQ = (X*f+h)/u, (f+X*h)/u
    gW, hW = (Y*g-h)/v, (g-Y*h)/v
    assert f*hQ+h*fQ == u*B[2] and g*hW-h*gW == v*B[3]
    assert h-L*g == z*(f-g)
    G = normalize(R, B[:5])
    return G if len({x for row in G for x in row} | {0}) == 21 else None


def check():
    for t in (2, 4, 6, 8):
        for data in slopes(t, 4):
            parameters(data)
    gen = second(LAGRANGE)
    for i in range(5):
        x, y, z = next(gen)
        if i:
            assert nu(x)+8 == -8-2*(i-1)
            assert nu(y)+12 == -12-3*(i-1)
    A = grid(LAGRANGE, T(-3, 31))
    assert A == [[600, 8024, 11976, 13476, 19524],
                 [8232, 11480, 14520, 15780, 21180],
                 [16968, 18760, 20760, 21660, 25860],
                 [29157, 30235, 31515, 32115, 35085]]
    data = next(slopes(4, 1))
    gen = second(data)
    next(gen)
    _, _, z = next(gen)
    G = grid(data, z)
    assert G
    print("All checks passed.")
    print("Another example has slopes", *(str(x) for x in data), "and z", z)
    for row in G:
        print(*row)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required.")
    check()
