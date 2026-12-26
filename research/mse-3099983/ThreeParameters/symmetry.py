"""Exact examples and transpose checks for Symmetry.md. Python standard library."""
from fractions import Fraction as T
from math import gcd, isqrt, lcm


def issquare(x):
    return x >= 0 and isqrt(
        x.numerator)**2 == x.numerator and isqrt(x.denominator)**2 == x.denominator


def collision(L, S):
    assert S*S == 5*L*L-1
    d = 4*L*L-1
    k = 2*L*L-1
    return ((2*L**3-k*S)/d, (2*L**3+k*S)/d, L,
            L*(2*L*S-k)/d, L*(2*L*S+k)/d)


def parameters(data):
    u, v, L, X, Y = data
    assert u*v*L*(u+v) != 0
    assert L*L == 1-u*v and X*X == 1+u*u and Y*Y == 1+v*v
    m = (u+v)/(L*L)
    A = X*Y/(L*L)
    C = Y/L
    D = X/L
    assert A*A == 1+m*m and C*C == 1+m*v and D*D == 1+m*u
    return u, v, L, X, Y, m, A, C, D


def point(data, z):
    u, v, L, X, Y, m, *rest = parameters(data)
    r = v/m
    return z*z-2*L*z+r, z*z-r, -L*z*z+2*r*z-L*r


def core(data, xyz):
    u, v, L, X, Y, m, A, C, D = parameters(data)
    f, g, h = xyz
    assert m*h*h == v*f*f+u*g*g
    a = X*f/(u*m*L)
    b = -Y*g/(v*m*L)
    c = L*h/(u*v)
    J = a+b+c
    R = [f*f, g*g, h*h, J*J]
    def P(s): return (f*f+g*g+2*s*A*f*g)/(m*m)
    def Q(s): return (f*f+h*h+2*s*X*f*h)/(u*u)
    def W(s): return (g*g+h*h+2*s*Y*g*h)/(v*v)
    B = [T(0), P(1), Q(1), W(-1), P(-1), Q(-1), W(1)]
    Z = [[f, (A*f+g)/m, (X*f+h)/u, (L*g-C*h)/v, (A*f-g)/m, (X*f-h)/u, (L*g+C*h)/v],
         [g, (f+A*g)/m, (L*f+D*h)/u, (Y*g-h)/v, (f-A*g)/m, (L*f-D*h)/u, (Y*g+h)/v],
         [h, (C*f+D*g)/m, (f+X*h)/u, (g-Y*h)/v, (C*f-D*g)/m, (f-X*h)/u, (g+Y*h)/v],
         [J, L*(a+b)+c/L, C*(a+c)+b/C, D*(b+c)+a/D]]
    assert all(t*t == r+w for r, row in zip(R, Z)for w, t in zip(B, row))
    transformed = -Z[-1][3], Z[-1][2], Z[-1][1]
    return R, B, transformed, J


def dual(data, xyz):
    R, B, T0, J = core(data, xyz)
    P, Q, V, K = core(data, T0)
    assert V == xyz and J == -K
    assert P == [J*J+b for b in B[3:0:-1]]+[J*J]
    assert Q[:4] == [T(0)]+[r-J*J for r in R[2::-1]]
    return R, B, [J*J+q for q in Q[4:]]


def normalize(R, B):
    Y = [[a+b for b in B]for a in R]
    assert all(issquare(x)for row in Y for x in row)
    Z = [[T(isqrt(x.numerator), isqrt(x.denominator))for x in row]for row in Y]
    den = lcm(*(x.denominator for row in Z for x in row))
    d = gcd(*(int(x*den)for row in Z for x in row))
    ans = sorted(sorted(int(x*den)//d for x in row)for row in Z)
    assert all(t*t-a[0]**2 == s*s-ans[0][0]**2
               for a in ans for t, s in zip(a, ans[0]))
    return ans


def example(L, S, z):
    data = collision(L, S)
    assert len(set(core(data, (1, 1, -L))[0][i]for i in [0, 1, 3])) == 1
    R, B, D = dual(data, point(data, z))
    assert len(set(R)) == 4 and len(set(B)) == 7
    assert [issquare(R[3]+e)for e in B[4:]] == [True, True, False]
    Z = normalize(R, B[:6])
    assert len({x for row in Z for x in row} | {0}) == 25
    print("Primitive 4 by 6 roots at", str(L), str(S), str(z))
    for row in Z:
        print(*row)
    assert not any(issquare(d)for d in D)
    return Z


def lagrange(p, q):
    # Jean Lagrange's labels in Choudhry (1.1).
    A = [9*(18*p*p+50*p*q+37*q*q)**2, 36*(p*p+13*p*q+16*q*q)**2,
         36*(9*p*p+53*p*q+64*q*q)**2, 4*(3*p*p-25*p*q-48*q*q)**2]
    B = [0, 20*(p-4*q)*(11*p+19*q)*(p+4*q)*(p+q),
         36*(3*p+11*q)*(7*p+12*q)*(3*p+4*q)*(p+q),
         756*(p-q)*(3*p+2*q)*(p+3*q)*(p+2*q)]
    U = 3*p*p+15*p*q+17*q*q
    V = 6*p*p+22*p*q+21*q*q
    H = 24*p*p+78*p*q+59*q*q
    B.extend([720*U*V, B[3]+T(14976, 25)*V*H, B[1]+T(33280, 441)*U*H])
    data = (T(63, 16), T(-5, 12), T(13, 8), T(65, 16), T(13, 12))
    R, W, _, _ = core(data, (-2520*U, 840*V, 315*H))
    assert R == [105**2*(A[i]+B[2])for i in [2, 3, 0, 1]]
    assert W == [105**2*(B[j]-B[2])for j in [2, 0, 1, 3, 4, 6, 5]]
    s, t = p+q, -p-2*q
    assert A[1]+B[4] == 36*(16*s**4+56*s**3*t-39*s*s*t*t+76*s*t**3+516*t**4)
    return A, B


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required.")
    a = example(T(5, 2), T(11, 2), T(-3453, 3230))
    b = example(T(17, 22), T(31, 22), T(-721, 1210))
    assert a[0] == [3571245, 7107795, 9027885, 18097515, 57845355, 65042517]
    assert b[0] == [443751, 5724257, 9861663, 10834593, 15954279, 81874023]
    for i in range(5):
        lagrange(i, 1)
    A, B = lagrange(-236, 265)
    assert normalize(A, B[:6]) == a and not issquare(A[1]+B[6])
