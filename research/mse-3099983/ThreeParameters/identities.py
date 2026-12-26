"""Symbolic identities from README.md and Symmetry.md. Requires SymPy."""
from sympy import symbols, expand, cancel, fraction, Matrix, diag, eye, Poly
if not __debug__:
    raise SystemExit('Run with assertions enabled.')
u, v, L, X, Y, f, g, h, z = symbols('u v L X Y f g h z')
m = (u+v)/L**2
A, C, D = X*Y/L**2, Y/L, X/L
M = Matrix([[-v, u*A, -m*X], [v*A, -u, m*Y], [v*X, -u*Y, m]])
Jrow = Matrix([[v*X, -u*Y, m*L**2]])
H = diag(v, u, -m)


def red(x):
    # Reduce the numerator using the conic and the three quadratic relations.
    # Only denominators known to be nonzero in the construction are cleared.
    n, _ = fraction(cancel(x))
    for var, Q in [(h, L**2*(v*f**2+u*g**2)/(u+v)), (X, 1+u**2), (Y, 1+v**2), (L, 1-u*v)]:
        l = Poly(n, var)
        n = expand(sum(coef*Q**(index//2)*var**(index % 2)for (index,), coef in l.terms()))
    assert cancel(n) == 0, n


# The involution and the row giving the fourth root.
for x in list(H*M-(H*M).T)+list(M*M-eye(3)*(u*v*m)**2)+list(Jrow*M+Jrow*(u*v*m)):
    red(x)
a = X*f/(u*m*L)
b = -Y*g/(v*m*L)
c = L*h/(u*v)
J = a+b+c
t0 = L*(a+b)+c/L
t1 = C*(a+c)+b/C
t2 = D*(b+c)+a/D
for x in list(M*Matrix([f, g, h])/(u*v*m)-Matrix([-t2, t1, t0])):
    red(x)
# Both signs of all three columns on the conic.
for s in [-1, 1]:
    P = (f*f+g*g+s*2*A*f*g)/m**2
    Q = (f*f+h*h+s*2*X*f*h)/u**2
    W = (g*g+h*h+s*2*Y*g*h)/v**2
    for r, roots in zip([f, g, h], [[(A*f+s*g)/m, (X*f+s*h)/u, (L*g+s*C*h)/v], [(f+s*A*g)/m,
                        (L*f+s*D*h)/u, (Y*g+s*h)/v], [(C*f+s*D*g)/m, (f+s*X*h)/u, (g+s*Y*h)/v]]):
        for col, root in zip([P, Q, W], roots):
            red(root**2-r*r-col)
    if s == 1:
        red(t0**2-J*J-P)
        red(t1**2-J*J-Q)
    else:
        red(t2**2-J*J-W)
r = v/m
red(m*(-L*z*z+2*r*z-L*r)**2-v*(z*z-2*L*z+r)**2-u*(z*z-r)**2)
print('All 21 signed roots, conic, matrix, transpose and J checks passed as polynomial identities.')
# The quartic after shifting and the cubic after completing the square.
a, b, c, d, e, beta, gamma, delta, T, w = symbols('a b c d e beta gamma delta T w')
x = 2*a*(w+a*T*T+beta*T+gamma)
y = 2*a*x*T+beta*x+a*delta
F = expand(y**2-x**3-(beta**2-4*a*gamma)*x**2-(2*a*beta*delta+4*a*a*(gamma**2-e))*x-a*a*delta**2)
G = w**2-(a*a*T**4+2*a*beta*T**3+(2*a*gamma+beta**2)*T*T+(delta+2*beta*gamma)*T+e)
assert Poly(F, w).rem(Poly(G, w)).is_zero
print('quartic to cubic identity ok.')
