"""Independent symbolic checks for the linear growth construction.
Requires SymPy. Neither theorem depends on running this script.
"""
from sympy import symbols, Matrix, eye, cancel
from math import isqrt

x,y,p,s,t,k,q,beta,w,v,u,h,g,B,K,a,j=symbols('x y p s t k q beta w V u h g B K a j')
def eq(A,B):
    D=A-B
    if isinstance(D,Matrix):
        assert all(cancel(f)==0 for f in D)
    else:
        assert cancel(D)==0
def F(t):
    return Matrix([[0,1],[-t*t,t]])
def upper(k,s):
    return Matrix([[k*k,(1-k)/s],[0,1]])
def lower(k,s):
    return Matrix([[1,0],[k*(1-k)*s,k*k]])
eq(F(t)**3,-t**3*eye(2))
eq(F(s)*F(s)*F(k*s),-s**3*upper(k,s))
eq(F(k*s)*F(s)*F(s),-s**3*lower(k,s))
T=(1-q)/(beta+2*q*q/s)
eq(upper(q,T)*upper(3,s),Matrix([[9*q*q,beta],[0,1]]))
eq((F(q*T)*upper(3,s)*Matrix([x,y]))[1],T*(y-T*(9*q*q*x+beta*y)))
T=(beta+6*q*q*s)/(q*(1-q))
eq(lower(q,T)*lower(3,s),Matrix([[1,0],[beta,9*q*q]]))
eq((F(T)*lower(3,s)*Matrix([x,y]))[1],T*(9*q*q*y+beta*x-q*T*x)/(q*q))
alpha,omega=symbols('alpha omega')
eq(F(-omega/alpha)*Matrix([alpha**3*x,alpha**3*y]),
   Matrix([alpha**3*y,-alpha*omega*(omega*x+alpha*y)]))
eq(F(-omega/alpha)**3*Matrix([alpha**3*x,alpha**3*y]),omega**3*Matrix([x,y]))
b=symbols('b')
S=[2*b+4*w,b,-w,-b-w,-2*b+2*w]
for L,W in ((S,[b+4*w,2*b+w,b-3*w]),(S[:2]+S[3:],[3*b+4*w,3*b-w])):
    for f,m,z,d in zip(L,L[1:],L[2:],W):eq(m*m-4*f*z,d*d)
def det(forms):
    return Matrix([[f.diff(w),f.diff(v)] for f in forms]).det()
wp=a*w+j*v
eq(det([f.subs(b,B*w+K*h*u*u*v) for f in S[-2:]]),4*K*h*u*u)
eq(det([f.subs({w:wp,b:B*wp+K*g*p*p*v}, simultaneous=True)for f in S[:2]]),4*a*K*g*p*p)
A,E,C,D,c,r=symbols('A E C D c r')
X=A*x+E*y
Y=C*x+D*y
x1=x+r*y
ell=E-A*r
y1=y+(A-c*c)*x1/ell
eq(c*c*x1+ell*y1,X)
eq(Matrix([[A,E],[(Y-(A*D-E*C)*y1/c**2).diff(i) for i in [x,y]]]).det(),0)
print("Switch, determinants, shears, joining move, and four-operation factorization passed.")

def targets(V):
    x=1
    while x<V:
        start=x
        while True:
            yield x
            x=2*x%V
            if x==start:break
        x*=3
def sf(n):
    return next(x for x in (1,2,3,6) if any(x*i*i==n for i in range(1,7)))
for k in range(1,12):
    V=3**k
    seen=set()
    H=1
    prev=None
    for z in targets(V):
        assert 0<z<V and z not in seen
        if prev is not None:
            al=2 if z==2*prev%V else 6
            assert (z-al*prev) in ((0,-V) if al==2 else (-3*V,))
            n=sf(al*H)
            assert isqrt(al*n*H)**2==al*n*H
            H=n
        prev=z;seen.add(z)
    assert len(seen)==V-1
print("All target orders and determinant multipliers passed through V=3^11.")
