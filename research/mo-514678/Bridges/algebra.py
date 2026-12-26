"""Independent polynomial and limiting-constant checks for Narrow.md and Thirteen.md.
Optional. Requires SymPy."""
from sympy import symbols, expand, cancel, simplify, sqrt
r,k,U=symbols('r k U')
t=(r*r-k)/(r+k*k)
h=r*r-r*t
a=r*r
b=r-2/r**2
c=2+2/r**3-2/r**6
W=a*k*k+b*k+c
L=-4*r-2*b*c
K=4*r**3-c*c
Y2=(r*k*(r*k+1))**2+4*(r*r-k)*(r+k*k)
assert cancel(h-(k+k*k*t))==0
assert cancel((h*h+4*t)*(r+k*k)**2-Y2)==0
assert cancel(Y2-(W**2+L*k+K))==0
x=8*a*U
y=8*a*(4*a*U*k+2*b*U+L)
A=4*b*b-16*a*c
B=8*a*(4*b*L-8*a*K)
C=(8*a*L)**2
R=y*y-(x**3+A*x**2+B*x+C)
assert cancel(R+8*a*U*(8*a)**2*((U-W)**2-Y2))==0
k0=(r**12-2*r**6-r**3+1)/(r**4*(2*r**6+r**3-2))
assert cancel(k0*L+K)==0
phi=(1+sqrt(5))/2
assert simplify(k0.subs(r,phi)-(19*sqrt(5)-23)/18)==0
d=phi**2
gap=(1,-d,d*d,-d**3,d*d,-d)
for i,e in enumerate((1-phi,phi)):
    assert simplify(sum(gap[i:i+3])-e*sum(gap))==0
assert simplify(2*sum(gap[2:5])-sum(gap))==0
print("Quartic, cubic, special point and limiting gaps passed.")
a,b,d,u=symbols("a b d u")
c=a+b
def row(u):return c*u-a*d,a*u,b*u-a*d,c*(u+d),a*u+(a+c)*d,b*(u+2*d)
R=row(u)+row(u+3*d)
e,x,y,E,X,Y,E1=R[:7]
roots=(x+2*y,2*c*u-y,y-X,X+2*b*(u+d),2*X+Y,E1-2*a*(u+2*d))
for i,g in enumerate(roots):
    assert expand(R[i+1]**2+(-4 if i%3==2 else 4)*R[i]*R[i+2]-g*g)==0
print("All six column identities passed.")
