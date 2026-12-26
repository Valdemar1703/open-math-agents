"""Independent algebra checks for four-interval.md. Optional. Requires SymPy."""
from sympy import symbols, expand, factorial, Rational as R, cancel

t,u,v,w,f,g,h=symbols('t u m2 m3 m4 m5 m6')
m=[1,u,v,w,f,g,h]
Q=sum(m[i]*t**i/factorial(i) for i in range(7))
def product(a,b):
    return [expand(sum(a[i]*b[j-i] for i in range(j+1))) for j in range(7)]
U=[Q.coeff(t,i) for i in range(7)]
power=U[:]
power[0]=0
logQ=[0]*7
for i in range(1,7):
    logQ=[expand(x+R((-1)**(i-1),i)*y) for x,y in zip(logQ,power)]
    power=product(power,[0]+U[1:])
T=product(U,logQ)
kappa=w-3*u*v+2*u**3
v2=v-u**2
m4c=f-4*u*w+6*u*u*v-3*u**4
rhs={2:-v2,
     4:-2*f-u**4-m4c+3*v**2,
     6:-5*h+6*u*g+15*v2*f+10*kappa**2-15*v**3+30*u**4*v-16*u**6}
for j in (2,4,6):
    assert expand(factorial(j)*T[j]-j*m[j]-rhs[j]) == 0
a=u**2
expr=rhs[6]+R(13,2)*h-(h+6*u*(g-w)+9*a*(f-1))
bound=(3*a+18*a*a-16*a**3+6*u*kappa+10*kappa**2
       -(24*a-15)*(f-1)+h/2)
assert expand((expr-bound).subs(v,1)) == 0
a=(5+8*t)/(8+8*t)
k=24*a-15
value=3*a+18*a**2-16*a**3-k*(3*a-2*a*a-1)-k*k*(1-a)/2-a*(6-k)**2/40
assert cancel(320*(1+t)**3*value)==1420+5232*t+183*t*t+1528*t**3
x,r,b,L0,L2,L4=symbols('x r b L0 L2 L4')
c=1-r
L=L0+x*x*L2/2+x**4*L4/24
N=1+(1-2*r)*x*x/2+L.diff(x,2)-2*c*b*L.diff(x)+(c*b*b-1)*L
B=1-R(2,3)*c*b*x+(c*b*b-1)*x*x/12
G=(1-2*r)/2-(R(1,2)+2*c)*L2+c*L0
Delta=c*(2*x*(x-b)+b*b*x*x/2)
assert expand(N-(1+L2-L0+x*x*(B*(L4+2*G)/2+(1-B)*G)
                  +Delta*L2-c*(x*x-b*b)*L0)) == 0
print("Verified derivatives 2, 4, 6, the moment comparison, the positive cubic and the Taylor regrouping.")
