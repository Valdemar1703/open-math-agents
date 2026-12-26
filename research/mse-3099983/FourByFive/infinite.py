"""Infinite family of primitive four-by-five grids. Python standard library.
The optional argument is the number of examples to print, at most six.
"""
from fractions import Fraction as F
from math import gcd,isqrt
import sys

def quartic(u,v=1):
    return 16*u**4+56*u**3*v-39*u*u*v*v+76*u*v**3+516*v**4

def cubic(x):
    return x**3+225*x*x-12400*x+846400

def square_table(u,v):
    f=2*u*u-2*u*v-10*v*v
    g=u*u+5*v*v
    h=-u*u-20*u*v+5*v*v
    assert h*h+5*f*f==21*g*g
    S=lambda n:n*n
    M=[[S(1575*f+630*g),S(1575*f-630*g),S(1260*f),S(1300*f+80*h),S(3276*g-504*h)],
       [S(945*f+1050*g),S(945*f-1050*g),S(840*g),S(520*f+200*h),S(2184*g-756*h)],
       [S(630*f+1575*g),S(630*f-1575*g),S(315*h),S(320*f+325*h),S(2016*g-819*h)],
       [S(975*f+1638*g-192*h),630**2*quartic(u,v),S(600*f+1008*g-312*h),
        S(400*f+1512*g-208*h),S(240*f+2520*g-780*h)]]
    assert all(M[i][j]==M[i][0]+M[0][j]-M[0][0]for i in range(4)for j in range(5))
    return M

def normalized(u,v):
    M=square_table(u,v)
    R=[[isqrt(t)for t in s]for s in M]
    assert all(t*t==w for s,z in zip(M,R)for w,t in zip(s,z))
    d=gcd(*(a for z in R for a in z))
    t=sorted(sorted(a//d for a in row)for row in R)
    A=[row[0]**2-t[0][0]**2 for row in t]
    B=[x*x for x in t[0]]
    assert gcd(*(a for z in t for a in z))==1
    assert all(t[i][j]**2==x+y for i,x in enumerate(A)for j,y in enumerate(B))
    return A,B,t

def family():
    x,y=F(-35,4),F(7885,8)
    n=1
    while True:
        assert y*y==cubic(x)
        assert x.denominator%(2**(2*n+1))==2**(2*n)
        assert y.denominator%(2**(3*n+1))==2**(3*n)
        t=(y-7*x-920)/(8*x)
        w=x/8-4*t*t-7*t+11
        assert w*w==quartic(t)
        u,v=t.as_integer_ratio()
        A,B,R=normalized(u,v)
        assert len({a+b for a in A for b in B})==20 and B[0]>0
        gaps=[abs(x-y)for x in A for y in A if x!=y]
        assert min(z&-z for z in gaps)==1 and max(z&-z for z in gaps)==2**(n+10)
        yield u,v,A,B,R
        m=(3*x*x+450*x-12400)/(2*y)
        z=m*m-225-2*x
        y=m*(x-z)-y;x=z;n+=1

def cycle():
    p=971
    assert all(p%d for d in range(2,isqrt(p)+1))
    x=-35*pow(4,-1,p)%p
    y=7885*pow(8,-1,p)%p
    for t in (423,193,227,832,569,407,185,956,50):
        assert x*y%p and y*y%p==cubic(x)%p
        assert t==(y-7*x-920)*pow(8*x,-1,p)%p
        M=square_table(t,1)
        assert len({a%p for row in M for a in row}|{0})==21
        m=(3*x*x+450*x-12400)*pow(2*y,-1,p)%p
        w=(m*m-225-2*x)%p
        y=(m*(x-w)-y)%p;x=w
    assert (x,y)==(708,827)

def check():
    # Rectangle errors have degree at most four after setting v=1.
    for u in range(5):
        M=square_table(u,1)
        assert M[3][0]-M[0][0]==6350400*(u+2)*(2*u-3)*(3*u+4)
        assert M[1][0]-M[0][0]==-705600*(u-4)*(u-2)*(2*u+5)*(4*u+5)
    cycle()
    # Clearing x in the substitution gives a polynomial in x,t.
    for j in range(5):
        for x in range(4):
            w=F(x,8)-4*j*j-7*j+11
            y=(8*j+7)*x+920
            assert y*y-cubic(x)==-64*x*(w*w-quartic(j))
    f=family()
    u,v,A,B,R=next(f)
    assert (u,v)==(-29,16)
    assert R[0]==[600,8024,11976,13476,19524]
    for j in range(4):next(f)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required.")
    check()
    print("All identities verified.")
    count=int(sys.argv[1])if len(sys.argv)>1 else 1
    assert 0<=count<=6
    f=family()
    for _ in range(count):
        u,v,A,B,R=next(f)
        print((u,v),A,B)
        for z in R:print(z)
