"""Finite verifications and an explicit example for Narrow.md. Uses bridge.py."""
from fractions import Fraction as F
from itertools import combinations
from math import gcd,isqrt
from bridge import bridge,v2

def reductions():
    for p,r,target in [(5,2,(2,4,1,3,4)),(11,4,(7,3,9,2,18))]:
        a=r*r%p
        b=(r-2*pow(r,-2,p))%p
        c=(2+2*pow(r,-3,p)-2*pow(r,-6,p))%p
        L=(-4*r-2*b*c)%p
        K=(4*r**3-c*c)%p
        A=(4*b*b-16*a*c)%p
        B=(8*a*(4*b*L-8*a*K))%p
        C=(8*a*L)**2%p
        disc=(A*A*B*B-4*B**3-4*A**3*C-27*C*C+18*A*B*C)%p
        n=1+sum((y*y-x**3-A*x*x-B*x-C)%p==0 for x in range(p)for y in range(p))
        assert (A,B,C,disc,n)==target
        print('prime',p,'cubic coefficients',A,B,C,'discriminant',disc,'points',n)
    r=3
    k=((r**12-2*r**6-r**3+1)*pow(r**4*(2*r**6+r**3-2),-1,8))%8
    assert k==7 and (r*r-k)%8==2 and (r+k*k)%8==4

def square(n):
    return n>=0 and isqrt(n)**2==n
def good(w):
    return all(square(b*b-4*a*c)or square(b*b+4*a*c)for a,b,c in zip(w,w[1:],w[2:]))
def identity(x,y,z,plus=False):
    a,b=x;c,d=y;e,f=z
    for s in ((4,)if plus else (-4,4)):
        A=c*c+s*a*e
        B=2*c*d+s*(a*f+b*e)
        C=d*d+s*b*f
        if square(A)and square(C)and 4*A*C==B*B:return True
    return False

def example():
    W=(119,69,110)*2
    B=(8041,7941,3190,35791,15525,29350)
    A=tuple(186*x for x in W)
    def col(k):
        j,r=divmod(k,6)
        return A[r],B[r]+j*A[r]
    def at(j,k):
        a,b=col(k);return a*j+b
    for i in range(6):
        assert identity(col(i),col(i+1),col(i+2),True)
        assert v2(B[i])<=1 and B[i]%2==int(i%3!=2)
        if i%3==2:
            assert A[i]%12==0 and B[i]%12==10
    for i,k in combinations(range(6),2):
        assert (B[i]-B[k])%gcd(A[i],A[k])
    C=3726;D=34986;H=B[1]+C;K=B[3]+D
    assert identity((0,C),col(1),col(2))
    assert identity(col(2),col(3),(0,D))
    assert len({H,C,D,K,8,4,25,78})==8
    left=bridge((8,4),(H,C),{D,K,25,78})
    right=bridge((D,K),(25,78),set(left))
    fixed=left+right
    N=10**100
    def cut(i,c,h,t):
        return (2*B[i]+c)*t+A[i]*h*t*t
    def place(i,c,h,lo):
        limit=N//(2*min(A))+1 if lo else (N-max(B))//max(A)
        q=isqrt(limit//(A[i]*h))
        if lo:
            while cut(i,c,h,q)<limit:q+=1
        else:
            while cut(i,c,h,q)>limit:q-=1
        j=cut(i,c,h,q)
        assert square(c*c+4*h*at(j,i))
        return j
    L=place(1,C,H,True)
    R=place(3,D,K,False)
    assert L<R and max(fixed)<N//2
    assert all(N//2<at(L,k)<=at(R,k)<=N for k in range(6))
    assert good(left+[at(L,1),at(L,2)])
    assert good([at(R,2),at(R,3)]+right)
    print('Example with slopes (119,69,110) and its fixed connectors passed.')
    print('Leading coefficient in upper half',6*(F(1,max(A))-F(1,2*min(A))))
if __name__=="__main__":
    if not __debug__:raise SystemExit('Assertions required.')
    reductions()
    example()
