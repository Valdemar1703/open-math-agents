"""Numerical cross-check of the independent formulas used in the four-mask proof."""
from math import *
from random import Random
from itertools import combinations,combinations_with_replacement
from collections import defaultdict

def decompose(w):
    g=defaultdict(list)
    for x in range(1<<len(w)):
        s=sum(c for i,c in enumerate(w) if (x>>i)&1)
        g[s].append(x)
        if len(g[s])>4:return None
    return tuple(tuple(xs) for xs in g.values())

def fixed(F,n):
    pos=(1<<n)-1
    neg=(1<<n)-1
    for x in F:
        pos &= x
        neg &= ~x
    return pos.bit_count()-neg.bit_count(),pos.bit_count()+neg.bit_count()

def center(w,fs):
    n=len(w)
    r=1/n
    J=J2=pair=triple=loss=margin=0
    costs=[0]*3
    for F in fs:
        M=len(F)
        prob=M/(2**n)
        t=[2*x.bit_count()-n for x in F]
        m=[sum(1 if (x>>i)&1 else -1 for x in F)/M for i in range(n)]
        W=sum(x*x for x in m)
        U=sum(t)/M
        T2=sum(x*x for x in t)/M
        e=T2-n
        pair+=prob*M*(U*U+e-W)
        J+=prob*(U*U+e*log(M))
        for D in combinations(F,3):
            u,v=fixed(D,n)
            triple+=prob/M*(u*u-v)
        if M==3:margin+=prob*4/3*fixed(F,n)[1]
        if M==4:margin+=prob*(4*W-U*U)
        if M==2:loss+=prob*(.652*W+(log(2)-.652)*(n-T2))
        if M==4:loss+=prob*.088*W
        if M in (1,3):loss+=prob*max(.07*n,.088*W)
        z=[x/sqrt(n) for x in t]
        u,b,c,d=[sum(x**j for x in z)/M for j in range(1,5)]
        v=b-u*u
        L0=log(M)
        L2=L0*b-v
        L4=L0*d-3*d+4*u*c+3*b*b-6*u*u*b+2*u**4
        J2+=prob*(L4-6*L2+(3+2*r)*L0+6*r*(L2-L0))
    if abs(pair)>1e-10 or abs(triple)>1e-10 or margin<-1e-10 or loss>J+1e-10:
        raise ArithmeticError(w,pair,triple,margin,J,loss)
    if n>=4 and J2+(8-6*r)*J/n<2/3-2*r-1e-10:
        raise ArithmeticError(w,J2,J/n)
    return J/n,J2

def middle(F,n,x):
    s=x*x;r=1/n;k=x*sqrt(n)*tanh(x/sqrt(n))
    M=len(F);m=log(M)
    y=[x*(2*v.bit_count()-n)/sqrt(n) for v in F]
    v2=sum(z*z for z in y)/M
    v4=sum(z**4 for z in y)/M
    H=(m-1)*v2+(sum(y)/M)**2
    A=L0=L1=L2=V=0
    for t in (1,-1):
        a=[exp(z*t) for z in y]
        l=sum(a)
        u=sum(d*e*t for d,e in zip(a,y))/l
        for e,v in zip(a,y):
            z=v*t
            h=log(l/e)
            f=e/(2*M)
            A+=f
            L0+=f*h
            L1+=f*h*z
            L2+=f*h*z**2
            V+=f*(z-u)**2
    N=(s-r*k*k)*A+L2-V-2*(1-r)*k*L1+((1-r)*k*k-s)*L0
    N0=s*(1-m)+H
    c=-1.05;d=.3;eps=.002
    P=N-(1-2*s)*N0+c*s*(v2-s)+d*(v4-(3-2*r)*s*s)+eps*(sum(cosh(3*z) for z in y)/M-1-4.5*v2-25*s*s)
    P0=L2-V-H+d*v4+eps*(sum(cosh(3*z) for z in y)/M-1-4.5*v2)
    def check(r):
        P1=A-L0-2*(1-r)*L1+2*H-(1-m)+c*v2
        P2=(1-4*r/3)*L0-r*A+2*(1-m)-c-d*(3-2*r)-25*eps+2*r*min(0,L1)/3
        return P0+s*P1+s*s*P2
    bound=min(check(0),check(.2))
    if max(map(abs,y))<=4 and (P<bound-1e-10 or bound<0):
        raise ArithmeticError(n,F,x,P,bound)
    if P<=0:raise ArithmeticError(n,F,x,P)
    return N,N0,P

def check(w,fs,p,J0):
    q=1-p; n=len(w); h=p*q; g=q-p
    x=sqrt(n)*atanh(g)
    R=n*g*g/(4*h)
    J=Jrep=Nm=Pm=0
    for F in fs:
        K=[z.bit_count() for z in F]
        P=[p**k*q**(n-k) for k in K]
        P0=fsum(P)
        P1=fsum(v*(k/p-(n-k)/q) for k,v in zip(K,P))
        P2=fsum(v*(k*(k-1)/p**2-2*k*(n-k)/h+(n-k)*(n-k-1)/q**2) for k,v in zip(K,P))
        J+=h/n*(P1*P1/P0+P2*log(P0))
        if n>=5 and R>=.5:
            u=[a/P0 for a in P]
            rows=range(len(K))
            r=[.22-log(u[i])-sum(u[j]/(u[i]+u[j]) for j in rows if i!=j) for i in rows]
            A=sum(a*b for a,b in zip(u,r))
            D=sum(a*b*(k-n*p) for a,b,k in zip(u,r,K))/A
            loc=n*h*(1-A)+A*(D*D-g*D)
            if min(r)<.106 or A>.5:raise ArithmeticError(F,p,r,A)
            if R>=n/2 and len(F)>1 and D*D-g*D<-(n-2)*h-1e-10:
                raise ArithmeticError(F,p,D)
            for i,j in combinations(rows,2):
                b=2*u[i]*u[j]/(u[i]+u[j])
                d=(F[i]^F[j]).bit_count()
                v=K[i]-K[j]
                loc+=b*(v*v/4-h*d+g*g*d*(d-2)/4)+u[i]*u[j]*(r[i]*r[j]/A-1)*v*v
            if loc<-1e-10:raise ArithmeticError(F,p,loc)
            Jrep+=P0*loc/(n*h)
        if n>=5 and .024<=x*x<=.5:
            N,_,v=middle(F,n,x)
            Nm+=len(F)*N/2**n
            Pm+=len(F)*v/2**n
    if J<=0:raise ArithmeticError(w,p,J)
    if n>=4 and x*x<=min(.24*.24,(1/3-1/n)*2/11):
        z=4*h*cosh(x/sqrt(n))**n*J
        if z<(1-3.5*x*x)*J0+(1/3-1/n)*x*x-5.5*x**4-1e-10:
            raise ArithmeticError(w,p,J)
    errors=[]
    if n>=5 and R>=.5:
        errors.append(abs(Jrep-J))
    if n>=5 and .024<=x*x<=.5:
        z=x*x*4*h*cosh(x/sqrt(n))**n*J
        errors.append(abs(z-Nm))
        if Pm>Nm-(1-2*x*x)*x*x*J0+1e-10:raise ArithmeticError(w,p,Pm,Nm)
    return J,max([0]+errors)

def examples():
    yield (1,2,3,4,5,8,16,32,64,128)
    yield (1,-1,-1,-1,8)
    yield (1,-1,3,-3,9)
    rng=Random(519750)
    for n in range(1,7):
        for w in combinations_with_replacement(range(1,7),n):
            yield tuple(rng.choice((-1,1))*a for a in w)
    for n in range(6,11):
        for t in range(25):
            yield tuple(rng.choice((-1,1))*rng.randint(1,1+2**i) for i in range(n))

if __name__=="__main__":
    num=tri=hidden=cells=pairs=0
    worst=0
    least=1
    for w in examples():
        f=decompose(w)
        if not f:continue
        n=len(w)
        num+=1
        tri+=any(len(v)==4 for v in f)
        hidden+=any(len(v)==4 and len(set(x.bit_count() for x in v))>1 for v in f)
        a,b=center(w,f)
        for p in [.5,.0001,.02,.08,.15,.25]+[(1-tanh(t/sqrt(n)))/2 for t in [.10,.16,.22,.4,.6,.705,.71,1.,2.]]:
            v,e=check(w,f,p,a)
            worst=max(worst,e)
            least=min(least,v)
            cells+=len(f)
            pairs+=1
    print(dict(systems=num,quartets=tri,hidden_quartets=hidden,cells=cells,
          parameters=pairs,max_error=worst,min_normalized_curvature=least))
