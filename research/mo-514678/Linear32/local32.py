"""Exact local checks for the 2-adic extension in README.md.
The real, weak approximation and local lemma arguments are mathematical.
"""
from fractions import Fraction as F
from math import isqrt
from bridge import v2,normalize,core
from itertools import product

def oddunit(x):return x and v2(x)==0
def residue(B,K,h,r):
    for u in range(1,32):
        if v2(u)!=int(h in (2,6) and r%4==2):continue
        b=B*r+K*h*u*u
        rows=[(2*b+4*r,b),(-b-r,-2*b+2*r)]
        if all(x%32 and y%32 and (v2(x),v2(y))!=(4,4)for x,y in rows):
            return u
    raise AssertionError((B,K,h,r))

def mul(P,Q):
    a,b,c,d=P;e,f,g,h=Q
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
def inv(P):
    a,b,c,d=P
    z=a*d-b*c
    return d/z,-b/z,-c/z,a/z
def apply(P,x,y):
    a,b,c,d=P
    return a*x+b*y,c*x+d*y
def scaled(k,P):
    return tuple(k*v for v in P)
def step(t):
    return F(0),F(1),-t*t,t

def ULocal(k):return k*k,F(0),F(0),F(1)
def LLocal(k):return k*k,F(0),1-k*k,F(1)
def H(z):return F(1),F(0),z,F(1)
def check_moves(x,y):
    x=F(x);y=F(y)
    change=(1/x,-1/y,F(0),1/y)
    for k in (F(-3),F(-1,3),F(2),F(-14),F(1,2),F(-11,2)):
        upper=oddunit(k)
        if upper:s=y/((1+k)*x)
        else:s=(1+k)*y/(k*x)
        seq=(k*s,s,s)if upper else(s,s,k*s)
        w=[x,y];P=H(0)
        for t in seq:
            P=mul(step(t),P)
            w.append(t*(w[-1]-t*w[-2]))
        assert list(map(v2,w))==([0,1,3,3,4]if v2(k)==-1 else [0,1,0,0,1])
        assert w[-2:]==[-s**3*x,-s**3*y]
        key=ULocal(k)if upper else LLocal(k)
        assert mul(mul(change,P),inv(change))==scaled(-s**3,key)
    # Residual solver at the identity, with c=17, r=4 in Section 2.
    c=F(17);r=F(4)
    h=(c*c-1)/r
    specs=[(True,F(1),r),(False,F(1),h),(True,c,-r),(False,1/c,-h/(c*c))]
    w=[x,y]
    for upper,p,b in specs:
        q=p/3
        assert v2(q)==0 and v2(1-q)==1
        s=F(1)if upper else next(F(i)for i in [1,3]if 9*w[-1]!=6*i*w[-2] and v2(9*w[-1]-6*i*w[-2])==2)
        t=(1-q)/(b+2*q*q/s)if upper else (b+6*q*q*s)/(q*(1-q))
        assert oddunit(t)
        for ratio,a in ((F(3),s),(q,t)):
            seq=(ratio*a,a,a)if upper else(a,a,ratio*a)
            for u in seq:
                w.append(u*(w[-1]-u*w[-2]))
                assert 0<=v2(w[-1])<=2
        assert tuple(map(v2,w[-2:]))==(0,1)
    assert w[-2]*y==w[-1]*x

def root(x):
    a,b=x.numerator,x.denominator
    r=F(isqrt(a),isqrt(b))
    assert r*r==x
    return r

def trace(word,units):
    P=H(0)
    for x,y,z in zip(word,word[1:],word[2:]):
        d=root(y*y-4*x*z)
        t=next(t for t in ((y+d)/(2*x),(y-d)/(2*x))
               if t and (v2(t)==0 if units else -4<=v2(t)<=1))
        P=mul(step(t),P)
    assert apply(P,*word[:2])==tuple(word[-2:])
    return P

def local_transfer(B,K,h,r,a,j,hp):
    rp=int(a*r+j)
    assert rp==a*r+j
    u=residue(B%32,K%32,h,r%32)+32
    v=residue(B%32,K%32,hp,rp%32)+64
    b=K*h*u*u;d=K*hp*v*v
    first=tuple(map(F,(-B-1,-b,-2*B+2,-2*b)))
    last=tuple(map(F,((2*B+4)*a,(2*B+4)*j+2*d,B*a,B*j+d)))
    check_transfer(first,last,r,1)

def check_transfer(first,last,w,V,external=False):
    T=mul(last,inv(first))
    p=tuple(int(x)for x in apply(first,w,V))
    q=tuple(int(x)for x in apply(last,w,V))
    assert apply(first,w,V)==p and apply(last,w,V)==q
    assert min(v2(x)for x in T if x)>=-5
    assert abs(v2(root(T[0]*T[3]-T[1]*T[2])))<=2
    assert apply(T,*p)==q
    aa,P=normalize(p,(0,1))
    bb,Q=normalize(q[::-1],(1,0))
    assert aa==bb==1
    if external and len(Q)==2:
        for i in range(3): Q.append(Q[-1]-Q[-2])
        assert list(map(v2,Q))==[1,0,0,1,0]
    A=trace(P,False)
    D0=trace(Q,False)
    D=D0[3],D0[2],D0[1],D0[0]
    x,y=Q[-1],Q[-2]
    cw,_,lambda0=core(*P[-2:],x,y)
    C=trace(P[-2:]+cw,True)
    G=scaled(lambda0**3,mul(mul(mul(D,T),inv(A)),inv(C)))
    trans=(F(1,x),-F(1,y),F(0),F(1,y))
    g=mul(mul(trans,G),inv(trans))
    assert g[1]==0 and g[3]==1
    k=root(g[0]);z=g[2]-1+k*k
    assert abs(v2(k))<=22 and (not z or v2(z)>=-46)
    S=F(1,2**60)
    a0=(S+z/(8*S))/2
    b0=3*(S-z/(8*S))/2
    ops=[]
    def LL(t):
        j=v2(t)
        if j==0:
            ops.extend([(False,2*t),(False,F(1,2))])
        else:
            p=F(2)**(1 if j>0 else -1)
            ops.extend([(False,p)]*(abs(j)-1)+[(False,t/p**(abs(j)-1))])
    LL(a0);ops.append((True,F(-3)));LL(F(1,3));LL(1/a0)
    LL(b0);ops.append((True,F(-1,3)));LL(F(3));LL(1/b0)
    LL(k)
    assert len(ops)<=272
    correction=H(0)
    for upper,t in ops:
        s=F(y,x)/(1+t)if upper else (1+t)*F(y,x)/t
        seq=(t*s,s,s)if upper else (s,s,t*s)
        block=H(0)
        vals=[x,y]
        for u in seq:
            assert -4<=v2(u)<=4
            block=mul(step(u),block)
            vals.append(u*(vals[-1]-u*vals[-2]))
        assert all(0<=v2(w)<=4 for w in vals)
        correction=mul(scaled(-1/s**3,block),correction)
    assert correction==G

def verify():
    cases=0
    for B,K,h,r in product(range(1,32,8),range(1,32,2),(1,2,3,6),range(32)):
        residue(B,K,h,r);cases+=1
    print(cases,'switch residue classes passed.')
    assert mul(LLocal(F(1,3)),ULocal(F(-3)))==H(F(8))
    assert mul(LLocal(F(3)),ULocal(F(-1,3)))==H(F(-8,9))
    for z in [F(0),F(1),F(7,2**46),F(-345,64),F(2**300,7)]:
        T=F(1,2**60)
        a=(T+z/(8*T))/2;b=(T-z/(8*T))/2
        assert v2(a)==v2(b)==-61
        def conjugate(h,t):return mul(mul(LLocal(1/t),H(h)),LLocal(t))
        assert mul(conjugate(F(8),a),conjugate(F(-8,9),3*b))==H(z)
    for x,y in product(range(1,32,2),range(2,64,4)):
        check_moves(x,y)
    print('Stabilizers, square difference, and residual identity checks passed.')
    for h in (1,2,3,6):
        for a,j in [(1,1),(2,0),(2,-1),(6,-3),(F(2,3),F(-1,3))]:
            n={1:1,2:2,6:6,F(2,3):6}[a]*h
            hp=next(t for t in (1,2,3,6)if t*isqrt(n//t)**2==n)
            for r in (2,5,8,11):
                local_transfer(10065,13,h,r,F(a),F(j),hp)
    print('Eighty full local correction matrices passed.')
    m=4+12+(4*61+6+22)*3+24+4
    Hmax=4*m+1
    assert (m,Hmax)==(860,3441)
    assert 8*m+820<10000
    R=2**30000;S=2**15000;T=64*2**10000
    assert 24*(20+10*S+2*(2+2*T*Hmax**2)*(1+S))<R
    print('Uniform move, precision and probabilistic bounds passed.')
    for k in range(1,11):
        V=3**k;parts=[]
        for i in range(k):
            first=3**i;w=first;a=[]
            while True:
                a.append(w);w=(2*w)%V
                if w==first:break
            assert a[-1]==(V+first)//2
            parts.append(a)
        p=sum(reversed(parts),[]);q=sum(parts[1:],[])
        assert sorted(p)==list(range(1,V))
        assert len(set(q))==len(q)
        sweep=p+q
        assert len(sweep)==4*V//3-2 and sweep[0]==V//3 and sweep[-1]==2*V//3
        assert all(y in (2*x,2*x-V,6*x-3*V) or 3*y==2*x-V and x%3==0 for x,y in zip(sweep,sweep[1:]))
    for k in range(15,100):
        V=3**k;e=6+k%3;s=3**((k-e)//3)
        low=(8,4,25,78,8*s**3,4*s**3,25*s**3,78*s**3,s*(8*s+4),s*(25+78*s))
        assert all(x%32 for x in low)and len(set(low))==10 and max(low)<V//3
    print('Additional descending and ascending sweeps and ten outer magnitudes passed.')

if __name__=="__main__":
    if not __debug__:raise SystemExit('Assertions required.')
    verify()
