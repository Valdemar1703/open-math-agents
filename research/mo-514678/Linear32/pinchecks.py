"""Arithmetic checks for FourPins.md. These do not replace the existence proof."""
from fractions import Fraction as F
from itertools import product
from math import lcm
from local32 import apply, check_transfer, residue, root, v2

def det(mat):return mat[0]*mat[3]-mat[1]*mat[2]
def parts(k):
    V=5**k
    lists=[]
    for i in range(k):
        start=w=5**i
        part=[]
        while True:
            part.append(w)
            w=2*w%V
            if w==start:break
        assert len(part)==4*5**(k-i-1) and part[-1]==(V+start)//2
        lists.append(part)
    p=[V-x for a in lists for x in a]
    q=[x for a in reversed(lists)for x in a]
    assert p[0]==V-1 and q[-1]==(V+1)//2 and p[-1]==2*V//5 and q[0]==V//5
    assert sorted(p)==sorted(q)==list(range(1,V))
    assert all(y in (2*x,2*x-V,10*x-4*V) for x,y in zip(p,p[1:]))
    assert all(y in (2*x,2*x-V) or (x%5==0 and 5*y==2*x-V) for x,y in zip(q,q[1:]))
    return len(p)+len(q)

def exterior(k):
    f=1 if k%2==0 else 5
    t=5**((k+1)//2);V=5**k
    assert t*t==f*V
    a=12*pow(t,-1,2048)%2048+2048
    b=337*pow(t,-1,9984)%9984+200*9984
    K=1000001**2
    B=10**100+17
    assert B%8==1 and B%5==2
    assert a*a>32*11 and F(b*b,312)>F(a*a,32)+10
    L=(F(1,2),-F(f*a*a,32),-F(7,2),-F(f*a*a,32))
    R=(F(625,312)-25,-F(f*b*b,312),F(625,312),-F(f*b*b,312))
    c,d=apply(L,1,V);D,C=apply(R,1,V)
    assert all(x.denominator==1 for x in (c,d,C,D))
    assert (c%32,d%32,C%32,D%32)==tuple(z%32 for z in (-4,-8,-362,-387))
    assert 4*4-4*8*c==(t*a)**2 and 25*25-4*78*C==(t*b)**2
    assert d==c-4 and D==C-25
    assert V<-c<-d<-C<-D<K*V
    assert det(L)==-F(f*a*a,8) and det(R)==F(25*f*b*b,312)
    return V,f,K,B,L,R,t%lcm(2048,9984)

def transfers(k):
    V,f,K,B,L,R,_=exterior(k)
    j=pow(V,-1,32)
    u=32+residue(B%32,K%32,2*f,(V-1)*j%32)
    v=96+residue(B%32,K%32,39*f,(V+1)//2*j%32)
    assert u%2 and v%2
    g=K*2*f*u*u;h=K*39*f*v*v
    A=tuple(map(F,(-2*B-4,2*B+4+2*g,-B,B+g)))
    Z=tuple(map(F,(-(B+1)//2,-(B+1)//2-h,-B+1,-B+1-2*h)))
    assert det(A)==-8*f*K*u*u and det(Z)==78*f*K*v*v
    assert [v2(det(X))for X in [L,A,Z,R]]==[1,3,1,-3]
    assert root(det(A)/det(L))>0 and root(det(R)/det(Z))>0
    check_transfer(L,A,1,V)
    check_transfer(Z,R,1,V,True)

def middle():
    H=(1,2,5,10,39,78,195,390)
    for h,hp in product(H,repeat=2):
        a=F(h,hp)*4**(v2(hp)>v2(h));j=(1-2*a)/5
        assert 2*a+5*j==1 and v2(a) in (0,1) and root(a*hp/h)>0
        assert 5*39%a.denominator==0
    R=2**30000;S=2**15000;T=5*8**2*4*2**10000
    assert 24*(20+10*S+2*(2+2*T*3441**2)*(1+S))<R

def main():
    if not __debug__:raise SystemExit("Assertions required.")
    middle()
    for k in range(1,9):assert parts(k)==2*(5**k-1)
    print("Both sweeps through 5^8, all 64 central slope tests and local lemma bound passed.")
    pairs=set()
    for k in range(1,1025):
        _,f,*_,t=exterior(k)
        assert (f,t) not in pairs
        pairs.add((f,t))
    assert (1,1) in pairs
    assert pow(5,512,lcm(2048,9984))==1
    print(len(pairs),"residue and parity pairs for both exterior caps passed.")
    for k in range(3,19):transfers(k)
    print("32 complete local transfer matrices at the two ends passed.")

if __name__=="__main__":main()
