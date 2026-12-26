"""An unsigned path in the nonmultiples of 32 of length at least
(337348351/646027200) N - 150 sqrt(N), with both endpoint pairs prescribed.
Run with standard Python and keep fourbands.py and thirteendata.py beside it.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import gcd,isqrt
from thirteendata import SPEC,START,JOIN,SKIP
from fourbands import row,extra2,extra4,SCALES,good,sq,prev
import fourbands

T=3_000_000
RATE=F(337348351,646027200)

def fourroot(s):
    if s*s%90!=79:return False
    q=(s*s-424)//15
    return q%36==7 and (5*q+8)%756 not in (43,511)

def endpoints(N):
    q1,q2,_,q8=fourbands.ends(N)
    B=(20*q2-32)//9
    s=isqrt(min(15*N//8,15*(B-17)//4)+424)
    while not fourroot(s):s-=1
    assert s>=0
    q4=(s*s-424)//15
    return q1,q2,q4,q8

def six(i):
    a,b,d,u,*_=SPEC[i]
    c=a+b
    A=(c,a,b,c,a,b)
    B=(c*u-a*d,a*u,b*u-a*d,c*(u+d),a*u+(a+c)*d,b*(u+2*d))
    return tuple((3*d*x,y)for x,y in zip(A,B))

def col(i,k):
    j,r=divmod(k,6)
    A,B=six(i)[r]
    return A,B+A*j

def denominators(i):
    a,b,d,_,r,*_=SPEC[i]
    return 6*d*r,3*d*(a+b)

def rootdata(i,right):
    p=SPEC[i][5+int(right)]
    A,B=col(i,p)
    C,H=JOIN[i+5][:2]if right else JOIN[i+4][-2:][::-1]
    M=H*A
    D4=C*C+4*H*B
    return p,C,M,D4

def boundary(i,right,X):
    p,C,M,D4=rootdata(i,right)
    z=4*M*X+D4
    s=isqrt(z.numerator//z.denominator)
    if not right and s*s<z:s+=1
    s+=(-1 if right else 1)*((s-C)%2)
    while (s*s-D4)%(4*M):s+=(-2 if right else 2)
    assert s>=0
    y=(s*s-D4)//(4*M)
    assert y<=X if right else y>=X
    return y

def limits(N,base):
    B=extra2(base[1])[-1]
    out=[]
    for i in range(len(SPEC)):
        P,Q=denominators(i)
        X=F(N,P)+5
        Y=F(N,Q)
        if i==7:Y=min(Y,F(B,192))
        Y-=5
        L=boundary(i,False,X);R=boundary(i,True,Y)
        out.append((L,R))
    return tuple(out)

def words(N,base,extra):
    yield from JOIN[0]
    for k,(d,q0,q1)in enumerate(zip(SCALES,START,base)):
        for q in range(q0,q1+1,6):
            yield from (extra2(q)if d==2 and q==q1 else row(d,q))
        if d==4:yield from extra4(q1)
        yield from JOIN[k+1]
    for i,(L,R) in enumerate(extra):
        if L>=R:yield from SKIP[i]
        else:
            c=six(i)
            for k in range(6*L+SPEC[i][5],6*R+SPEC[i][6]+1):
                j,t=divmod(k,6)
                a,b=c[t];yield a*j+b
        yield from JOIN[i+5]

def count(base,extra):
    k=sum(map(len,JOIN))+2+sum((q-s+6)//2 for q,s in zip(base,START))
    for (L,R),spec,skip in zip(extra,SPEC,SKIP):
        k+=6*(R-L)+spec[6]-spec[5]+1 if L<R else len(skip)
    return k

def exact(N,check=False,emit=False):
    assert N>960
    if N<T:
        w=fourbands.make(N)if N>=4492 else fourbands.oneband(N)
        n=len(w)
    else:
        base=endpoints(N)
        extra=limits(N,base)
        n=count(base,extra)
        w=words(N,base,extra)
    assert max(0,RATE*N-n)**2<=22500*N
    if check or emit:
        seen=bytearray(N+1) if check else None
        x=y=0
        if emit:print('[',end='')
        for k,z in enumerate(w):
            if k<2:assert z==(8,4)[k]
            if check:
                assert 1<=z<=N and z%32 and not seen[z]
                seen[z]=1
                if k>=2:assert sq(y*y+4*x*z)or sq(y*y-4*x*z)
            if emit:print((','if k else '')+str(z),end='')
            x,y=y,z
        if emit:print(']')
        assert k+1==n and (x,y)==(25,78)
    return n

def poly(x,y,z):
    a,b=x;c,d=y;e,f=z
    for s in (-4,4):
        A=c*c+s*a*e
        B=2*c*d+s*(a*f+b*e)
        C=d*d+s*b*f
        if sq(A)and sq(C)and B*B==4*A*C:return True
    return False

def ordinary_class(x):
    x%=96
    if x%32==0:return -1
    v=x&-x;u=(x//v)%6
    if v>=2 and u==1:return -1
    if v==1 and u==1 or v==16:return 0
    return 1

@lru_cache(maxsize=None)
def potential(A,B,d,part):
    # Test all possible residues of the endpoint forms on the original root classes.
    m,e,G=(1440,1129,720)if d==2 else (90,79,90)
    for r in range(G):
        if r*r%m!=e:continue
        for t in range(A):
            s=r+G*t
            if d==2:x=((s*s+71)//15,(s*s-25)//12)[part]
            else:x=((s*s-424)//15,(s*s-400)//3)[part]
            if (x-B)%A==0:return True
    return False

def upper_sqrt(x):
    assert x>=0
    r=isqrt(x.numerator*10**6//x.denominator)
    return F(r+1,1000)

def root_loss(i,right,denom):
    p,C,M,D4=rootdata(i,right)
    r=C%2
    roots=[s for s in range(M)if ((2*s+r)**2-D4)%(4*M)==0]
    assert roots
    G=max(y-x for x,y in zip(roots,roots[1:]+[roots[0]+M]))
    k2=F(G*G,M)
    alpha=F(D4,4*M)
    assert k2<=256 and -2<=alpha<=630
    return 2*upper_sqrt(k2*(F(1,denom)+(5+abs(alpha))/T))+(0 if right else k2/1700)

def check_tables():
    assert len(SPEC)==len(SKIP)==13 and len(JOIN)==18
    assert JOIN[0][:2]==(8,4) and JOIN[-1][-2:]==(25,78)
    assert all(good(v)for v in JOIN)
    assert all(good(JOIN[i+4][-2:]+skip+JOIN[i+5][:2])for i,skip in enumerate(SKIP))
    fixed=sum(JOIN+SKIP,())
    assert len(set(fixed))==len(fixed)
    assert all(1<=x<=5551 and x%32 for x in fixed)
    for i,(d,s)in enumerate(zip(SCALES,START)):
        assert s%6==1 and good(JOIN[i]+row(d,s)[:2])
        assert JOIN[i+1][:2]==fourbands.CAPS[i+1][:2]
        for x,y in zip(row(d,s),row(d,s+6)):
            assert all(z<x or (z-x)%(y-x)for z in fixed)
    assert (sum(START)-24)//2==914
    G=5670
    assert all(G*G%m==0 and 2*G%m==0 for m in (90,15*36,3*756))
    roots=[s for s in range(G)if fourroot(s)]
    assert len(roots)==68
    assert max(y-x for x,y in zip(roots,roots[1:]+[roots[0]+G]))==224
    assert F(2*224,15)**2*(F(15,8)+F(424,T))<42**2
    assert 20*33+1<9*74 and 42+F(5*33,9)<61
    assert F(5,8)-F(5*61,1700)>F(7,16)
    assert F(5,9)-F(74,1700)>F(1,2)
    assert T//1560-5-2>256
    cols=[];rate=F(15,32);loss=F(0)
    for i,spec in enumerate(SPEC):
        a,b,d,u,r,j,k=spec
        c=a+b
        P,Q=denominators(i)
        assert Q<P<=1560
        rate+=6*(F(1,Q)-F(1,P))
        loss+=F(64,1700)+6*(root_loss(i,False,P)+root_loss(i,True,Q))
        if i==7:
            assert Q==348 and F(5,9*192)>F(1,Q)
            loss+=F(6*74,192)
        w=six(i)
        assert 3*sum(B%2 for A,B in w)==12
        assert all(poly(col(i,p),col(i,p+1),col(i,p+2)) for p in range(6))
        assert poly((0,JOIN[i+4][-1]),col(i,j),col(i,j+1))
        assert poly(col(i,k-1),col(i,k),(0,JOIN[i+5][0]))
        for A,B in w:
            lo,hi=F(A,P),F(A,Q)
            assert F(1,12)<=lo<hi<=1 and 5*A+B>32 and 5*A>B
            residue={ordinary_class(x)for x in range(B,B+96,gcd(A,96))}
            assert -1 not in residue and (1 not in residue or lo>=F(1,2))
            if potential(A,B,2,0):assert lo>=F(1,2)
            if potential(A,B,2,1):assert i==7 and A==192 and B<5*192
            if lo<F(1,8)and potential(A,B,4,0):assert A==36 and B%36!=7
            if hi>F(7,16)and potential(A,B,4,1):assert A==756 and B%756 in (43,511)
            cols.append((A,B,lo,hi))
    for (a,b,l,h),(c,d,m,n)in combinations(cols,2):
        assert (b-d)%gcd(a,c) or h<=m or n<=l
    assert rate==RATE and loss<96
    assert F(6+33+61+5,2)+F(914,1700)+loss<150
    assert (RATE-F(15,32))**2*T<112**2
    print('All fixed words, row identities, residue checks, rational gap and count bounds passed.')
    print('Rate',rate,'additional loss bounded above by',loss)

if __name__=="__main__":
    if not __debug__:raise SystemExit('Assertions required.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('N',nargs='?',type=int)
    p.add_argument('--check',action='store_true',help='check every label')
    p.add_argument('--print-word',action='store_true',help='print the entire ordering')
    args=p.parse_args()
    if args.N is None:
        fourbands.verify()
        check_tables()
        for N in (961,T-1,T,10**7,10**8,10**9,10**12,10**24,10**100):
            print(N,exact(N,check=N<=T))
    else:
        n=exact(args.N,check=args.check,emit=args.print_word)
        if not args.print_word:print(n)
