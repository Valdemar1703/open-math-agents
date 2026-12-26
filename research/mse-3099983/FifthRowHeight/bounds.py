"""Exact integer height bounds using the lists from height.cpp."""
from math import lcm,gcd,isqrt,prod
from fractions import Fraction
from pair_local import records
def coefficients(b,z):
    W=[Fraction(1 if z is None else z[i]**5,prod(t-u for u in b if u!=t))
       for i,t in enumerate(b)]
    d=lcm(*(x.denominator for x in W))
    assert all((d*x).denominator==1 for x in W)
    W=[int(d*x) for x in W]
    g=gcd(*W)
    v=[w//g for w in W]
    assert v[0]>0
    if z is None:
        for i in range(4):assert sum(x*y**i for x,y in zip(v,b))==0
    else:
        for i in range(4):assert sum(Fraction(x*y,y**(2*i))for x,y in zip(v,z))==0
    return v
def log10(n):
    assert n>0
    lo,hi=0,n.bit_length()
    while hi>lo+1:
        k=(lo+hi)//2
        if 10**k<=n:lo=k
        else:hi=k
    return lo
def compute():
    L=[[]for i in range(5)]
    simple=[];scaled=[]
    with open('height_primes.txt') as f,open('height_aligned.txt')as a:
        for i,(_,b,r)in enumerate(records()):
            for j in range(5):
                p=list(map(int,next(f).split()))
                q=list(map(int,next(a).split()))
                assert sorted(set(p))==p and sorted(set(q))==q and set(q)<=set(p)
                w=prod(p)
                s=r[j][0]**2 if j<4 else 0
                low=w*w if j==4 else (w+s-1)//s
                co=coefficients(b,None if j==4 else r[j])
                C=sum(abs(x)*(1+isqrt(y-b[0]))for x,y in zip(co,b))
                u=prod(q)
                high=(u**(16 if j==4 else 8)+C*C-1)//(C*C)
                G=gcd(*(x for z in r for x in z))
                simple.append(low)
                L[j].append(high)
                scaled.append(high//(G*G))
                assert low>10**430 and high>10**1482*G*G
        assert i==425 and not f.read().strip() and not a.read().strip()
    print("Simple minimum exponent",log10(min(simple)))
    for j,d in enumerate(L):
        print("Anchor",j+1,"minimum and maximum exponents",log10(min(d)),log10(max(d)))
    print("Integer grid after scaling, minimum exponent",log10(min(scaled)))
if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required.")
    compute()
