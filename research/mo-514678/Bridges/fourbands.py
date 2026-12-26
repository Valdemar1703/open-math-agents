"""A pinned unsigned path using 15N/32 - O(sqrt(N)) labels of S_N.
Stand-alone exact arithmetic. Running without arguments checks the formulas.
"""
from math import gcd,isqrt
from itertools import combinations
import argparse,json

C0=(8,4,24,35,9)
C1=(2,1,15,36,132,112)
C2=(10,12,22,20,48,68,176,108)
C4=(40,3,54,216,66,472,456)
C8=(16,6,85,114,7,25,78)
CAPS=(C0,C1,C2,C4,C8)
SCALES=(1,2,4,8)

def sq(x):return x>=0 and isqrt(x)**2==x
def good(z):
    return all(sq(y*y-4*x*t) or sq(y*y+4*x*t)for x,y,t in zip(z,z[1:],z[2:]))

def prev(x,M,R):
    s=isqrt(x)
    while s*s%M!=R:s-=1
    assert s>=0
    return s
def ends(N):
    assert N>=4492
    r=prev(N//2+3,6,4)
    q1=r*r-3
    r=prev((20*N-53)//3,1440,1129)
    q2=(3*r*r+53)//80
    b=(20*q2-32)//9
    r=prev(min(15*N//8,15*(b-17)//4)+424,90,79)
    q4=(r*r-424)//15
    r=prev(3*N//16+10,18,13)
    q8=(r*r-10)//3
    assert q1>=61 and q2>=1123 and q4>=367 and q8>=205
    assert 4*(q4+4)<b
    return q1,q2,q4,q8

def row(d,q):
    return (2*d*q,d*(q+4),d*(q+2))

def extra2(q):
    return (4*q,16*(q+2)//9,(20*q-32)//9)

def extra4(q):return (q,5*q+8)

def make(N):
    limits=ends(N)
    p=list(C0)
    for d,Q,c in zip(SCALES,limits,CAPS[1:]):
        for q in range(61,Q+1,6):
            p.extend(extra2(q) if d==2 and q==Q else row(d,q))
        if d==4:p.extend(extra4(Q))
        p.extend(c)
    assert p[:2]==[8,4] and p[-2:]==[25,78]
    assert len(set(p))==len(p)==sum(limits)//2-75
    assert all(1<=x<=N and x%32 for x in p)
    assert good(p)
    return p

def oneband(N):
    assert N>=78
    Q=prev(N//2+3,6,4)**2-3
    assert Q>=13
    p=[8,4,12,55,43]
    for q in range(13,Q+1,6):p.extend(row(1,q))
    p.extend((2,1,10,11,18,7,25,78))
    assert good(p) and len(set(p))==len(p)==(Q+19)//2
    assert all(1<=x<=N and x%32 for x in p)
    return p

def verify():
    fixed=sum(CAPS,())
    assert len(fixed)==len(set(fixed))==33
    assert all(1<=x<=472 and x%32 for x in fixed)
    assert max(x for x in fixed if x%2)==85
    for d,c in zip(SCALES,CAPS):
        assert good(c+row(d,61)[:2])
    columns=[(a,b-a)for d in SCALES for a,b in zip(row(d,61),row(d,67))]
    for a,b in columns:
        assert a>0 and b>0 and a%gcd(b,32)
        assert all(x<a or (x-a)%b for x in fixed)
    assert all((a-c)%gcd(b,d) for (a,b),(c,d)in combinations(columns,2))

    # Each equality below is polynomial of degree at most two on its progression.
    for q in (61,67,73):
        assert (q+4)**2+4*(2*q)*(q+2)==(3*q+4)**2
        assert (q+2)**2+4*(q+4)*(2*q+12)==(3*q+14)**2
        assert (2*q+12)**2-4*(q+2)*(q+10)==8**2
        assert (q+2)**2+4*(q+4)*2==(q+6)**2
        a,b=extra4(q)
        assert (4*q+8)**2-4*(4*q+16)*a==8**2
        assert a*a+4*(4*q+8)*b==(9*q+16)**2
        assert b*b-4*a*40==(5*q-8)**2
    for q in (43,97,151):
        x,a,b=extra2(q)
        assert x*x-4*(2*q-8)*a==16*((q+8)//3)**2
        assert a*a+4*x*b==64*((7*q-4)//9)**2
        assert b*b+4*a*10==16*((5*q+28)//9)**2
        assert a==16*(5+6*((q-43)//54))
        assert b==4*(23+30*((q-43)//54))
    for M,R,g in [(6,4,4),(1440,1129,166),(90,79,44),(18,13,14)]:
        roots=[i for i in range(M) if i*i%M==R]
        assert max(y-x for x,y in zip(roots,roots[1:]+[roots[0]+M]))==g
    print('Fixed connectors, progression identities, initial columns and square-root gaps passed.')
    for N in list(range(4492,4520))+[5000,7500,10000,50000,100001,1000000]:
        p=make(N)
        assert 32*(len(p)+38*isqrt(N+1))>=15*N
        if N in {4492,10000,1000000}: print(N,ends(N),len(p))
    for N in (78,961,19937):oneband(N)
    print('Direct examples passed.')

if __name__=="__main__":
    if not __debug__:raise SystemExit('Assertions required.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('N',nargs='?',type=int)
    args=p.parse_args()
    if args.N is None:verify()
    else:print(json.dumps(make(args.N) if args.N>=4492 else oneband(args.N)))
