"""Print a legal segment, or its length and four stopping parameters.
Python 3.10+ without -O. All computations use exact integers.
"""
import argparse
import json
from math import isqrt

def turn(a,b,c):
 for x in (b*b-4*a*c,b*b+4*a*c):
    if x>=0 and isqrt(x)**2==x:return True
 return False
def row(d,q):return (2*d*q,d*(q+4),d*(q+2))
C0=(8,4,24,35,9)
C1=(2,1,15,36,132,112)
C2=(10,88,18,31,20,84,104,188,180)
C4=(40,48,216,120,50,280,264)
C8=(16,6,45,66,17,25,78)
Starts=[(1,61),(2,61),(4,49),(8,37)]

def choose(limit,period,roots):
    # Largest permissible root not exceeding the square root of limit.
    t=isqrt(limit)
    return max(t-(t-r)%period for r in roots)

def ends(n):
    if n<=960:raise ValueError("n must exceed 960")
    s=choose(n//2+3,6,(2,4))
    q1=s*s-3
    r=choose((440*n-2591)//9,5280,(171,501,1611,1941,3339,3669,4779,5109))
    b=(r*r-29241)//10560
    q2=151+54*b
    m=min(n,584+240*b)
    t=choose(15*m//8+49,90,(8,28,62,82))
    q4=(t*t-49)//15
    u=choose(3*n//16+10,18,(7,11))
    q8=(u*u-10)//3
    assert min(q1-61,q2-151,q4-49,q8-37)>=0
    assert q2%54==43 and q1%6==q4%6==q8%6==1
    assert (q2-151)//54==b and 4*(q4+4)<332+120*b
    assert s*s==q1+3 and r*r==29241+10560*b
    assert t*t==15*q4+49 and u*u==3*q8+10
    assert max(2*q1,4*q2,8*q4,16*q8)<=n
    length=(q1+q2+q4+q8)//2-56
    assert n<=5*length and 15*n<=32*(length+89*isqrt(n))
    return q1,q2,q4,q8

def make(Q):
    q1,q2,q4,q8=Q
    z=list(C0)
    for (d,q),x,cap in zip(Starts,Q,[C1,C2,C4,C8]):
        for t in range(q,x+1,6):
            if d==2 and t==x:z.extend((4*x,16*(x+2)//9,(20*x-32)//9))
            else:z.extend(row(d,t))
        if d==4:z.extend([x,5*x+8])
        z.extend(cap)
    assert len(set(z))==len(z)==sum(Q)//2-56
    assert all(x>0 and x%32 for x in z)
    assert z[:2]==[8,4] and z[-2:]==[25,78]
    assert all(turn(*s) for s in zip(z,z[1:],z[2:]))
    return z

def word(n):
    p=make(ends(n))
    assert max(p)<=n
    return p

def parameters(n):
    q=ends(n)
    return dict(n=n,stops=q,length=sum(q)//2-56,required=n-n//32)

def check():
    prev=None
    for n in range(961,31001):
        q=ends(n)
        if q!=prev:word(n)
        prev=q
    for k in range(3,76):
        for i in [-1,0,1]:
            ends(10**k+i)
    for n in [961,1000,4492,10000,100000,1000000]:
        p=word(n)
        print(parameters(n))
    print("All checks passed.")

if __name__=="__main__":
    if not __debug__:raise SystemExit("Run without -O.")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",type=int,nargs="?")
    p.add_argument("--word",action="store_true",help="Print the entire path.")
    args=p.parse_args()
    if args.n is None:check()
    else:print(json.dumps(word(args.n) if args.word else parameters(args.n)))
