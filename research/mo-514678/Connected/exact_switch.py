"""Exact endpoint-preserving switches for the nonmultiples-of-32 problem.

No third-party packages are used. Standard assertions are required.
"""
from math import isqrt
from itertools import chain
from collections import Counter

CAPS = {4,8,25,78}

def turn(a,b,c):
    return any(z>=0 and isqrt(z)**2==z for z in (b*b-4*a*c,b*b+4*a*c))

def good(w):
    return all(turn(*t) for t in zip(w,w[1:],w[2:]))

def high_labels(u,v):
    a,b,d,e = 2*v+9*u, 3*v+9*u, 2*v, 3*v+18*u
    return (a,b,v,u,v+u,v+2*u,d,e)

def high(w,u):
    v,r=divmod(w-18*u,5)
    assert not r
    s=high_labels(u,v)
    return tuple(map(abs,s))

def sample_u(w):
    if w<715:
        n=max(w,961)
        for u in range(1,31):
            if (w-18*u)%5: continue
            s=high(w,u)
            if (max(s)<=n and 5*max(s[2:6])<=n and all(x%32 for x in s)
                and len(set(s+(w,)))==9 and CAPS.isdisjoint(s)):
                return u
    else:
        for u in range(1,19):
            v,r=divmod(w-18*u,5)
            if not r and u not in CAPS and all(x%32 for x in high_labels(u,v)):
                return u
    raise AssertionError(w)

def low(w,N,excluded):
    for k in range((4*w-N+1)//2,1+(N-2*w)//2):
        s=tuple(map(abs,(4*w-2*k,k,w-k,2*w+2*k)))
        if all(x%32 for x in s) and len(set(s+(w,)))==5 and excluded.isdisjoint(s):
            return s, s[:2]+(w,)+s[2:]
    raise AssertionError((w,N))

def check(N,w,F,before,after):
    assert len(before)==len(after)<=5
    for a,b in zip(before,after):
        assert len(a)>=4 and len(b)>=4
        assert a[:2]==b[:2] and a[-2:]==b[-2:]
        assert good(a) and good(b)
    x=list(chain.from_iterable(before))
    y=list(chain.from_iterable(after))
    assert len(set(x))==len(x)<=24
    assert len(set(y))==len(y)==len(x)+1
    assert w not in x and set(x)|{w}==set(y)
    assert all(1<=t<=N and t%32 for t in y)
    assert (CAPS|set(F)).isdisjoint(y)

def construct(N,w,F=()):
    F=set(F)
    assert N>960 and 1<=w<=N and w%32 and w not in F|CAPS and 125000*len(F)<=N
    if 10*w<=3*N:
        a,b=low(w,N,F|CAPS)
        result=[a],[b]
    else:
        u0=sample_u(w)
        z=next(h for j in range(8*len(F)+1)
                  for h in [high(w,u0+160*j)] if F.isdisjoint(h))
        before,after=[z],[z[:2]+(w,)+z[-2:]]
        excluded=F|CAPS|{w}|set(z)
        for t in z[2:6]:
            a,b=low(t,N,excluded)
            excluded.update(a)
            before.append(a)
            after.append(b)
        result=before,after
    check(N,w,F,*result)
    return result

def algebra(w,k):
    a,b,d,e=4*w-2*k,k,w-k,2*w+2*k
    paths=[((a,b,w,d,e),(1,-1,1),(4*w-k,w-2*k,3*w+k)),
           ((a,b,d,e),(1,1),(4*w-3*k,w+3*k))]
    u,v=w,k
    a,b,_,_,_,_,d,e=z=high_labels(u,v)
    paths.extend([((a,b,5*v+18*u,d,e),(1,1,1),(7*v+27*u,7*v+18*u,8*v+36*u)),
                  (z,(-1,1,1,1,1,1),(v+9*u,v+6*u,2*v+u,v+3*u,3*v+2*u,4*v+12*u))])
    for p,s,r in paths:
        assert len(p)==len(s)+2==len(r)+2
        for i,j,k,t,d in zip(p,p[1:],p[2:],s,r):
            assert j*j+t*4*i*k==d*d

def verify():
    # Vanishing at these three points determines each homogeneous quadratic.
    for p in ((1,0),(0,1),(1,1)): algebra(*p)
    # This is the entire finite search used by the theorem.
    small={w:sample_u(w) for w in range(289,715) if w%32}
    residues={w:sample_u(w+800) for w in range(160) if w%32}
    assert max(small.values())<=30
    assert max(residues.values())<=18
    print('All identities passed.',len(small),'small values,',len(residues),'residues.')
    # Extra end-to-end examples, independently checking the selected labels.
    for w in range(1,962):
        if w%32 and w not in CAPS: construct(961,w)
    for w in range(1,161):
        if w%32:
            u=600000+w
            forced={high(u,sample_u(u)+160*j)[2] for j in range(4)}
            construct(600160,u,forced)
    print('All eligible values at N=961 and 155 large examples with forbidden labels passed.')

if __name__=="__main__":
    if not __debug__: raise SystemExit('Assertions required.')
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('args',type=int,nargs='*',help='N w [forbidden labels]')
    args=parser.parse_args().args
    if not args: verify()
    elif len(args)>=2:
        print(construct(args[0],args[1],args[2:]))
    else: raise SystemExit('Supply both N and w.')
