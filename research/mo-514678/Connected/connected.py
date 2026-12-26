"""Verify or construct a single exact local switch on the nonmultiples of 32.

Usage
  python connected.py
  python connected.py N w [extra_forbidden_labels...]
Requires exact_switch.py and connected.json in the same directory.
"""
from pathlib import Path
from math import isqrt
from itertools import combinations
from functools import lru_cache
import argparse
import json
from exact_switch import CAPS,good,low

STEP=1056
FORBIDDEN=2500000
X=(18,5)
BROAD=1

@lru_cache(maxsize=1)
def data():
    obj=json.loads(Path(__file__).with_name('connected.json').read_text())
    types=[tuple(tuple(map(tuple,word)) for word in pair)for pair in obj['templates']]
    direct={int(w):tuple(tuple(row) for row in pair)for w,pair in obj['finite'].items()}
    cases={w:(i,u)for w,i,u in obj['cases']}
    assert len(cases)==len(obj['cases'])
    return types,direct,cases

def square(n):
    return n>=0 and isqrt(n)**2==n

def formal_turn(x,y,z):
    a,b=x
    c,d=y
    e,f=z
    for s in (-4,4):
        A=c*c+s*a*e
        B=2*c*d+s*(a*f+b*e)
        C=d*d+s*b*f
        if square(A) and square(C) and B*B==4*A*C:
            return True
    return False

def check_type(pair):
    p,q=pair
    assert 4<=len(p)<=32 and len(p)+1==len(q)
    assert p[:2]==q[:2] and p[-2:]==q[-2:]
    assert len(set(q))==len(q) and set(q)==set(p)|{X}
    for path in pair:
        assert all(formal_turn(*z)for z in zip(path,path[1:],path[2:]))

def value(pair,u,v):
    return tuple(tuple(abs(a*u+b*v)for a,b in word)for word in pair)

def check_special(pair,N,w,F=()):
    a,b=pair
    assert len(a)+1==len(b)==len(set(b)) and 4<=len(a)<=32
    assert a[:2]==b[:2] and a[-2:]==b[-2:]
    assert set(a)|{w}==set(b) and w not in a
    assert CAPS.isdisjoint(b) and set(F).isdisjoint(b)
    assert good(a) and good(b)
    assert all(1<=x<=N and x%32 for x in b)

def nowhere_zero(a,b):
    # No nonnegative integer t with a+b*t=0.
    return a!=0 and (b==0 or a*b>0 or a%b!=0)

def forever(pair,w,u):
    v,r=divmod(w-18*u,5)
    assert not r
    check_special(value(pair,u,v),max(w,961),w)
    if w<961:return
    forms=[(a*u+b*v,32*a+96*b)for a,b in pair[1]]
    for x,y in forms:
        assert x%32 and not y%32 and abs(x)<=w and abs(y)<=STEP
        for c in CAPS:
            assert nowhere_zero(x-c,y) and nowhere_zero(x+c,y)
    for (x,y),(a,b) in combinations(forms,2):
        assert nowhere_zero(x-a,y-b) and nowhere_zero(x+a,y+b)

def check_broad(pair):
    p,q=pair
    assert len(p)==31
    # Positive normalized parameter u, ratio 2 < v/u < 11/5.
    # Values at the endpoints after multiplying by 5 and dividing by u.
    labels=[(5*x+10*y,5*x+11*y)for x,y in q]
    def distinct(a,b):
        return a*b>=0 and (a or b)
    for (a,b),(x,y) in zip(labels,q):
        assert a*b>0 and min(abs(a),abs(b))>=3
        assert abs(a)<=140 and abs(b)<=145
        if (x,y)!=X:assert 5*x!=18*y
    for (a,b),(c,d) in combinations(labels,2):
        assert distinct(a-c,b-d) and distinct(a+c,b+d)
    counts=[]
    for w in range(1,32):
        count=0
        for u in range(32):
            # 13 is the inverse of 5 modulo 32.
            v=13*(w-18*u)%32
            if all((a*u+b*v)%32 for a,b in q):count+=1
        counts.append(count)
    assert min(counts)>=7
    # 7*(3*FORBIDDEN/(10*129920)-161/160) > 31.
    assert 7*(3*FORBIDDEN*160-161*10*129920)>31*160*10*129920
    return counts

def build(N,w,F=()):
    F=set(F)
    assert N>960 and 1<=w<=N and w%32 and w not in CAPS|F and FORBIDDEN*len(F)<=N
    types,direct,cases=data()
    if 10*w<=3*N:
        pair=low(w,N,CAPS|F)
    elif F:
        for u in range(w//29+1,(w-1)//28+1):
            v,r=divmod(w-18*u,5)
            if r:continue
            pair=value(types[BROAD],u,v)
            if all(x%32 for x in pair[1]) and F.isdisjoint(pair[1]):break
        else: raise AssertionError('No valid parameter found')
    elif w in direct:
        pair=direct[w]
    else:
        start=w if w<961 else 961+(w-961)%STEP
        if start in direct:start+=STEP
        i,u=cases[start]
        t,r=divmod(w-start,STEP)
        assert not r and t>=0
        u+=32*t
        v,r=divmod(w-18*u,5)
        assert not r
        pair=value(types[i],u,v)
    check_special(pair,N,w,F)
    return pair

def verify():
    types,direct,cases=data()
    assert STEP==18*32+5*96
    for word in types:check_type(word)
    counts=check_broad(types[BROAD])
    print(len(types),'template pairs. Minimum admissible parameter residues:',min(counts))
    for w,pair in direct.items():
        assert w>=289 and w%32
        check_special(pair,max(w,961),w)
    for w,(i,u) in cases.items():
        assert w>=289 and w%32 and 0<=i<len(types)
        forever(types[i],w,u)
    # Finite cases and step-1056 progressions completely cover the high range.
    for w in range(289,961+STEP):
        if not w%32:continue
        if w in direct:
            assert w<961 or w+STEP in cases
        else:assert w in cases
    assert len({w%STEP for w in cases if w>=961})==1023
    print(len(direct),'direct cases,',sum(w<961 for w in cases),'other finite cases,',
          sum(w>=961 for w in cases),'infinite progressions.')
    for N in [961,2273,10**18]:
        for w in range(N-960,N+1):
            if w%32 and w not in CAPS:build(N,w)
    for w in range(5000001,5000032):
        if w%32:build(5000032,w,{w-1,1234567})
    print('All checks passed.')

if __name__=="__main__":
    if not __debug__: raise SystemExit('Assertions required.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('args',type=int,nargs='*')
    args=parser.parse_args().args
    if not args: verify()
    elif len(args)>=2:print(json.dumps(build(args[0],args[1],args[2:])))
    else: raise SystemExit('Supply both N and w.')
