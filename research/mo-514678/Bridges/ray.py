"""Finite prefixes of the infinite legal permutations in Bridge.md.
Uses the standalone bridge.py constructor."""
from bridge import bridge,v2
from fractions import Fraction as F
from math import isqrt
from itertools import count
import argparse

def square(n):
    return n>=0 and isqrt(n)**2==n

def prepare(pair,used):
    w=list(pair)
    for _ in range(2):
        x,y=w[-2:]
        a,b=v2(x),v2(y)
        j=-min(b,a//2)
        h=j+min(b,a+j)
        if b==a+j:
            # y / (2^j x) is an odd unit. Differ from it by 2 modulo 4.
            q=F(y,x)/F(2)**j
            residue=(q.numerator*pow(q.denominator,-1,4)+2)%4
            choices=count(residue,4)
        else:choices=count(1,2)
        for p in choices:
            t=F(2)**j*p
            z=abs(t*(y-t*x))
            assert z and z.denominator==1
            assert v2(z)==h+int(b==a+j)<=2
            v=z.numerator
            if v not in used:break
        used.add(v)
        w.append(v)
    return w

def all_bridge(first,last,forbidden):
    used=set(forbidden).union(first,last)
    x=prepare(first,used)
    y=prepare(last[::-1],used)
    z=bridge(x[-2:],y[-2:][::-1],used-set(x[-2:]+y[-2:]))
    return x[:-2]+z+y[:2][::-1]

def grow(steps,all_positive=False):
    word=[8,4]
    used=set(word)
    k=1
    for j in range(steps):
        targets=[]
        while len(targets)<2:
            if k not in used and (all_positive or k%32):targets.append(k)
            k+=1
        tail=word[-2:]
        op=all_bridge if all_positive else bridge
        w=op(tail,targets,used-set(tail))
        assert w[:2]==tail and w[-2:]==targets
        assert len(w)==len(set(w))
        assert used.isdisjoint(w[2:])
        used.update(w[2:])
        word.extend(w[2:])
    assert all(x in used for x in range(1,k)if all_positive or x%32)
    assert all(x>0 and (all_positive or x%32) for x in word)
    assert all(square(y*y-4*x*z)or square(y*y+4*x*z)for x,y,z in zip(word,word[1:],word[2:]))
    return word,k

def signed_center(word):
    out=word[:2]
    for v in word[2:]:
        x,y=out[-2:]
        out.append(v if square(y*y-4*x*v)else -v)
    z=[-v for v in reversed(out)]+[0]+out
    assert len(z)==len(set(z))
    assert all(square(y*y-4*x*t)for x,y,t in zip(z,z[1:],z[2:]))
    return z

if __name__=="__main__":
    if not __debug__:raise SystemExit('Assertions required.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--steps',type=int,default=32)
    p.add_argument('--all-positive',action='store_true')
    p.add_argument('--signed',action='store_true')
    p.add_argument('--print-word',action='store_true')
    args=p.parse_args()
    w,k=grow(args.steps,args.all_positive or args.signed)
    if args.signed:w=signed_center(w)
    if args.print_word:print(w)
    else:
        print('Length',len(w),'covered through',k-1,'largest magnitude',max(map(abs,w)))
        print('All labels and turns passed.')
