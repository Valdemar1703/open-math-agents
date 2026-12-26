"""Independent deletions in a fixed signed ordering.
Only needs the companion bridge.py. All checks use integer arithmetic.
"""
from bridge import bridge
from math import isqrt
from itertools import count
import argparse

E=(8,4,25,78)

def good(w):
    return all((d:=y*y-4*x*z)>=0 and isqrt(d)**2==d for x,y,z in zip(w,w[1:],w[2:]))

def switch(w,used,start,width):
    for u in range(start+1,start+width+1):
        block=(2*u-4*w,u,w,w-u,-2*w-2*u)
        vals=set(map(abs,block))
        if len(vals)<5 or not vals.isdisjoint(used):continue
        if not all(x%32 for x in vals-{w}):continue
        assert good(block) and good(block[:2]+block[3:])
        return block
    raise AssertionError('No switch found.')

def append_switch(word,block,forbid,barrier):
    first=word[-2:];last=block[:2]
    z=bridge(first,last,set(forbid)-set(map(abs,first+list(last))),signed=True,avoid_through=barrier)
    word.extend(z[2:]);word.extend(block[2:])
    return z[2:-2]

def check(word,marks):
    assert good(word)and len(word)==len(set(map(abs,word)))
    assert set(marks)<=set(word)
    assert good([v for v in word if v not in marks])
    for m in range(2,7):
        assert good([v for v in word if v not in marks or v%m])
    indices=[i for i,v in enumerate(word)if v in marks]
    assert all(2<=j<len(word)-2 and good(word[j-2:j]+word[j+1:j+3])for j in indices)
    assert all(k-j>=5 for j,k in zip(indices,indices[1:]))

def finite(M,allmarks=False):
    assert M>=78
    T=[w for w in range(1,M+1)if w not in E and (allmarks or w%32)]
    k=len(T);reserved=set();blocks=[]
    for w in T:
        block=switch(w,reserved,3*M,32*k)
        blocks.append(block)
        reserved.update(map(abs,block[:2]+block[3:]))
    assert len(reserved)==4*k and min(reserved)>M and max(reserved)<=72*M
    word=list(E[:2])
    for block in blocks:
        new=append_switch(word,block,reserved,M)
        reserved.update(map(abs,new))
    a=word[-2:]
    end=bridge(a,E[2:],reserved-set(map(abs,a)),signed=True,avoid_through=M)
    word.extend(end[2:])
    assert word[:2]==[8,4] and word[-2:]==[25,78]
    assert set(v for v in word if abs(v)<=M)==set(T)|set(E)
    assert max(map(abs,word))<=2**546*M**7
    assert len(word)<=86*k+85
    check(word,set(T))
    return word,set(T)

def universal(steps,only_S=False):
    word=[8,4];used={8,4};marks=set();w=1
    for n in range(1,steps+1):
        while w in used or (only_S and w%32==0):w+=1
        block=switch(w,used,3*w+n*n,32*(len(used)+1))
        assert all(abs(x)>n*n for x in block[:2]+block[3:])
        new=append_switch(word,block,used|set(map(abs,block)),n*n)
        used.update(map(abs,new));used.update(map(abs,block));marks.add(w)
        assert len(used)==len(word)
    check(word,marks)
    if only_S:
        assert all(x%32 for x in word)
    else:
        z=[-v for v in reversed(word)]+[0]+word
        assert good(z)and len(set(z))==len(z)
        flexible=marks|{-x for x in marks}
        for m in range(2,8):
            assert good([v for v in z if v not in flexible or v%m in (0,1)])
        word=z;marks=flexible
    return word,marks

if __name__=="__main__":
    if not __debug__:raise SystemExit('Assertions required.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--finite',type=int)
    p.add_argument('--steps',type=int,default=80)
    p.add_argument('--only-S',action='store_true')
    p.add_argument('--print-word',action='store_true')
    args=p.parse_args()
    w,Z=finite(args.finite,not args.only_S)if args.finite else universal(args.steps,args.only_S)
    if args.print_word:print(w,sorted(Z))
    else:
        print('Length',len(w),'optional labels',len(Z),'largest magnitude',max(map(abs,w)))
        print('All checks passed.')
