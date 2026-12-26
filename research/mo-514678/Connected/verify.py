"""Stand-alone verification of the stronger connected-switch bound, using connected.json."""
from pathlib import Path
import json
from itertools import combinations as pairs
from math import isqrt
from fractions import Fraction as R
C={4,8,25,78}
data=json.loads(Path(__file__).with_name('connected.json').read_text())
P,Q=data['templates'][1]
M=[(5*a-18*b,b) for a,b in P]
def allowed(w):
    return [u for u in range(32)if all((a*u+b*w)%32 for a,b in M)]
D={w:allowed(w)for w in range(1,32)}
def small(w,n,need):
    # Find disjoint candidates even with the smaller bound n.
    seen=C|{w}
    lo,hi=(n+117)//118,n//27
    r=2*w%5
    ok=D[w%32]
    for u in range(lo+(r-lo)%5,hi+1,5):
        if u%32 not in ok:continue
        v=(w-18*u)//5
        a={abs(x*u+y*v) for x,y in P}
        if len(a)==31 and seen.isdisjoint(a):
            seen.update(a)
            need-=1
            if not need:return 0
    return need

lower=R(1,118)
upper=R(1,27)
right=R(10,81)
def large():
    assert len(M)==31 and all(a for a,b in M)
    assert all(abs(a*z+b*h)<=5 for a,b in M for z in (lower,upper) for h in (R(3,10),1))
    # A collision can only occur at one of these reduced ratios u/w.
    roots=set()
    for (a,b),(c,d) in pairs(M+[(0,5)],2):
        for s in (-1,1):
            if a==s*c:
                assert b!=s*d
            else:
                r=R(s*d-b,a-s*c)
                if lower<=r<=right:roots.add(r)
    ans={}
    for w in D:
        g=len(D[w])
        assert g>=7
        # The common scale of numerator and denominator is arbitrary modulo 32.
        c=sum(any(r.denominator*i%32==w and r.numerator*i%32 in D[w]for i in range(32))for r in roots)
        losses=[0]*32
        caps=0
        for x in range(1,32):
            intervals=[]
            for a,b in M:
                for s in (1,-1):
                    if not any((a*u+b*w-s*5*x)%32==0 for u in D[w]):continue
                    l,h=sorted([s*(a*z+b)/5 for z in (lower,right)])
                    if h<=0:continue
                    intervals.append((max(0,l),h))
                    caps+=sum(t%32==x and l<=R(t,3000) for t in C)
            losses[x]=max((sum(l<=z<=h for l,h in intervals) for z,_ in intervals),default=0)
        b=max(losses)
        growth=g*(upper-lower)/160-R(b,10000)
        assert growth>0
        bound=1+int((g+c+caps)/growth)
        ans[w]=g,c,caps,b,bound
    for g in sorted(set(x[0]for x in ans.values())):
        print(g,[max(x[i]for x in ans.values()if x[0]==g)for i in range(1,5)])
    return max(a[-1] for a in ans.values())

def square(z):
    return z>=0 and isqrt(z)**2==z

def layout(p,q,w):
    assert 4<=len(p)<=32 and p[:2]==q[:2] and p[-2:]==q[-2:]
    assert sorted(p+[w])==sorted(q) and len({str(t) for t in q})==len(q)

def identity(x,y,z):
    # Recover a signed linear square from its two intercepts and the diagonal.
    for sign in (-1,1):
        def f(i,j):
            a,b,c=(v[0]*i+v[1]*j for v in (x,y,z))
            return b*b+sign*4*a*c
        A,B=f(1,0),f(0,1)
        if square(A) and square(B) and f(1,1) in ((isqrt(A)+isqrt(B))**2,(isqrt(A)-isqrt(B))**2):
            return True
    return False

def finite(p,q,w):
    layout(p,q,w)
    assert C.isdisjoint(q) and all(0<x<=max(w,961) and x%32 for x in q)
    for word in (p,q):
        assert all(square(y*y-4*x*z) or square(y*y+4*x*z)
                   for x,y,z in zip(word,word[1:],word[2:]))

def separate(a,b):
    # The affine expression a+b*k has no integral root k>=0.
    if b:
        x=R(-a,b)
        assert x<0 or x.denominator!=1
    else:
        assert a

def empty_forbidden():
    # The low switch in variables w, k.
    p=[[4,-2],[0,1],[1,-1],[2,2]]
    q=p[:2]+[[1,0]]+p[2:]
    for a,b in pairs(q,2):
        assert a!=b and a!=[-x for x in b]
    assert all(max(abs(a*r+b*t) for a,b in p)<=1
               for r in (0,R(3,10)) for t in (2*r-R(1,2),R(1,2)-r))
    assert min(sum(all((a*r+b*t)%32 for a,b in p)for t in range(32))
               for r in range(32))>=26
    assert (R(26*3,320*4)-R(8,10000))*961>52
    for A,B in data['templates']+[[p,q]]:
        layout(A,B,[18,5] if A!=p else [1,0])
        for path in (A,B):
            assert all(identity(*triple) for triple in zip(path,path[1:],path[2:]))
    direct={int(w) for w in data['finite']}
    for w in direct:
        finite(*data['finite'][str(w)],w)
    short=set(direct)
    rays={}
    for w,i,u in data['cases']:
        v=R(w-18*u,5)
        assert v.denominator==1
        v=int(v)
        a,b=data['templates'][i]
        finite(*[[abs(m*u+n*v) for m,n in path] for path in (a,b)],w)
        if w<961:
            short.add(w)
            continue
        assert w%1056 not in rays
        rays[w%1056]=w
        z=[(m*u+n*v,32*m+96*n) for m,n in b]
        for x,t in z:
            assert x%32 and not t%32 and abs(t)<=1056
        for (x,t),(y,r) in pairs(z+[(a,0)for a in C],2):
            separate(x-y,t-r)
            separate(x+y,t+r)
    assert all(x in short for x in range(289,961) if x%32)
    assert 32*18+96*5==1056
    for k in range(961,961+1056):
        if k%32:
            m=rays[k%1056]
            assert m>=k and all(z in short for z in range(k,m,1056))
    print(len(data['templates']),'symbolic pairs,',len(direct),'direct cases,',
          len(rays),'permanent progressions. The low switch checks passed.')

def main():
    empty_forbidden()
    bound=large()
    assert bound<=221000
    print('The worst counting threshold is',bound,flush=True)
    tested=extra=0
    for w in range(3001,221000):
        if not w%32:continue
        tested+=1
        k=min(22,(w-1)//3000)
        left=small(w,w,k+1)
        if left:
            for j in range(k+1-left,k+1):
                extra+=1
                assert not small(w,max(w,10000*j),j+1),(w,j)
    print(tested,'small labels tested and',extra,'additional size checks. All passed.')

if __name__=='__main__':
    if not __debug__:raise SystemExit('Use ordinary Python without -O.')
    main()
