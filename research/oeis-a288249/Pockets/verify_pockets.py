"""Independent exact check using integer line parameters. Standard Python only."""
from pathlib import Path
from math import gcd
from itertools import combinations
import json

root = Path(__file__).resolve().parent

def minus(p,q):
    return p[0]-q[0],p[1]-q[1]

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def check_edges(edges):
    for p,q in edges:
        assert p!=q
    for (p,q),(r,s) in combinations(edges,2):
        u,v,w=minus(q,p),minus(s,r),minus(r,p)
        D=det(u,v)
        assert D,('parallel',p,q,r,s)
        a,b=det(w,v),det(w,u)
        if q==r or s==p:
            continue
        assert a*(a-D)>0 or b*(b-D)>0,('closed sides meet',p,q,r,s)

def check_one(m,U):
    n=m+7
    assert len(U)==m
    assert all(type(u) is int and type(v) is int for u,v in U)
    xy=[(u+4,v+4) for u,v in U]
    r=list(range(5,m+5))
    assert sorted(x for x,y in xy)==r==sorted(y for x,y in xy)
    assert all(x+4<2*y for x,y in xy)
    a,b=(2,3),(4,4)
    L=list(zip([a]+xy,xy+[b]))
    for p,q in L:
        u,v=minus(q,p)
        assert v!=2*u and v!=-u
        assert u*v>0 and gcd(u,v)==1
    assert sum(det(p,q) for p,q in L)==-4-m
    check_edges(L)
    V=[a]+xy+[b,(3,2),(n-1,1),(n,n-2),(n-2,n),(1,n-1)]
    assert len(V)==n
    assert sorted(x for x,y in V)==list(range(1,n+1))==sorted(y for x,y in V)
    edges=list(zip(V,V[1:]+V[:1]))
    check_edges(edges)
    area=sum(det(p,q) for p,q in edges)
    assert area==2*n*n-9*(n-1)
    return area

def diagonal_test(m,U):
    # W is counterclockwise, beginning at the origin and ending at C.
    B,C=(0,0),(1,1)
    if U[0]!=[1,1]:return None
    W=[B]+list(reversed(list(map(tuple,U))))
    assert W[-1]==C and W[1][0]>W[1][1]
    E=list(zip(W,W[1:]))
    assert sum(det(p,q) for p,q in E)==m-1
    check_edges(E)
    for p,q in E:
        x,y=minus(q,p)
        assert 3*y!=2*x
    diags=[(q,p) for p,q in E if p[0]-q[0]==p[1]-q[1]]
    assert len(diags)<=1
    return diags

def main():
    if not __debug__:raise SystemExit("Run with assertions enabled")
    data=json.loads((root/'pockets.json').read_text(encoding="utf-8"))
    sizes=set()
    for entry in data:
        m=entry['m']
        assert m>=26 and m not in sizes
        sizes.add(m)
        area=check_one(m,entry['u'])
        diags=diagonal_test(m,entry['u'])
        print(f"m={m:3d}  n={m+7:3d}  doubled area={area:6d}  {entry['origin']}")
        if diags:print("  auxiliary polygon reuses slope 1 at",diags[0])
    print("verified",len(sizes),"pockets and full polygons")
if __name__=="__main__":main()
