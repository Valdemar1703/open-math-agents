"""Prepare the 83 primitive grids for horizon.cpp. Python standard library."""
from table import read
from moregrids import six,grid,key
from math import isqrt,gcd
from itertools import combinations

def divisors(x,y):
    # Positive divisors of xy, factored via x and y separately.
    counts={}
    for n in [x,y]:
        d=2
        while d*d<=n:
            while n%d==0:
                counts[d]=counts.get(d,0)+1
                n//=d
            d=3 if d==2 else d+2
        if n>1:counts[n]=counts.get(n,0)+1
    D=[1]
    for p,r in counts.items():
        D=[v*p**j for v in D for j in range(r+1)]
    return sorted(v for v in D if v*v<=x*y)

def prepare():
    tables=[key(G)for G in read()]+[grid(r)for r in six]
    assert len(tables)==len(set(tables))==83
    total=0
    with open('sevenin.txt','w')as f:
        for n,H in enumerate(tables):
            G=[[isqrt(x)for x in row]for row in H]
            assert len(H)==4 and all(len(row)==6 for row in H)
            assert all(y*y==x<14000000000**2 and x-H[i][0]==H[0][j]-H[0][0]
                       for i,row in enumerate(G)for j,y in enumerate(row)for x in [H[i][j]])
            assert all(H[i][0]<H[i+1][0]for i in range(3))
            assert all(H[0][j]<H[0][j+1]for j in range(5))
            W=[r[0]for r in G]
            choices=[]
            for i,j in combinations(range(4),2):
                D=divisors(W[j]-W[i],W[j]+W[i])
                choices.append((len(D),i,j,D))
            k,i,j,D=min(choices)
            total+=k
            I=[i,j]+[r for r in range(4)if r not in [i,j]]
            print(n,*[W[r]for r in I],*[x for a,b in zip(G[i],G[j])for x in (a+b,b-a)],k,*D,file=f)
    assert total==66248
    print(len(tables),'grids and',total,'divisors')

if __name__=='__main__':
    if not __debug__: raise SystemExit('Assertions required.')
    prepare()
