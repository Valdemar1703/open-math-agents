"""Exact small-list proof, allowing signed nonzero weights.

See four-small.md. Uses only Python's standard library and certificate.py.
"""
from itertools import product,combinations
from certificate import S, neglog, ceildiv

def reduce_row(row,base):
    row=tuple(row)
    for i,b in base:
        # Apply the same linear map even if the current pivot is zero.
        row=tuple(b[i]*x-row[i]*y for x,y in zip(row,b))
    return row

def basis(rows):
    a=[]
    for row in rows:
        v=reduce_row(row,a)
        if any(v):
            i=next(i for i,x in enumerate(v) if x)
            a.append((i,v))
    return a

def signatures(n):
    rel=[v for v in product((-1,0,1),repeat=n) if any(v) and next(x for x in v if x)>0]
    masks=list(product((0,1),repeat=n))
    patterns=set()
    for r in range(n):
        for rows in combinations(rel,r):
            base=basis(rows)
            if len(base)!=r:continue
            groups={}
            for x in masks:
                key=reduce_row(x,base)
                groups.setdefault(key,[]).append(sum(x))
            if 1 in groups[(0,)*n]:
                continue
            if max(map(len,groups.values()))>4:continue
            patterns.add(tuple(sorted(tuple(sorted(k)) for k in groups.values() if len(k)>1)))
    return sorted(patterns)

# Exact fixed units, all arguments nonnegative.
def power(x,j,high):
    if not j:return S
    return ceildiv(x**j,S**(j-1)) if high else x**j//S**(j-1)
def log_bounds(x):
    # x >= S, x <= 4S, bound S*log(x/S) via negative log of the reciprocal.
    return neglog(ceildiv(S*S,x))[0],neglog(S*S//x)[1]

def correction(n,ks,l,u):
    m=ks[0]
    a=sum(power(l,k-m,False) for k in ks)
    b=sum(power(u,k-m,True) for k in ks)
    low=max(0,log_bounds(a)[0])
    high=log_bounds(b)[1]
    tmin=max(0,neglog(u)[0])
    tmax=neglog(l or u)[1]
    # At l=0 we use increase of -z^k log z on [0,1/4], k>=1.
    if not l and 4*u>S:raise ArithmeticError('Initial interval too wide')
    val=0
    for k in ks:
        lo=low+(k-m)*tmin
        hi=high+(k-m)*tmax
        if k>=2:
            val+=k*(k-1)*power(l,k-1,False)*lo//S
        if k and k<n:
            val-=ceildiv(2*k*(n-k)*power(u,k,True)*hi,S)
        if n-k>=2:
            val+=(n-k)*(n-k-1)*power(l,k+1,False)*lo//S
    for i,j in combinations(ks,2):
        if i!=j:
            if i+j-m-1<1:raise ArithmeticError((ks,i,j))
            val-=ceildiv((j-i)**2*(S+u)**2*power(u,i+j-m-1,True),S*a)
    return val

def prove(n):
    ps=signatures(n)
    groups=sorted(set(k for p in ps for k in p))
    stack=[(i*S//4,(i+1)*S//4) for i in range(4)]
    boxes=0
    worst=10*S
    while stack:
        l,u=stack.pop()
        v={k:correction(n,k,l,u) for k in groups}
        bound=n*power(S+l,n,False)+min(sum(v[k] for k in p) for p in ps)
        if bound>0:
            boxes+=1
            worst=min(worst,bound)
        else:
            if u-l<=1:raise ArithmeticError((n,l,u,bound))
            t=(u+l)//2
            stack.extend([(l,t),(t,u)])
    print(n,len(ps),len(groups),boxes,worst)

if __name__=="__main__":
    for n in range(1,5):prove(n)
