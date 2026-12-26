"""Exact posterior boxes for the high-R sufficient condition in four-outer.md."""
from certificate import S, neglog, ceildiv
from itertools import combinations
from functools import lru_cache

A0=ceildiv(22*S,100)
R0=neglog(S//4)[0]+22*S//100-3*S//2
pairs=list(combinations(range(4),2))
cuts=[[j for j,(i,k) in enumerate(pairs) if ((s>>i)^(s>>k))&1] for s in range(1,8)]
ZERO=(0,)*4
def h(x,y):
    return 2*x*y//(x+y) if x*y else 0
def H(x,y):
    return ceildiv(2*x*y,x+y) if x*y else 0

def tighten(L,U):
    l=list(L)
    u=list(U)
    for _ in range(3):
        for i in [2,1,0]:
            l[i]=max(l[i],l[i+1])
        for i in [1,2,3]:
            u[i]=min(u[i],u[i-1])
        x,y=S-sum(l),S-sum(u)
        if x<0 or y>0:return None
        l,u=[max(i,j+y) for i,j in zip(l,u)],[min(j,i+x) for i,j in zip(l,u)]
        if any(i>j for i,j in zip(l,u)):return None
    return tuple(l),tuple(u)

def peak(L,U,c):
    # upper bound on sum p_i c_i with p inside the box and sum p=1
    rest=S-sum(L)
    value=0
    for i in sorted(range(4),key=lambda j:-c[j]):
        t=min(U[i]-L[i],rest)
        rest-=t
        value+=(L[i]+t)*c[i]
    return ceildiv(value,S)

def boundsA(L,U,Bmin):
    # Tangents to entropy at the coordinate midpoints.
    d=[(l+u+1)//2 for l,u in zip(L,U)]
    dH=peak(L,U,[neglog(x)[1] if x else 0 for x in d])+sum(d)-S
    return A0+dH-Bmin

def boundsQ(L,U):
    # Each r_i decreases separately in every probability.
    r=[]
    for i,x in enumerate(U):
        if not x:
            r.append(0)
            continue
        direct=neglog(x)[0]+22*S//100-sum(ceildiv(y*S,x+y) for j,y in enumerate(U) if i!=j)
        # Jensen under the unit-sum constraint.
        jensen=R0
        if x<=S//4:
            jensen=max(jensen,neglog(x)[0]+22*S//100-ceildiv(3*(S-x)*S,S+2*x))
        if L[i]>=S//4:
            y=L[i]
            jensen=max(jensen,neglog(y)[0]+22*S//100-ceildiv(3*(S-y)*S,S+2*y))
        r.append(max(direct,jensen))
    den=peak(L,U,r)
    q=0
    for i,j in pairs:
        if not U[j]:continue
        C=S*S//(2*min(S,U[i]+U[j]))-S+r[i]*r[j]//den
        if C>=0:
            low=0
            if L[i]>U[j] and L[j]:
                low=min(y*(max(0,neglog(y)[0]-neglog(L[i])[1]))**2 for y in (L[j],U[j]))
            q+=C*L[i]*low//S**4
        else:
            x=U[i]
            if 739*U[j]<=100*x:
                y=U[j]
            elif 738*L[j]>=100*x:
                y=L[j]
            else:
                y=0
            if y:
                q+=C*x*y*(neglog(y)[1]-neglog(x)[0])**2//S**4
            else:
                q+=C*x*x*400//(738*S*S)
    return max(0,-q)

def test(L,U,n,r,s):
    bl=[h(L[i],L[j]) for i,j in pairs]
    bu=[H(U[i],U[j]) for i,j in pairs]
    Bmin=sum(bl)
    B=sum(bu)
    A=boundsA(L,U,Bmin)
    if A>S//2:return 'A'
    X=max(sum(bu[i] for i in c) for c in cuts)
    Q=boundsQ(L,U)
    if n*S-(2*n-2)*A-2*B-10*Q<0:return 'far'
    cost=(X*X*r)//B if B else 0
    # r/s <= 1/2. For this range the X derivative is nonpositive up to B.
    if r*s*n*n*(S-A)-r*r*A-(r*s*n*n+2*r*r*n)*X+r*n*n*cost-(s*n+r)**2*Q<0:
        return 'near'
    return 'ok'

def run(n=6,r=1,s=2):
    # r/s lower bound for R. n minimum number of positions.
    stack=[(ZERO,(S,S//2,ceildiv(S,3),S//4))]
    counts=dict(empty=0,A=0,near=0,far=0,ok=0)
    while stack:
        box=tighten(*stack.pop())
        if box is None:
            counts['empty']+=1
            continue
        L,U=box
        v=test(L,U,n,r,s)
        counts[v]+=1
        if v=='ok':continue
        j=max(range(1,4),key=lambda i:U[i]-L[i])
        if U[j]-L[j]<10000:raise ArithmeticError(v,box)
        w=(U[j]+L[j])//2
        l=list(L);l[j]=w
        u=list(U);u[j]=w
        stack.extend([(tuple(l),U),(L,tuple(u))])
    print(n,r,s,counts,flush=True)

if __name__=="__main__":
    import sys
    run(*map(int,sys.argv[1:]))
