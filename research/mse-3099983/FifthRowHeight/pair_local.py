"""Necessary local conditions on the pair sums of a rational row."""
from itertools import combinations
from math import gcd,isqrt,prod
from collections import Counter
from functools import lru_cache

@lru_cache(maxsize=None)
def prime(p):
    return p>=2 and all(p%q for q in range(2,isqrt(p)+1))

@lru_cache(maxsize=None)
def factor(n):
    assert n>0
    f={}
    d=2
    while d*d<=n:
        if n%d==0:
            f[d]=0
            while n%d==0:
                n//=d;f[d]+=1
        d+=1 if d==2 else 2
    if n>1:f[n]=1
    return f

edges=list(combinations(range(5),2))
def val(z,p):
    c=0
    while z and z%p==0:
        c+=1;z//=p
    return c
def unitbit(z,p):
    t=pow(z,(p-1)//2,p)
    assert t==1 or t==p-1
    return int(t!=1)

def elim(rows):
    # Binary row basis with leading one at the high end.
    d={}
    for x in rows:
        while x:
            k=x.bit_length()-1
            if k not in d:
                d[k]=x;break
            x^=d[k]
    return d

def reduced(x,d):
    for k in sorted(d,reverse=True):
        if (x>>k)&1:x^=d[k]
    return x
class Test:
    def __init__(self,b):
        self.b=b
        self.gaps=[b[j]-b[i]for i,j in edges]
        self.data=[dict(factor(d))for d in self.gaps]
        self.primes=sorted(set([2]).union(*self.data))
        assert all(prime(p)for p in self.primes)
        assert all(prod(p**k for p,k in f.items())==d for f,d in zip(self.data,self.gaps))
        self.unknowns=[(e,p)for e,f in enumerate(self.data)for p in sorted(set(f)|{2})]
        self.n=len(self.unknowns)
        self.basis={(e,p):1<<i for i,(e,p)in enumerate(self.unknowns)}
    def signs(self,p):
        # Linear action of p-local root signs on the coordinates for
        # val mod 2 and quadratic character of unit, each a 10-bit mask.
        s=[0]*5
        for e,(i,j)in enumerate(edges):
            n=self.data[e].get(p,0)
            z=self.gaps[e]//p**n
            for k,t in ((i,z),(j,-z)):
                s[k]|=((n%2)|(unitbit(t,p)<<10))<<e
        return s
    def proj(self,p):
        # Linear map to local square classes at an odd p.
        u=[self.basis.get((e,p),0)for e in range(10)]
        v=[0]*10
        for (e,q),r in self.basis.items():
            if q!=p and unitbit(q,p):v[e]|=r
        return u+v
    def linear(self,p):
        assert p>2
        # Choose signs giving the same residue to each pair of roots
        # of equal squares modulo p. For units take 1,...,(p-1)/2.
        u=self.proj(p)
        s=self.signs(p)
        def equation(j):
            return u[j]|(sum(((v>>j)&1)<<i for i,v in enumerate(s))<<self.n)
        groups={}
        for i,b in enumerate(self.b):
            groups.setdefault(b%p,[]).append(i)
        regular={k:any(self.data[edges.index((i,j))][p]==1 for i,j in combinations(g,2))
                for k,g in groups.items()}
        first={};eq=[]
        for e,(i,j)in enumerate(edges):
            g,h=sorted([self.b[i]%p,self.b[j]%p])
            if g==h and not regular[g]:continue
            eq.append(equation(e))
            if (g,h)in first:eq.append(first[g,h]^equation(10+e))
            else:first[g,h]=equation(10+e)
        return [r for k,r in elim(eq).items()if k<self.n]
    def linbasis(self):
        return elim(r for p in self.primes[1:]for r in self.linear(p))
    def globalpoint(self,r):
        return sum((val(r[i]+r[j],p)%2)<<e for e,(k,p)in enumerate(self.unknowns)for i,j in [edges[k]])
def records():
    with open('records.txt')as f:
        for line in f:
            d=list(map(int,line.split()))
            r=[d[9+5*i:14+5*i]for i in range(4)]
            assert len(d)==29 and all(r[i][j]**2==d[i]+d[4+j]for i in range(4)for j in range(5))
            assert all(d[k]<d[k+1]for k in range(4,8)) and len(set(d[:4]))==4
            yield d[:4],d[4:9],r


def normalize(b,r):
    m=gcd(*(z-b[0]for z in b))
    g=prod(p**(k//2)for p,k in factor(m).items())
    assert all((z-b[0])%(g*g)==0 for z in b)
    return [(z-b[0])//(g*g)for z in b],[[v//gcd(g,*z)for v in z]for z in r],g
def kernel(d,n):
    vec=[]
    for j in range(n):
        if j in d:continue
        w=1<<j
        for k,r in sorted(d.items()):
            if (r&w).bit_count()%2:w|=1<<k
        assert all((x&w).bit_count()%2==0 for x in d.values())
        vec.append(w)
    return vec
def span(vec):
    d=[0]
    for v in vec:d+=[w^v for w in d]
    return d



def projected(w,D,proj):
    return reduced(sum(((w&x).bit_count()%2)<<j for j,x in enumerate(proj)),D)

def residues(T,p):
    assert p not in T.primes
    D=elim(T.signs(p)+[1023<<10])
    proj=T.proj(p)
    sq={x*x%p:x for x in range(p//2+1)}
    out={0}    # infinity
    for t in range(p):
        z=[sq.get((t+b)%p)for b in T.b]
        if None in z:continue
        assert all((z[i]+z[j])%p for i,j in edges)
        w=sum(int((z[i]+z[j])%p not in sq)<<(e+10) for e,(i,j)in enumerate(edges))
        out.add(reduced(w,D))
    return D,proj,out

def classes(T,r):
    d=T.linbasis()
    Y=span(kernel(d,T.n))
    known=[T.globalpoint(z)for z in r]+[0]  # the last is infinity
    flip=sum(1<<l for l,(e,q)in enumerate(T.unknowns)
             if edges[e][0]==0 and T.data[e].get(q,0)%2)
    common=sum(T.basis[e,2]for e in range(10))
    aliases={w^v for w in known for v in [0,flip,common,flip^common]}
    assert len(aliases)==20 and set(known)<=set(Y)
    # A globally fixed flip at the least root and a common factor of 2
    # are harmless in the next test. Keep just one representative of
    # each of the five desired outcomes.
    Y=[w for w in Y if w not in aliases or w in known]
    for p in range(3,114,2):
        if not prime(p) or p in T.primes:continue
        D,proj,out=residues(T,p)
        Y=[w for w in Y if projected(w,D,proj)in out]
        assert set(known)<=set(Y)
        if len(Y)==len(known):
            return p,T.n-len(d)
    raise AssertionError("A further class survived.")

def examine():
    c=Counter();m=0;largest=0
    for i,(a,b,r)in enumerate(records()):
        b,r,g=normalize(b,r)
        T=Test(b)
        p,k=classes(T,r)
        c[k]+=1;m=max(m,p);largest=max(largest,max(T.primes))
    assert i==425 and c=={6:421,7:5} and m==113
    print("Bad-prime linear kernel dimensions:",c)
    print("Largest bad prime:",largest,"  Final good prime needed:",m)
if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required.")
    examine()
