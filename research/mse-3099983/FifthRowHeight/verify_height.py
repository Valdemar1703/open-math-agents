"""Independent check of all prime factors used in the height estimates.
Direct signed orbits and shifted bit sets. Python standard library only.
"""
from array import array
from functools import lru_cache
from pair_local import records,prime,edges

@lru_cache(maxsize=None)
def field(p):
    assert 2<p<=10000 and prime(p)
    sq={t*t%p:t for t in range(p//2+1)}
    r=array('h',[sq.get(i,-1) for i in range(p)])*2
    b=bytes(int(i not in sq)for i in range(p))*2
    mask=sum(1<<j for j in sq)
    return r,b,mask

def test(b,rows,p,requests):
    r,h,mask=field(p)
    d=[(v-b[0])%p for v in b]
    assert len(set(d))==5 and len(requests)==len(set(i for i,_ in requests))
    table={}
    for i,aligned in requests:
        inf=i==4
        z=[1]*5 if inf else [v%p for v in rows[i]]
        t=-1 if inf else z[0]**2%p
        if not inf:assert all(y*y%p==(t+v)%p for v,y in zip(d,z))
        nonzero={j for j,v in enumerate(z)if v}
        ref=0 if inf else sum(h[z[j]+z[k]]<<e for e,(j,k)in enumerate(edges))
        for signs in range(16):
            u=[-v if signs>>j&1 else v for j,v in enumerate(z)]
            if inf:
                # The leading coefficient of (s_j+s_k)/(2 s_0) is 1
                # for equal positive signs and -1 for two negative signs.
                # With opposite signs, use the fixed difference of squares.
                w=sum(h[(u[j]if u[j]==u[k]else u[j]*(d[j]-d[k]))%p]<<e
                      for e,(j,k)in enumerate(edges))
            else:
                w=sum(h[(u[j]+u[k])%p]<<e for e,(j,k)in enumerate(edges))
            if aligned and w in (ref,1023^ref):
                assert len({(signs>>j)&1 for j in nonzero})==1
            for y in (w,w^1023):
                assert table.setdefault(y,t)==t
    assert table.get(0,-1)==-1
    repeat=mask|mask<<p
    for v in d[1:]:mask&=repeat>>v
    _,u,v,w,x=d
    while mask:
        lowest=mask&-mask
        t=lowest.bit_length()-1
        mask^=lowest
        A,B,C,D,E=r[t],r[t+u],r[t+v],r[t+w],r[t+x]
        y=(h[A+B]|h[A+C]<<1|h[A+D]<<2|h[A+E]<<3|h[B+C]<<4|
           h[B+D]<<5|h[B+E]<<6|h[C+D]<<7|h[C+E]<<8|h[D+E]<<9)
        assert table.get(y,t)==t
    for t in table.values():
        assert t<0 or all(r[t+v]>=0 for v in d)

def run():
    n=0;single=0;lock=0
    with open('height_primes.txt') as f,open('height_aligned.txt')as a:
        for i,(_,b,r)in enumerate(records()):
            verify={}
            for j in range(5):
                p=list(map(int,next(f).split()))
                q=list(map(int,next(a).split()))
                assert sorted(set(p))==p and sorted(set(q))==q and set(q)<=set(p)
                keep=set(q)
                for x in p:verify.setdefault(x,[]).append((j,x in keep))
                single+=len(p);lock+=len(q)
            for x,requests in verify.items():test(b,r,x,requests)
            n+=len(verify)
            if i%50==49:print(i+1,n,flush=True)
        assert i==425 and not f.read().strip() and not a.read().strip()
    print("Record-prime pairs",n,"unique",single,"aligned",lock)

if __name__=="__main__":
    if not __debug__:raise SystemExit("Assertions required.")
    run()
