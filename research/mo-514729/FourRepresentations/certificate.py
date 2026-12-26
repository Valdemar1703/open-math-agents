"""Exact rational boxes for the three-word entropy lemma in replicas.md.

The interval [u0,u1] x [v0,v1] encodes posterior probabilities in
proportion u*v, v, 1, all coordinates here in units of S^(-1).
Only integer arithmetic, with explicit outward rounding of the lower
and upper bounds. The adaptive subdivision is a proof by finite partition.
"""
from functools import lru_cache

S = 2**56
EDGES = ((0,1,2), (0,2,1), (1,2,0))
NONE = 3

def ceildiv(x,y):
    return -((-x)//y)

@lru_cache(None)
def log2one(x):
    """Lower and upper bounds on S*log(x/S), S <= x <= 2*S."""
    if not S <= x <= 2*S:
        raise ArithmeticError(x)
    a, d = x-S, x+S
    numer, denom = a, d
    low = 0
    for j in range(20):
        low += (2*S*numer)//((2*j+1)*denom)
        numer *= a*a
        denom *= d*d
    # arctanh argument <= 1/3, remaining terms <= 2*(1/3)^41/(41*(1-1/9))
    return low, low+21

ln2lo, ln2hi = log2one(2*S)

@lru_cache(None)
def neglog(x):
    """Bounds on S*ln(S/x) for positive x <= S."""
    if not 0 < x <= S:
        raise ArithmeticError(x)
    k = S.bit_length()-x.bit_length()
    l,h = log2one(x<<k)
    return k*ln2lo-h, k*ln2hi-l

r0 = neglog(ceildiv(2*S,3))[0]-ceildiv(S,3)
if r0 < 7*S//100:
    raise ArithmeticError(r0)

def vec(u,v):
    return u*v,v*S,S*S

def flo(w):
    return (S*w[0]//sum(w), S*w[1]//sum(w), S*w[2]//sum(w))

def cei(w):
    return tuple(ceildiv(S*t,sum(w)) for t in w)

def entropy_hi(p):
    z=sum(p)
    return ceildiv(sum(x*neglog(S*x//z)[1] for x in p),z)

def harmonic(x,y,high=False):
    if not x or not y:
        return 0
    return (ceildiv(8*x*y,3*(x+y)) if high else 8*x*y//(3*(x+y)))

def test_box(u0,u1,v0,v1,eq):
    c00,c01,c10,c11 = vec(u0,v0),vec(u0,v1),vec(u1,v0),vec(u1,v1)
    lo = flo(c00)[0],flo(c10)[1],flo(c11)[2]
    hi = cei(c11)[0],cei(c01)[1],cei(c00)[2]
    # Shannon entropy increases when u or v increases.
    H = entropy_hi(c11)
    # First lower-bound all three r_i. Negative logarithms and
    # probabilities in the subtractions use independent bounds.
    small = (ceildiv(4*S*S,3*(S+u0)) + ceildiv(4*S**3,3*(S*S+u0*v0)),
             ceildiv(4*S*u1,3*(S+u1)) + ceildiv(4*S*S,3*(S+v0)),
             ceildiv(4*S*u1*v1,3*(S*S+u1*v1)) + ceildiv(4*S*v1,3*(S+v1)))
    r = tuple(max(r0,S-ln2hi+neglog(x)[0]-e) for x,e in zip(hi,small))
    # sum pi_i r_i for these fixed lower bounds attains its maximum
    # at a corner (a fractional linear function in each coordinate).
    Amax = max(ceildiv(sum(x*y for x,y in zip(r,c)),sum(c))
               for c in (c00,c01,c10,c11))
    lu,uu = max(0,neglog(u1)[0]),neglog(u0)[1]
    lv,uv = max(0,neglog(v1)[0]),neglog(v0)[1]
    Q = 0
    for (i,j,k),L,U in zip(EDGES,(lu,lu+lv,lv),(uu,uu+uv,uv)):
        # p_i p_j ((p_k-1/3)/(1-p_k)+r_i r_j/A)
        C = S*(3*lo[k]-S)//(3*(S-lo[k]))+r[i]*r[j]//Amax
        P = lo if C >= 0 else hi
        Q += C*P[i]*P[j]*(L if C >= 0 else U)**2//S**4
    if Q < 0:
        return 'Q'
    bl = [harmonic(lo[i],lo[j]) for i,j,_ in EDGES]
    bh = [harmonic(hi[i],hi[j],True) for i,j,_ in EDGES]
    e = 0 if eq == NONE else bl[eq]
    B = sum(bl)
    # Both endpoints of the affine weak bound in 2/n.
    if 2*ln2lo-S-2*H+B+e >= 0 and 3*ln2lo-S-3*H+B+e >= 0:
        return 'weak'
    # Strong bound. B' is the sum except for a possible distance-two edge.
    low = B-e
    high = sum(bh) - (0 if eq == NONE else bh[eq])
    gain = 3*low+B-H-S+ln2lo
    if gain < 0:
        return 'budget'
    base = ln2lo-H+max(bl[0],e//2)
    if base >= 0:
        return 'base'
    # L = B-max(m,e/2)-e/2 = min(B-m-e/2, B').
    L = min(low,bl[1]+bl[2]-(0 if eq == NONE else ceildiv(bh[eq],2)))
    if L+base >= 0 and 4*gain*Q*L**2 >= 9*high**2*base**2:
        return 'gain'
    return 'loss'

def proof(eq):
    # eq=0 corresponds to u=1, eq=2 to v=1.
    counts = dict(weak=0,base=0,gain=0)
    stack = [(S if eq==0 else S//4096,S,S if eq==2 else S//128,S)]
    while stack:
        box = stack.pop()
        u,U,v,V = box
        result = test_box(*box,eq)
        if result in counts:
            counts[result] += 1
            continue
        if max(U-u,V-v)<10000:
            raise ArithmeticError((result,box))
        if (U-u)*v >= (V-v)*u:
            w=(u+U)//2
            stack.extend([(u,w,v,V),(w,U,v,V)])
        else:
            w=(v+V)//2
            stack.extend([(u,U,v,w),(u,U,w,V)])
    print('eq',eq,counts,'total',sum(counts.values()),flush=True)
    neglog.cache_clear()
    log2one.cache_clear()

if __name__=="__main__":
    for eq in (0,2,NONE):
        proof(eq)
