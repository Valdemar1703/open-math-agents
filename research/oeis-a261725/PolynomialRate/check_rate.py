"""Rational certificates for the growth bound in Rates.md. Python 3."""
from fractions import Fraction as Q
from bisect import bisect_right
from math import comb

T = Q(119,100)
LAMBDA = Q(13876,10000)
GRID = 200
POINTS = [
    (0,31287638),
    (1,30949504),
    (2,30611373),
    (3,30273244),
    (4,29936413),
    (5,29626183),
    (6,29327466),
    (7,29041949),
    (8,28769440),
    (9,28499779),
    (10,28231247),
    (11,27962716),
    (12,27694222),
    (13,27425774),
    (14,27157330),
    (15,26888971),
    (17,26352264),
    (18,26084125),
    (19,25817116),
    (20,25550121),
    (21,25283159),
    (22,25016683),
    (23,24750417),
    (24,24484152),
    (25,24218098),
    (26,23952621),
    (27,23687145),
    (28,23421763),
    (29,23157254),
    (31,22628240),
    (32,22363892),
    (33,22099573),
    (34,21835255),
    (35,21571016),
    (36,21306799),
    (37,21042587),
    (39,20514164),
    (40,20249953),
    (41,19985749),
    (42,19721553),
    (43,19457359),
    (44,19193168),
    (45,18975562),
    (46,18787489),
    (53,17527488),
    (71,14287488),
    (72,14107489),
    (73,14084591),
    (100,14084591),
]
X = [Q(9*i,500) for i,a in POINTS]
Y = [Q(a,10**7) for i,a in POINTS]

def interp(z):
    assert X[0] <= z <= X[-1]
    k = min(len(X)-2, bisect_right(X,z)-1)
    return Y[k] + (z-X[k]) * (Y[k+1]-Y[k]) / (X[k+1]-X[k])

def certify_potential():
    slopes = [(Y[i+1]-Y[i])/(X[i+1]-X[i]) for i in range(len(X)-1)]
    assert X[0]==0 and X[-1]>0 and all(a<b for a,b in zip(X,X[1:]))
    assert slopes==sorted(slopes) and slopes[-1]<=0
    assert min(Y)>1 and Y[0] <= 9*(min(Y)-1)
    assert T>1 and LAMBDA>1
    r = [LAMBDA/T**a for a in range(10)]
    for v,y in zip(X,Y):
        assert interp(v)==y
        required=Q(0)
        nxt=[]
        for a in range(10):
            assert 0<=required<=1+v, (v,a,float(required-1-v))
            w=min(X[-1],(1+v-required)/r[a])
            nxt.append(w)
            required=max(Q(0),1+r[a]*interp(w)-y)
        assert required==0, (v,float(required))
        q=[1+v-r[a]*nxt[a] for a in range(10)]+[Q(0)]
        assert min(q)>=0
        for a in range(10):
            assert 1+r[a]*interp(nxt[a])-q[a+1]<=y
    print(len(X)*10, "state transitions verified")

# Polynomials use integer coefficients in increasing degree.
def add(*terms):
    out=[0]*max(map(len,terms))
    for f in terms:
        for i,a in enumerate(f):
            out[i]+=a
    return out

def prod(*terms):
    out=[1]
    for f in terms:
        h=[0]*(len(out)+len(f)-1)
        for i,a in enumerate(out):
            for j,b in enumerate(f):
                h[i+j]+=a*b
        out=h
    return out

def shift(f):
    return [sum(c*comb(i,j) for i,c in enumerate(f) if i>=j)
            for j in range(len(f))]

def convexity():
    Z=[1]*10
    M=list(range(10))
    Q2=[i*i for i in M]
    Q3=[i**3 for i in M]
    K=add(prod(Q2,Z),prod([-1],M,M))
    H=add(prod(Q3,Z,Z),prod([-3],Q2,M,Z),prod([2],M,M,M))
    D=add(prod(K,Z,M),prod([-1],H,M),prod([2],K,K))
    E=prod(K,M,M)
    J=add(prod([-81,117],D),prod([-11,-11],E))
    for label,f in [('D',D),('J',J)]:
        co=shift(f)
        assert co[0]>0 and min(co)>=0
        print(label,"positive coefficients in x-1:",sum(b>0 for b in co),
              "constant",co[0],"largest",max(co))

def bounds(x):
    assert x>=1
    w=(x-1)/(x+1)
    w2=w*w
    y=w
    s=Q(0)
    for k in range(16):
        s+=2*y/(2*k+1)
        y*=w2
    return s,s+2*y/(33*(1-w2))

def ceil_at(x,B):
    return Q(-((-x.numerator*B)//x.denominator),B)

def c_lower(t):
    x=t*(1+t)
    weights=[x**(-i) for i in range(10)]
    z=sum(weights)
    m=sum(i*a for i,a in enumerate(weights))/z
    assert 0<m<9
    return (bounds(z)[0]+m*bounds(x)[0])/(9-m)

def rates():
    F=Q(1)
    B=10**14
    s=Q(1)
    for i in range(1,GRID+1):
        t=1+(T-1)*i/GRID
        c=c_lower(t)
        assert c>0 and t>s
        step=(c+bounds(t)[1])/(c+bounds(s)[0])
        F=ceil_at(F*step,B)
        s=t
    assert s==T
    rate=bounds(LAMBDA)[0]/F
    logten=3*bounds(Q(2))[1]+bounds(Q(5,4))[1]
    assert 15*rate > logten
    print("Z(T) factor at most",F)
    print("asymptotic exponent strictly above",int(rate*10**7),"/ 10^7")
    print("upper bound on asymptotic log a/log n",ceil_at(logten/rate,10**6))
    print("all checks passed")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Run Python without -O.")
    certify_potential()
    convexity()
    rates()
