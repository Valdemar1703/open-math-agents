"""A finite unsigned bridge between arbitrary disjoint endpoint pairs.

No external dependencies. All labels are positive and avoid multiples of 32.
This solves a connector problem with a polynomial, not prescribed, size bound.
"""
from fractions import Fraction as F
from collections import defaultdict,deque
from math import isqrt
from itertools import product
import argparse

def v2(x):
    assert x
    a,b=abs(x.numerator),x.denominator
    return (a&-a).bit_length()-(b&-b).bit_length()

def norm_states(goal):
    # States (a,b) are the valuations of the current pair.
    # An edge has parameter t=2^j p with p positive and odd.
    states=[(a,b)for a in range(5)for b in range(5)if (a,b)!=(4,4)]
    moves=defaultdict(list)
    for a,b in states:
        for j in range(-4,2):
            h=min(b,a+j)+j
            for c in range(5):
                if (b,c)not in states:continue
                if b!=a+j:
                    if c!=h:continue
                    modulus=2
                else:
                    if c<=h:continue
                    modulus=2**(c-h+1)
                if modulus<=64:moves[a,b].append(((b,c),j,modulus))
    distance={goal:0}
    queue=deque([goal])
    while queue:
        z=queue.popleft()
        for state in states:
            if state not in distance and any(e[0]==z for e in moves[state]):
                distance[state]=distance[z]+1
                queue.append(state)
    assert len(distance)==24 and max(distance.values())<=4
    return distance,moves

GOALS={(0,1):norm_states((0,1)),(1,0):norm_states((1,0))}

def normalize(start,goal):
    factor=2 if all(v2(x)==4 for x in start)else 1
    w=[x//factor**3 for x in start]
    dist,moves=GOALS[goal]
    while True:
        x,y=w[-2:];state=(v2(x),v2(y))
        if state==goal:return factor,w
        options=[]
        for z,j,m in moves[state]:
            if dist[z]+1!=dist[state]:continue
            for p in range(1,9*m+1,2):
                t=F(2)**j*p
                u=t*(y-t*x)
                if u and v2(u)==z[1]and abs(u)not in (abs(x),abs(y)):
                    assert u.denominator==1 and t<=1152
                    options.append(int(u))
                    break
        assert options
        w.append(min(options,key=abs))

def block(x,y,s,k,upper):
    # F(t)(x,y)=(y,ty-t^2 x). The three parameters are read left to right.
    z=[F(x),F(y)]
    seq=(k*s,s,s)if upper else (s,s,k*s)
    for t in seq:
        assert v2(t)==0
        z.append(t*(z[-1]-t*z[-2]))
    if any(len({abs(a),abs(b),abs(c)})<3 for a,b,c in zip(z,z[1:],z[2:])):
        return None
    assert all(v and 0<=v2(v)<5 for v in z)
    return z[2:]

def core(x,y,X,Y):
    assert (v2(x),v2(y),v2(X),v2(Y))==(0,1,0,1)
    c=next(c for c in (1,-1,3,-3)if (c**3*X-x)%8==0)
    Xs,Ys=c**3*X,c**3*Y
    beta=F(Xs-x,y)
    eta=F(Ys-y,Xs)
    # First two blocks. Their effect up to a cube is (x,y) -> (Xs,y).
    for s in range(1,46,2):
        u=3*s/(1+9*beta*s/2)
        U1=block(x,y,s,3,True)
        if U1 is None:continue
        U2=block(*U1[-2:],u,F(1,3),True)
        if U2 is not None:break
    else:raise AssertionError('upper choices')
    su=s*u
    assert U2[-2:]==[su**3*Xs,su**3*y]
    # Last two blocks. Work first with the common cube divided out.
    for v in range(1,84,2):
        if (9*y-6*v*Xs)%8!=4:continue
        h=3*v+9*eta/2
        L1=block(Xs,y,v,3,False)
        if L1 is None:continue
        L2=block(*L1[-2:],h,F(1,3),False)
        if L2 is not None:break
    else:raise AssertionError('lower choices')
    out=U1+U2+[su**3*z for z in L1+L2]
    base=[F(1)]*3+[F(3*u.denominator)]*3+[1/su]*3+[3*h.denominator/su]*3
    scale=c*su*v*h
    assert out[-2:]==[scale**3*X,scale**3*Y]
    assert all(max(abs(q.numerator),q.denominator)<=2**17*max(abs(p)for p in (x,y,X,Y))for q in (u,h))
    return out,base,scale

def skeleton(first,last):
    a0,w=normalize(first,(0,1))
    an,v=normalize(last[::-1],(1,0))
    cut=len(w)-2
    tail=v[::-1]
    coreword,corebase,scale=core(*w[-2:],*tail[:2])
    z=list(map(F,w))+coreword+[scale**3*x for x in tail[2:]]
    base=[F(a0)]+[F(1)]*cut+corebase+[1/scale]*(len(tail)-2)+[an/scale]
    assert len(z)==len(base)and 14<=len(z)<=22
    assert (v2(z[cut]),v2(z[cut+1]))==(0,1)
    for i,(x,y,t)in enumerate(zip(z,z[1:],z[2:]),1):
        assert len({abs(x),abs(y),abs(t)})==3 and v2(base[i])==0
        assert all((base[i]**3*f).denominator==1 and 0<=v2(f)<=4 for f in (x,y,t))
        A=y*y-4*x*t
        assert A>=0 and all(isqrt(k)**2==k for k in (A.numerator,A.denominator))
    return z,base,cut

def join(a,b,x,y):
    return -a*b*(b*x+a*y)

def admissible(a,b,x,y):
    # Choose the least possible valuation for the joining label.
    h=join(a,b,x,y)
    u,v=v2(b)+v2(x),v2(a)+v2(y)
    return h!=0 and v2(h)==v2(a)+v2(b)+min(u,v)+int(u==v)<=4

def residues(z,base,cut):
    n=len(z)-2
    res=[1]*(n+2)
    for i in range(1,cut+1):
        res[i]=next(b for b in (1,3)if admissible(base[i-1]*res[i-1],base[i]*b,z[i-1],z[i]))
    for i in range(n,cut,-1):
        res[i]=next(b for b in (1,3)if admissible(base[i]*b,base[i+1]*res[i+1],z[i],z[i+1]))
    assert all(admissible(a*p,b*q,x,y)for a,b,p,q,x,y in zip(base,base[1:],res,res[1:],z,z[1:]))
    return res

def bridge(first,last,forbid=(),signed=False,avoid_through=0):
    first,last=tuple(first),tuple(last)
    fixed=tuple(map(abs,first+last))
    assert len(first)==len(last)==2 and len(set(fixed))==4
    assert signed or all(x>0 for x in first+last)
    assert all(x>0 and x%32 for x in fixed)
    Fset=set(map(abs,forbid))if signed else set(forbid)
    assert Fset.isdisjoint(fixed)
    assert avoid_through>=0
    f=len(Fset)+avoid_through
    z,base,cut=skeleton(first,last)
    n=len(z)-2
    r=residues(z,base,cut)
    used=Fset.union(fixed)
    result=list(first)
    prev=base[0];end=base[-1]
    for i in range(1,n+1):
        for j in range(3000*(f+1)):
            a=base[i]*(r[i]+4*j)
            # Keep the two last bridge polynomials distinct up to sign.
            if i==n-1 and abs(a*z[n-1])==abs(end*z[n+1]):continue
            data=[join(prev,a,z[i-1],z[i])]+[a**3*x for x in z[i-1:i+2]]
            if i==n:data.append(join(a,end,z[n],z[n+1]))
            assert all(x.denominator==1 and x and 0<=v2(x)<=4 for x in data)
            labels=list(map(lambda x:abs(x.numerator),data))
            if min(labels)<=avoid_through or len(set(labels))!=len(labels)or not used.isdisjoint(labels):continue
            used.update(labels);result.extend([x.numerator for x in data]if signed else labels);prev=a
            break
        else:raise AssertionError('cube choices')
    result.extend(last)
    validate(result,first,last,Fset,signed,avoid_through)
    return result

def validate(w,first,last,forbid,signed=False,avoid_through=0):
    assert w[:2]==list(first)and w[-2:]==list(last)
    magnitudes=list(map(abs,w))if signed else w
    assert len(w)==len(set(magnitudes))<=85 and set(magnitudes).isdisjoint(forbid)
    assert all(x>0 and x%32 for x in magnitudes)
    assert all(x>avoid_through for x in magnitudes[2:-2])
    assert max(magnitudes)<=2**500*max(map(abs,(*first,*last)))**4*(len(forbid)+avoid_through+1)**3
    def sq(n):return n>=0 and isqrt(n)**2==n
    assert all(sq(y*y-4*x*z)or (not signed and sq(y*y+4*x*z))for x,y,z in zip(w,w[1:],w[2:]))

def verify():
    for goal,(d,_)in GOALS.items():
        print('Distances to',goal,[[d.get((a,b),'-')for b in range(5)]for a in range(5)])
    count=0
    for a,b,c,d in product(range(5),repeat=4):
        bridge((3<<a,5<<b),(7<<c,11<<d))
        count+=1
    print(count,'endpoint valuation combinations passed.')
    for start,end in [((8,4),(25,78)),((16,48),(80,112)),((9,44),(25,78))]:
        skip=set(range(1,1001))-set(start)-set(end)
        for k in range(3):
            word=bridge(start,end,skip)
            print(start,end,'forbidden',len(skip),'length',len(word),'largest',max(word))
            skip.update(word[2:-2])
    print('All exact arithmetic and collision checks passed.')

if __name__=="__main__":
    if not __debug__:raise SystemExit('Assertions required.')
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('endpoints',nargs='*',type=int)
    p.add_argument('--avoid',nargs='*',type=int,default=[])
    args=p.parse_args()
    if args.endpoints:
        if len(args.endpoints)!=4:p.error('supply four labels')
        print(bridge(args.endpoints[:2],args.endpoints[2:],args.avoid))
    else:verify()
