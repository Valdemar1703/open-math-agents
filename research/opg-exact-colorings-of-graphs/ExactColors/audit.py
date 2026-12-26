"""Independent exact check of rational.json.

Stdlib Python >=3.10. Does not import the source verifier. Evaluate scalar
formulas on an affine basis, then maximize each interpolant over its box.
Positive-root bounds verified via one exact integer power per argument.
Optional CLI arguments specify dyadic precision and number of squarings.
"""
from collections import Counter
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import json
import sys
import hashlib
from math import isqrt
from itertools import product

precision, terms = [int(s) for s in sys.argv[1:]] or (40, 12)
scale = 2**16
quantum = 2**precision
filename = Path(__file__).with_name("rational.json")
payload = filename.read_bytes()
print("sha256", hashlib.sha256(payload).hexdigest())
trees = json.loads(payload)
if not __debug__:
    raise RuntimeError("Run without -O so validation is enabled")
assert len(trees) == 12

def ints_and_lists(obj):
    if type(obj) is int:
        return
    assert type(obj) is list
    for inner in obj:
        ints_and_lists(inner)
ints_and_lists(trees)

degree = 2**terms
@cache
def g(x):
    x = F(x)
    assert x>0
    z = -((-x*quantum)//1)
    for _ in range(terms):
        z = isqrt(z<<precision)+1
    assert z > 0
    # Compare one exact power without rounding. Recheck the truncated
    # squaring chain numerically as an independent guard on the script.
    assert z**degree*x.denominator >= (x.numerator << (degree*precision))
    w = z
    for _ in range(terms):
        w = (w*w)>>precision
    assert F(w,quantum) >= x
    return (F(z,quantum)-1)*degree

def tilt(n,k,w,rho=F(1)):
    return n*g(1+w) + k*g(1/(rho*w))

def ratio(A,B,C,a,b):
    # Evaluate the affine interpolant by its slope.
    x0 = g(C/a)
    slope = (g(C/b)-x0)/(b-a)
    return 4*(A/C-1+x0+(B-a)*slope)

def one_layer():
    records = [
      (F(1,5),2840,492,7880),
      (F(1,4),2667,378,7490),
      (F(3,8),2500,304,7180),
      (F(1,2),2500,324,6050),
      (F(1),2143,139,4950)]
    lo = F(0)
    for hi,t1,t2,k in records:
        v,w,C = [F(a,10000) for a in (t1,t2,k)]
        top = min(hi/2,F(1,3))
        W = 4-2*hi
        bonus = 112*hi + 111*hi*hi/W + F(1,6)
        gamma = 1/(5+4*bonus/W)
        def y(x,i):
            return 4-x-2*i
        def B(x,i):
            return y(x,i) - (2-i/2)*gamma
        a,b = B(hi,top), B(lo,F(0))
        assert 0 < a < b and 0 < lo+hi and lo<hi
        def value(x,i):
            Y = y(x,i)
            Z = Y+112*x-111*i+(111*((lo+hi)*x-lo*hi)+223*hi*i)/W
            A = B(x,i)-Y+1-x
            assert a<=B(x,i)<=b
            return tilt(Y,1-x,v)+tilt(Z,1,w,F(5,6))+ratio(A,B(x,i),C,a,b)
        corners = {(x,i):value(x,i) for x,i in product((lo,hi),(F(0),top))}
        assert sum(corners.values()) == 4*value((lo+hi)/2,top/2)
        assert all(type(u) is F for u in corners.values())
        print("one layer",lo,hi, "bound", float(max(corners.values())))
        assert max(corners.values())<0
        if (precision, terms)==(40,12):
            assert max(corners.values()) < -F(5149,1000000)
        lo = hi
    assert lo==1
one_layer()
results = []
counts = Counter()
for num, root in enumerate(trees):
    # First six truncated. Even-indexed trees allow the slots union bound.
    truncated, layers, slots = num < 6, 2 + (num//2)%3, num%2 == 0
    queue = [("",root,3,3 if truncated else 1024,F(2,layers),F(192 if truncated else 7400))]
    while queue:
        path,node,lo,hi,a,b = queue.pop()
        assert 3 <= lo <= hi <= 1024 and 0 < a < b
        if node[0] != 0:
            tag, threshold, left, right = node
            if tag == 2:
                mid = F(threshold,scale)
                queue.append((path+"r",right,lo,hi,mid,b))
                queue.append((path+"l",left,lo,hi,a,mid))
            else:
                assert tag == 1
                queue.append((path+"r",right,threshold+1,hi,a,b))
                queue.append((path+"l",left,lo,threshold,a,b))
            continue
        _, gap_data, cuts = node
        for index, w in gap_data:
            assert 0 <= index <= 30 and w > 0
        for tag,w_h,w_p,w_s,C,w in cuts:
            assert tag in ([0,1,2] if slots else [0,2])
            assert min(w_h,w_p,w_s,C,w)>0
            counts[tag] += 1
        weight = sum(line[-1] for line in cuts + gap_data)
        assert weight > 0
        counts["with cuts" if cuts else "infeasible"] += 1

        r_upper = b+F(2,layers)
        y_upper = min(F(64),r_upper/lo)
        corner = (y_upper,1,F(1,3),y_upper/2 if truncated else 0,r_upper,r_upper,r_upper)

        def evaluate(y,x,i,u,R,M,Z):
            h = 1-x
            S = x+y+u+2*i
            B = R + i/2 - F(2,layers)
            cap = hi == 1024
            # Reconstruct each inequality as an ordinary scalar value.
            gap = [
              x-2*i, h-i, i, y-h, y-(10 if truncated else 12)*i,
              S-16*i, S-F(4,layers), M-F(4,layers), R-M, R-S,
              112*(S+i)-R, y-2*(u+x) if truncated else R+y+i-2*S,
              u-(i if truncated else 0), Z-1,
              Z-F(layers-1,4)*(R-3*i), R*layers/4-Z,
              (2*(y-u)-x if truncated else R-x-3*i)-Z,
              0 if cap else y+x+(2 if truncated else hi)*(x-i)-Z,
              R-lo*y, 0 if cap else hi*y-R, M-lo*h, 0 if cap else hi*h-M,
              (R-M)-lo*(y-h), 0 if cap else hi*(y-h)-(R-M),
              B-a, b-B, y, 64-y, M-S if slots else S-M,
              0 if truncated else -u,
              0 if cap or truncated else y+x+hi-M-lo*i-Z
            ]
            t = sum(w*gap[g] for g,w in gap_data)
            for tag,w_h,w_p,w_s,C,w in cuts:
                f = tilt(Z,1,F(w_p,scale),F(4,5))
                if tag in (0,1):
                    f += tilt(y,h,F(w_h,scale))
                if tag in (1,2):
                    f += tilt([None,M,R][tag],S,F(w_s,scale))
                tangent = F(C,scale)
                A = B-R+(M if tag==0 else S)
                f += ratio(A,B,tangent,a,b)
                t += f*w
            return t/weight

        origin = [F(0)]*7
        b0 = evaluate(*origin)
        coefs = []
        chosen = []
        for j,maxj in enumerate(corner):
            point = origin[:]
            point[j] = F(1)
            slope = evaluate(*point)-b0
            coefs.append(slope)
            chosen.append(F(maxj if slope > 0 else 0))
        maximum = b0 + sum(s*z for s,z in zip(coefs,chosen))
        assert type(maximum) is F and maximum == evaluate(*chosen)
        results.append((maximum, num, path, lo, hi, a, b))
print("steps", terms, "bits", precision, "distinct roots", g.cache_info().currsize)
print(len(results), "leaves", "max depth", max(len(line[2]) for line in results), counts)
best = max(results)
print("largest normalized box upper bound", float(best[0]), best)
print("nonnegative",sum(line[0]>=0 for line in results))
assert best[0]<0 and len(results)==223
if (precision, terms)==(40,12):
    assert best[0] < -F(30154,100000000)


# Two-matching union bound and absorption of the final binomial case.
D=30
wedges = F(D * sum(j*(j-1) for j in range(4)),(D-1)*(D-2))
assert wedges < F(1,3)
for rho,fail in [(F(4,5),wedges),(F(5,6),0)]:
    assert F(1,4)/(1-rho) >= 1
    total = fail+rho**3/(4*(1-rho))
    print("rho",rho,"failure probability upper bound",total,float(total))
    assert total < 1
