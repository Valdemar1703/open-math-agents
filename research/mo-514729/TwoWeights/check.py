"""Consistency checks for README.md, using Python's standard library.

Run from this directory with python -B check.py. The discrete
path weights and conditional count variances are accumulated as integers.
Logarithms use floating point. The proof in the note stands independently.
"""

from math import comb, fsum, log, log1p, sqrt
from random import Random
from fractions import Fraction


def at_least(x, y, *details):
    if x < y - 2e-7*(abs(x)+abs(y)+1):
        raise AssertionError((x, y, *details))


def near(x, y):
    at_least(x, y)
    at_least(y, x)


def div(x, c):
    """D(x+c || x)."""
    if not c:
        return 0.0
    t = c/x
    if t <= -1:
        assert t >= -1-1e-6
        return x
    if abs(t) < 1e-4:
        return c*t*(0.5-t/6+t*t/12-t*t*t/20)
    return (x+c)*log1p(t)-c


def pair(p, a, b, c):
    q = 1-p
    return (q/p*div(a*b,c) + p/q*div((1-a)*(1-b),c)
            - div(a*(1-b),-c) - div((1-a)*b,-c))


def phi(u):
    return u-1-log(u)


def class_curvature(p, n, a, lam):
    q, h, g = 1-p, p*(1-p), 1-2*p
    A, x, z = a*(1-a), a-p, q-a
    if n==1:
        return x*x
    u, v = a/p, (1-a)/q
    if abs(x) < 1e-7:
        U = x*x*(1/3-h)/(2*h*h)
    else:
        U = 1 + g*x/(2*h) - ((u*log(u) if u else 0)-(v*log(v) if v else 0))*h/x
    T = q*phi(u)+p*phi(v) if A else 0.0
    V = x*x*U+A*T
    W = V + g*z*A/(2*h)
    at_least(V, x*x/4)
    if a>=q:
        at_least(W, x*x/4)
    if a<=q:
        P0 = p*z/q - max(0.0, -x)
        at_least(g*z*A/(2*h)+A*A/27, P0*P0)
    value = n*(x*x+(n-1)*x*x*U+(lam-1)*A*T
               +(lam-1)**2/(n-1)*g*z*A/(2*h))
    if lam<=1:
        at_least(value, n*max(0.1, lam)*x*x, p, a, n, lam)
    else:
        at_least(value, n*(0.75+lam/4)*x*x
                 +(lam-1)**2*g*max(0,z)*A/(2*h), p, a, n, lam)
    return value


def check_posterior(p,n,m,a,b,lam,mu):
    q, h = 1-p, p*(1-p)
    A, B = a*(1-a), b*(1-b)
    rho = sqrt(lam*mu/(n*m))
    c = -rho*sqrt(A*B)
    K = pair(p,a,b,c) if c else 0.0
    if (q-a)*(q-b)<0:
        at_least(2*h*K, rho*rho*(1-2*rho/3)*(q-a)*(q-b))
    else:
        at_least(K, 0)
    term = class_curvature(p,n,a,lam)+class_curvature(p,m,b,mu)+2*h*n*m*K
    allow = ((lam*A)**2 if lam>1 else 0)+((mu*B)**2 if mu>1 else 0)
    at_least(term+allow/27, (n*(a-p)**2+m*(b-p)**2)/16,
             p,n,m,a,b,lam,mu,term,allow)
    return term, allow/27


def check_system(n,m,r,s,num,den):
    p = num/den
    h = p*(1-p)
    left = [comb(n,i)*num**i*(den-num)**(n-i) for i in range(n+1)]
    right = [comb(m,j)*num**j*(den-num)**(m-j) for j in range(m+1)]
    bins = {}
    for i,wi in enumerate(left):
        for j,wj in enumerate(right):
            bins.setdefault(r*i+s*j, []).append((i,j,wi*wj))
    Z = den**(n+m)
    direct, corrected, allowances = [], [], []
    for rows in bins.values():
        mass = sum(w for i,j,w in rows)
        ti = sum(i*w for i,j,w in rows)
        tj = sum(j*w for i,j,w in rows)
        ai = Fraction(ti, n*mass)
        bj = Fraction(tj, m*mass)
        vi = mass*sum(i*i*w for i,j,w in rows)-ti*ti
        vj = mass*sum(j*j*w for i,j,w in rows)-tj*tj
        lam = n*vi/(ti*(n*mass-ti)) if vi else 0
        mu = m*vj/(tj*(m*mass-tj)) if vj else 0
        term, allowance = check_posterior(p,n,m,ai,bj,lam,mu)
        corrected.append(term*(mass/Z))
        allowances.append(allowance*(mass/Z))
        score = sum(w*(den*(i+j)-num*(n+m)) for i,j,w in rows)
        score2 = sum(w*((den*(i+j)-num*(n+m))**2
                     -(den-2*num)*(den*(i+j)-num*(n+m))-(n+m)*num*(den-num))
                     for i,j,w in rows)
        direct.append(score**2/(mass*Z*den**2)
                      + score2/(Z*den**2)*log(mass/Z))
    near(fsum(corrected), fsum(direct))
    at_least(h/18, fsum(allowances))
    at_least(fsum(direct), h/144)
    return len(bins), fsum(direct)/h


def main():
    systems = counts = 0
    smallest = 100
    for n,m in [(1,1),(1,8),(2,3),(3,3),(4,7),(9,2),(11,12),(18,9),(24,17)]:
        for r,s in [(1,1),(1,2),(1,3),(1,9),(2,3),(3,5),(5,7),(7,8),(9,11),(13,17)]:
            for num,den in [(1,10),(1,4),(1,3),(9,20),(1,2)]:
                occupied, value = check_system(n,m,r,s,num,den)
                systems += 1
                counts += occupied
                smallest = min(smallest,value)
    print("Systems",systems,"occupied bins",counts,"minimum normalized curvature",smallest)
    rng=Random(514729)
    checks=0
    for j in range(50000):
        p = 0.5 if j%7==0 else 0.01+0.49*rng.random()
        n = 1+int(10**(rng.random()*5))
        m = 1+int(10**(rng.random()*4))
        a = rng.uniform(0.001,1-p-0.001)
        b = rng.uniform(1-p+0.001,0.999)
        lam = n**rng.random() if j%3 else rng.random()
        mu = m**rng.random() if j%2 else rng.random()
        cov = sqrt(lam*mu*a*(1-a)*b*(1-b)/(n*m))
        if cov > min(a*b,(1-a)*(1-b)):
            continue
        check_posterior(p,n,m,a,b,lam,mu)
        checks+=1
    # Deliberately test the algebraic sign failure before the allowance is used.
    p, n, m, a, b, lam, mu = 0.49, 10**14, 10000, 0.49, 0.99, 240000, 10000
    term, allowance = check_posterior(p,n,m,a,b,lam,mu)
    assert term<0<term+allowance
    print("Additional feasible pair checks",checks)
    print("Algebraic stress test before allowance",round(term,4),"after",round(term+allowance,4))


if __name__=="__main__":
    main()
