"""All arithmetic here is exact. See four-center.md, section 4."""
from math import comb

def bounds(n):
    # Units 1/10000 in the bound. W takes multiples of 1/4 for M=4.
    t,b,lo,hi=880,6520,411,412
    A=[comb(n,k) for k in range(n+1)]
    def prove(C,D,small):
        # C = 4 times the threshold for W on M=4, D the threshold on M=2.
        # All final quantities are scaled by 4 * 10000 * 2^n.
        B=b-t if small else b
        base=t*4 if small else t*C
        allowed=0 if small else t*C
        error2=8*B*sum(A[j]*2**j*(D-j) for j in range(D))
        error4=0
        if not small:
            error4=4*t*sum(A[i]*comb(n-i,j)*2**(i+j)*(C-4*i-j)
                    for i in range(C//4+1) for j in range(C-4*i))
        tail=sum(A[k]*max(0,allowed+4*hi*(2*k-n)**2-4*(B*D+lo*n))
                 for k in range(n+1))
        return 2**n*base-tail-error2-error4
    if n<=17:
        return max((prove(0,D,True),0,D) for D in range(n+1))
    k=11*n//50
    return max((prove(C,D,False),C,D)
               for C in (k,k+1,k+2) for D in (k,k+1))

if __name__=="__main__":
    worst=1.
    for n in range(1,200):
        margin,C,D=bounds(n)
        if margin<=0:raise ArithmeticError(n,C,D,margin)
        mm=margin/(4*10000*2**n*n)
        if mm<worst:arg,worst=(n,C,D),mm
    print("All 199 sizes passed. Worst margin per position",worst,"at",arg)
