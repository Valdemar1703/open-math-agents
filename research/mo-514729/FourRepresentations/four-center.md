# Strict fair-bias curvature through four masks per total

**Theorem.** For any nonempty finite list of real weights, at least one of them nonzero, assume that each value of $Y=\sum_i w_i X_i$ has at most four representing masks. For independent $\mathrm{Ber}(p)$ bits, the Shannon entropy of $Y$ satisfies $H''(1/2)<0$. The selected count can be hidden and the weights can have either sign.

The proof below uses a short integer check for $1\le n<200$ in [center4cert.py](center4cert.py). It has not been formalized. For **positive** weights with at most three masks, [the all-bias argument](replicas.md) proves concavity on the full interval.

## 1. Two identities at fair bias

At $p=1/2$ put $T=\sum_{i=1}^n(2X_i-1)$ and let the number of representing masks be $M=M(Y)$. Each occupied total has a uniform posterior. Set

```math
m_i=E[2X_i-1\mid Y],\quad W=\sum m_i^2,\quad U=E[T\mid Y],\quad
 V=\operatorname{Var}(T\mid Y),\quad e=U^2+V-n.
```

Write $E_j f=E[\mathbf 1_{M=j} f]$ for unnormalized restricted expectations. By [formula (1)](replicas.md) or direct differentiation,

```math
J=-H''(1/2)/4=E[U^2+e\log M],\qquad Ee=0 .
```

For $r=2,3$ and a subset $D$ of r distinct masks from one fiber, write $N_D$ for the number of coordinates fixed across all r masks, and $F_D$ for the sum of their fixed signs. Then

```math
E\left[\frac1M\sum_D(F_D^2-N_D)\right]=0.                    \tag{1}
```

Indeed the factor $1/M$ cancels the multiplicity in the law of $Y$, leaving the same weight for every colliding unordered r-set. Fix all differences from one of its rows, using any ordering invariant under changes of common bits. On changing common bits there is still a collision, making their signs independent and fair in this sum.

For two rows, $F_D$ is the arithmetic mean of their scores. Taking an ordered pair including repeats instead gives the same zero average since the diagonal contributes $Ee=0$. Given $Y$, a uniform pair with replacement has expected $F_D^2$ equal to $U^2+V/2$ and expected $N_D$ equal to $(n+W)/2$. Thus

```math
E[M(U^2+e-W)]=0 .                                            \tag{2}
```

On triples and quartets write $n_0$ for the number of coordinates constant on the whole fiber. On a triple, $W=n_0+(n-n_0)/9$. On a quartet, denote the number of coordinates with one exceptional sign by $n_1$, so $W=n_0+n_1/4$. Let $F_j$ on a quartet be the fixed score after row j is omitted. Applying (1) with $r=3$ gives

```math
E_4\!\left[\tfrac14\sum_{j=1}^4 F_j^2\right]
 \le E_4 W+\tfrac13 E_3 n_0 .                                  \tag{3}
```

In fact the mean number of fixed coordinates of the four triples is W, and the term dropped from the right is a nonnegative square on fibers of size three.

Because four is the maximum multiplicity, any alteration of the $n_0$ common bits on a quartet still gives a full quartet, without any further masks. Thus, holding the varying bits fixed, the common score $F_0$ has mean zero and variance $n_0$ under $E_4$. Group the coordinates with one exceptional sign by the exceptional row j and let $S_j$ be the sum of their majority signs. Then

```math
F_j=F_0+S_j,\qquad U=F_0+\tfrac12\sum_j S_j .
```

By averaging over $F_0$ and using Cauchy–Schwarz in the four $S_j$,

```math
E_4 U^2\le E_4\sum_j F_j^2\le 4 E_4 W+\tfrac43 E_3 n_0.         \tag{4}
```

## 2. A lower bound with just one unfavorable term

Subtract $c=0.326$ times (2) and $(\log 4-4c)Ee$ from $J$. The new integrand on a fiber of size j is

```math
(1-cj-r_j)U^2+cjW+r_j(n-V),\qquad
 r_j=\log(4/j)-(4-j)c.
```

For $j=4$, (4) shows that the contribution is at least
$(4-12c)E_4 W-\frac43(4c-1)E_3 n_0$.
For $j=3$, $r_3<0$ and $1-3c-r_3>0$. After paying the indicated cost on $n_0$, the integrand is at least

```math
(\log(4/3)-2c/3)n+\tfrac13(4-8c)n_0 .
```

For $j=1$, $W=n,\ V=0,\ 1-c-r_1>0$. Both the singleton and triple bounds are at least $0.07n$ and at least $tW$ for $t=4-12c=0.088$. For $j=2$, the $U^2$ coefficient is $1-\log 2>0$. Consequently

```math
J\ge E\big[\mathbf 1_{M=1,3}\max(0.07n,tW)
   +\mathbf 1_{M=4}\,tW
   +\mathbf 1_{M=2}\,(b W+r(n-T^2))\big],                       \tag{5}
```

where $\mathbf 1_{M=1,3}$ means membership in $\{1,3\}$, $b=2c=0.652$, $r=\log2-2c\in[0.0411,0.0412]$. In (5) we used $V\le E[T^2\mid Y]$.

## 3. Coding the posterior means

The vector $m=(m_i)$ determines the total since $2Y=\sum w_i(1+m_i)$. Thus there is at most one occupied total per possible vector. For $M=2$ each entry lies in $\{0,\pm1\}$, and for $M=4$ each lies in $\{0,\pm1/2,\pm1\}$. The corresponding probability of a vector is at most $2/2^n$ or $4/2^n$, respectively. In particular with any positive cutoffs $C,D$, define upper bounds

```math
B_2(D)=\frac{2}{2^n}\sum_{j=0}^n {n\choose j}2^j(D-j)_+,\qquad
 B_4(C)=\frac4{2^n}\sum_{i+j\le n}\frac{n!\,2^{i+j}}{i!j!(n-i-j)!}
                          (C-i-j/4)_+ .
```

Here $x_+=\max(x,0)$. These bound $E_2(D-W)_+$ and $E_4(C-W)_+$ from above. Put $l=0.0411,\ h=0.0412$ for this calculation. Whenever $tC\le0.07n$, (5) now yields

```math
J\ge t C-E[(tC+hT^2-bD-ln)_+]-b B_2(D)-t B_4(C).             \tag{6}
```

The term $ln$ means $l$ times $n$. Indeed, replace W by D on pairs and C on quartets, charging just the possible losses, and take a lower bound by the minimum of the two remaining expressions at each mask. The positive part is averaged over **all** masks.

For $n\ge200$ take $C=0.055n,\ D=0.22n$, giving
$bD+ln-tC\ge4.35hn$. For $x\ge0$,

```math
(x-4.35)_+\le \tfrac1{90}x(x-1)^2 .
```

When $x\ge4.35$, subtracting 90 times the left from $x(x-1)^2$ and putting $y=x-6$ gives $y^3+16y^2-5y+1.5\ge14y^2-5y+1.5>0$. For $x=T^2/n$, expansion using independent fair signs gives $E[x(x-1)^2]=10-26/n+16/n^2\le10$. The expected positive part in (6) is therefore at most $hn/9$.

Finally $z_+\le e^{\lambda z}/(\lambda\exp(1))$ for $\lambda>0$. Apply this with $\lambda=2$ in $B_2$ and 8 in $B_4$ to get

```math
bB_2(D)+tB_4(C)\le\frac{b+t/2}{\exp(1)}
       \left[\frac{e^{0.44}(1+2e^{-2}+2e^{-8})}{2}\right]^n
 <0.26(0.99)^n .
```

For example $e^{0.44}<1.553,\ e^{-2}<0.1354,\ e^{-8}<0.00034$ by the exponential series. Since $0.00484-h/9>0.00026$ and $0.26(0.99)^{200}<0.036$, (6) is strictly positive in this range.

## 4. Smaller n

An alternative to (6) is useful for $n\le17$. One always has $EW\ge1$ by taking expectations in the Cauchy–Schwarz bound $(\sum_i w_i m_i)^2\le W\sum_i w_i^2$, since the left side has expectation $\sum_i w_i^2>0$. Reserve $tW$ in every case of (5). The same estimate on pairs only now gives

```math
J\ge t-E[(hT^2-(b-t)D-ln)_+]-(b-t) B_2(D).                   \tag{7}
```

[center4cert.py](center4cert.py) checks positivity of (7) for a choice of integer D through $n=17$, then positivity of (6) through $n=199$ with $4C$ and D integers near $0.22n$. It expands $T=2k-n$ with multiplicity ${n\choose k}$. Each tested expression is multiplied by $4\cdot10000\cdot2^n$, so that the sign checks are entirely in integers. In the larger range the tried values of $4C$ are at most $n$, meeting the required $tC\le0.07n$. This finishes the stated fair-bias result.
