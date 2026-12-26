# Outer part of the bias interval through four masks

**Theorem.** For $n\ge5$ nonzero real weights of either sign with at most four indexed masks per total, the common-bias entropy has $H''(p)<0$ whenever $0<p<1$ and

```math
|2p-1|\ge1/\sqrt{2n+1}.
```

This is a computer-assisted proof using integer bounds in [far.py](far.py), importing the integer logarithm bounds from [certificate.py](certificate.py). It has not been formalized in Lean. See [the center argument](four-interval.md) for a separate part of the interval.

## 1. The corrected derivative

Use the notation of [the all-bias three-mask proof](replicas.md), Sections 1 and 2. Complementing all bits permits $p<1/2$. The two identities (1), (2) there hold with any number of masks. Here use

```math
a=0.22,\quad b_{ij}=\frac{2\pi_i\pi_j}{\pi_i+\pi_j},\qquad
 r_i=\ell_i+a-\sum_{j\ne i}\frac{\pi_j}{\pi_i+\pi_j}.
```

Thus $B=\sum b_{ij},\ A=\sum\pi_i r_i=H_\pi+a-B$. Pad the remaining probabilities by zeros to three entries. Jensen gives

```math
r_i\ge f(\pi_i),\qquad f(t)=-\log t+a-3(1-t)/(1+2t).
```

The minimum occurs at $1/4$ by differentiation, so $r_i>0.106$. As before set $D=\sum_i\pi_i r_i(k_i-np)/A$,
$X=\sum b_{ij}d_{ij}/n$, $\delta=\log(q/p)$,
$R=ng^2/(4h)=n\sinh^2(\delta/2)$. The hypothesis is precisely $R\ge1/2$. Write

```math
Q=\sum_{i<j}\pi_i\pi_j
 \left[\frac1{2(\pi_i+\pi_j)}-1+\frac{r_i r_j}A\right](\ell_i-\ell_j)^2,
 \quad Q_-=\max(0,-Q).
```

Then $-hH''(p)/n$ is the output average of

```math
j=1-A-X+\frac A{nh}(D^2-gD)
       +\frac R{n^2}\sum b_{ij}d_{ij}(d_{ij}-2)+\frac Q{nh\delta^2}.
```

Singletons give $j\ge1-2a>0$ by the same reasoning as in the three-mask proof. Hence consider only nonsingletons. Let P be the maximum of $\sum b_{ij}$ over the edges crossing any cut of the masks. Every bit defines such a cut. Nonzero weights imply $d_{ij}\ge2$, whence $2B/n\le X\le P\le B$.

## 2. Two tests independent of all weights and counts

The following three simultaneous bounds on a probability vector with at most four positive entries suffice. Take $N=5$.

```math
A\le1/2,\qquad
 1-(2-2/N)A-2B/N-10Q_-/N\ge0,                                          \tag{1}
```

```math
1-A-\frac{A}{2N^2}
 -(1+1/N)P+\frac{P^2}{2B}
 -\left(2+\frac2N+\frac{1}{2N^2}\right)Q_-\ge0.                       \tag{2}
```

Indeed (1) continues to hold if N is replaced by any $n\ge N$, by affinity in $1/n$ and the first bound. Inequality (2) improves as n increases.

First take $1/2\le R\le n/2$. By $D^2-gD\ge-g^2/4$, Cauchy–Schwarz and $\delta\ge2\tanh(\delta/2)$,

```math
j\ge 1-A-X
  +R\big[X^2/B-2X/n-A/n^2\big]
  -Q_-\,(1/R+2/n+R/n^2).
```

For the last term, $1/(nh\delta^2)=(\sinh\delta/\delta)^2/R\le(1+R/n)^2/R$. The lower bound is concave in R when the other quantities are fixed. At $R=1/2$ it decreases in $X\le B$, so (2) applies with $P\ge X$. At $R=n/2$ it is at least
$1-(1+1/(2n))A-2B/n-(9/2)Q_-/n$ by completing the square in X. This is nonnegative by (1).

Now take $R\ge n/2$. For $X\ge2B/n$ the quadratic $-X+R(X^2/B-2X/n)$ is increasing, and its minimum is $-2B/n$. Also $D^2-gD\ge-(n-2)h$. For a fiber containing only nonempty masks, this follows from $D\ge1-np$ as in the three-mask proof. The possible exception for signed weights is verified just below.

To justify the cost $10Q_-/n$ in (1), when $\delta\ge21/4$ unequal posterior probabilities differ in log by at least $\delta$, since their ratio is a nontrivial integer power of $q/p$. On any such pair one of its $r_i$ is at least $21/4+a-3=2.47$, and the other is above $0.106$. Thus $r_i r_j>A/2$, giving $Q\ge0$. Otherwise $1<\delta<21/4$, since $R\ge n/2$. The function $2(1+\cosh\delta)/\delta^2$ is bounded by 10 throughout this interval. Indeed it is below 10 at both endpoints and has only a minimum between them by the monotonicity of $\delta\tanh(\delta/2)$. This proves $1/(nh\delta^2)\le10/n$ in the remaining case.

### If the empty mask collides

For $R\le n(n-2)$, completing the square gives $D^2-gD\ge-g^2/4\ge-(n-2)h$ without any condition on the masks. Now suppose $R>n(n-2)$ and one of the masks, indexed by zero, is empty. Then $h<1/[4(n-1)]\le1/16$, so $z=p/q<7-4\sqrt3<0.072$ and $p<0.067$. The other sizes satisfy $k_i\ge2$. Put $b=\sum_{i\ne0}z^{k_i}\le3z^2$, so $\pi_i=z^{k_i}/(1+b)$. Then

```math
r_0\ge a+\log(1+b)-b\ge a-b^2/2>0.219,\qquad
 r_i\le a+k_i\delta+\log(1+b)-1/(1+z^2)\le k_i\delta-0.75 .
```

For integers $j\ge2$, the quantity $z^j(j-8p)(j\delta-0.75)$ decreases with j. Each factor in the ratio of successive values is bounded by $0.072,2,2$, respectively. Hence

```math
\sum_{i\ne0} z^{k_i}(k_i-8p)r_i\le3z^2(2-8p)(2\delta-0.75)\le8p r_0.
```

For the last inequality, after division by p the expression on the right of the first inequality becomes $6z(1-3z)(-2\log z-0.75)$. It increases up to $z=0.072$ by differentiation and there is below 1.54. Thus $D\le(8-n)p\le(n-2)p$. If $D>0$, use $gD\le(n-2)h$. For $D\le0$ the bound is immediate.

## 3. Certifying (1), (2)

The calculation in [far.py](far.py) uses four sorted entries $p_1\ge p_2\ge p_3\ge p_4$ for the posterior $\pi$, allowing zeros. Omit all terms with a zero factor. All bounds are integer multiples of $2^{-56}$ with outward rounding. Logarithms use the arctanh enclosure explained in [the earlier checker](replicas.md). Begin with $0\le p_i\le1/i$. Tightening each coordinate interval by the ordering and the unit-sum equation always retains the feasible points. Subdivision bisects one of the last three coordinates, which determine the first. On a box with lower and upper endpoints $l_i,u_i$, the maximum of any linear function subject to these intervals and unit sum is obtained by filling from $l_i$ in descending order of the coefficients. Ignoring the ordering during this maximization is harmless for an upper bound.

For $A$, use the tangent to $-x\log x$ at each coordinate midpoint, rounded up to the nearest grid point, and the lower bounds on B from monotonicity of its individual summands. Bound B and P above by the edge weights at the upper endpoints. In (2) this substitution uses monotonicity of $(1+1/N)P-P^2/(2B)$ on $0\le P\le B$. The same substitutions in (1) are immediate.

As in [the three-mask certificate](replicas.md), lowering each $r_i$ before computing Q is valid by monotonicity of the weighted variance written as a minimum over a common center. The code uses two such lower estimates. Each $r_i$ decreases in all four independent entries. For its own coordinate this follows from
$-1/p_i+\sum_{j\ne i} p_j/(p_i+p_j)^2\le-1/(4p_i)$. Thus the point at the upper bounds gives one estimate. The other comes from the scalar $f$ above, minimized over the interval for $p_i$. Take the larger of the two lower bounds and maximize the resulting linear denominator $\sum p_i r_i^-$ over the box to evaluate the lower bracket in Q.

For $x\ge y>0$, $xy\log^2(x/y)$ increases in x and, for fixed x, has its only interior maximum in y at $x/\exp(2)$. Hence one bounds it below by the smaller of the two endpoint values in y, at the smallest x, or by zero on overlapping intervals. If the bracket in Q has a negative lower bound, an upper estimate is used instead, taking the largest x and either the appropriate endpoint in y or $4x^2/\exp(2)$. The comparison $7.38<\exp(2)<7.39$ suffices.

Running `python -B far.py 5` certified 151,216 terminal boxes. The check for $N=6$ separately used 31,638. In the script the final test has denominator cleared by multiplication by $rsN^2$ for the lower endpoint $R=r/s=1/2$. All signs are checked with integers. This proves nonnegativity in every nonsingleton. The maximum possible total is a singleton, obtained by selecting exactly the positive weights. Its contribution is strictly positive.
