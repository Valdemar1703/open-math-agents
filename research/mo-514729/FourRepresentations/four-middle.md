# An intermediate interval through four masks

**Theorem.** Under the hypotheses of [the fair-bias theorem](four-center.md), with $n\ge5$, put $x=\sqrt n\,\operatorname{atanh}(2p-1)$. Then

```math
3/125\le x^2\le1/2 \quad\Longrightarrow\quad H''(p)<0 .
```

This is a computer-assisted mathematical proof. It uses a four-variable inequality on a compact cube, verified by [middle_exact.cpp](middle_exact.cpp) with outward integer bounds. It has not been formalized in Lean.

## 1. Removing the parameter from the search

Use the notation of [the interval proof](four-interval.md) through its equation (2). Thus $r=1/n,\ h=1-rb^2,\ b=\sqrt n\tanh(x/\sqrt n)$, $Z=\cosh^n(x/\sqrt n)$, $N(x)=hZJ(x)$, $J(x)=-p(1-p)H''(p)/n$. Assume $x>0$ by reflection. Set $s=x^2,\ k=xb$. In one fiber of size M the standardized fair scores z now give a row vector $y=xz$. Write $\overline f$ for the arithmetic mean across the M rows. Define

```math
\pi_i=\frac{e^{y_i}}{\sum_j e^{y_j}},\quad \ell_i=-\log\pi_i,
 \qquad \mu=\sum_i\pi_i y_i .
```

Use the operator $\mathcal S f(y)=(f(y)+f(-y))/2$, recomputing the posterior on negation. Write

```math
A=\mathcal S\overline{e^y},\qquad
 L_j=\mathcal S\overline{e^y\ell y^j},\quad
 V=\mathcal S\overline{e^y(y-\mu)^2},\qquad
 m_j=\overline{y^j},\quad H_2=(\log M-1)m_2+m_1^2 .
```

The outer fair expectation is invariant under negation of the scores. By (2) in the preceding proof,

```math
sN(x)=E[(s-rk^2)A+L_2-V-2(1-r)kL_1+((1-r)k^2-s)L_0],
 \qquad sN(0)=E[s(1-\log M)+H_2].
```

The two appearances of $s$ in the last expression come from the scaling $y=xz$. Indeed the loss derivative of order two is the logarithmic term less a conditional variance.

Let $c=-1.05,\ d=0.3,\ \epsilon=1/500$. The following correction has nonpositive fair expectation:

```math
c s(m_2-s)+d(m_4-(3-2r)s^2)
  +\epsilon\,[\overline{\cosh(3y)}-1-4.5 m_2-25s^2] .                     \tag{1}
```

The first two terms average to zero by the fair second and fourth moments. Also $E\overline{\cosh(3y)}\le e^{9s/2}$ and $e^{9s/2}-1-4.5s\le25s^2$ by the power series, testing the quotient at $s=1/2$.

Let P be the first integrand for $sN(x)$ minus $1-2s$ times the one for $sN(0)$, plus (1). We will show $P>0$ for each row vector. Since $1-2s\ge0$, this proves $N(x)>0$ from $N(0)>0$.

For the compact check set $D_0=1-\log M$ and define

```math
\begin{aligned}
 P_0&=L_2-V-H_2+d m_4+\epsilon(\overline{\cosh(3y)}-1-4.5m_2),\\
 P_1&=A-L_0-2(1-r)L_1+2H_2-D_0+c m_2,\\
 P_2&=(1-4r/3)L_0-rA+2D_0-c-d(3-2r)-25\epsilon+\tau L_1.
\end{aligned}
```

Then

```math
P\ge \min_{(r,\tau)\in\mathcal E}(P_0+sP_1+s^2P_2),
 \qquad
 \mathcal E=\{(0,0),(1/5,0),(1/5,2/15)\}.                               \tag{2}
```

In fact $0\le s-k\le rs^2/3$, and $0\le s^2-k^2\le2rs^3/3\le rs^2/3$. On replacing k by s we need to restore $2(1-r)(s-k)L_1$ and $(k^2-s^2)((1-r)L_0-rA)$. The first has a coefficient divided by $s^2$ between zero and $2r/3$. The second is bounded below by $-rs^2L_0/3$. The lower polynomial is affine in $r,\tau$, so its minimum over the resulting triangle is at a vertex. The code just takes the worse coefficient of $L_1$ when $r=1/5$.

## 2. Bounding the region with a large coordinate

For any M at most four, $\sum\pi_i\ell_i\le\log 4$ and $\sum\pi_i\ell_i^2\le16/\exp(2)$, since the maximum of $t\log^2t$ is $4/\exp(2)$. The variances of y and $\ell$ under $\pi$ are the same. In the exact P, the coefficient of $\ell_i$ inside the exponential weighting is

```math
y_i^2-2(1-r)k y_i+(1-r)k^2-s\ge-s .
```

The losses from this term and V together are bounded in magnitude on the unfavorable side by $3\overline{\cosh y}$. Moreover $H_2\le(\log4)m_2$ and $s\le1/2$. It follows that

```math
P\ge \overline{f(y)}-1,\qquad
 f(y)=\tfrac1{500}\cosh(3y)+0.3y^4-2y^2-3\cosh y .
```

Writing $u=\cosh y$, the two hyperbolic terms give $0.008u^3-3.006u$, bounded below by $-23$ by differentiation. The remaining polynomial is at least $-10/3$, so $f>-27$. When $|y|\ge4$, $u\ge27$ and both parts increase with $|y|$, giving $f>120$. Thus a single such coordinate suffices because $M\le4$.

## 3. Upper bounds on pure second derivatives

It remains to certify positivity of each quadratic in (2) on the cube $[-4,4]^M$. On a subcube let $T$ bound $|y_i|$ for all coordinates. Define

```math
K_0=\log M-1+1/M,\qquad K=K_0+2T,\quad g=\cosh T.
```

We use the following upper bounds on $M\partial_{ii}P_j$:

```math
\begin{aligned}
 H_0&=6gT^2(K+2)+12dT^2+9\epsilon(\cosh(3T)-1),\\
 H_1&=g[1+2T(K+2)]+4K_0,\\
 H_2^*&=g[K+\tfrac2{15}(2K+T(K+2))].
\end{aligned}                                                          \tag{3}
```

To verify them, write $\pi_i(t),\ell_i(t),\mu(t)$ for the posterior, negative log and weighted mean of y under weights $e^{t y_i}$. Set
$C_i(t)=\ell_i(t)-1+\pi_i(t)$ and $J_i(t)=e^{t y_i} C_i(t)$. Then $C_i\ge0$,

```math
C_i'=(1-\pi_i)(\mu-y_i),\qquad
 C_i''=(1-\pi_i)\operatorname{Var}_{\pi}(y)+\pi_i(\mu-y_i)^2 .
```

For $0\le t\le1$, $C_i\le K$ since $C_i(0)=K_0$ and $|C_i'|\le2T$. Thus $|\mathcal S J_i'|\le gT(K+2)$. Also

```math
J_i''=e^{t y_i}[y_i^2 C_i+2y_i(1-\pi_i)(\mu-y_i)+C_i'']
 \le e^{t y_i} T^2(K+2).
```

Here $2y_i(\mu-y_i)\le\mu^2/2$, $C_i''\le2\operatorname{Var}_{\pi}(y)$, and $\mu^2+\operatorname{Var}_{\pi}(y)\le T^2$. Symmetrizing yields $\mathcal S J_i''\le gT^2(K+2)$.

Now $M\partial_{ii}\overline{e^{ty}\ell(t)}=t^2 J_i(t)$. Its first two t derivatives at $t=1$ after symmetrization are the pure second derivatives in $y_i$ of $M L_1$ and $M(L_2-V)$, respectively. In $M P_0$, the subtraction of $M H_2$ removes $2K_0$ from this last derivative. Thus the relevant part is
$2(\mathcal S J_i(1)-K_0)+4\mathcal S J_i'(1)+\mathcal S J_i''(1)$.
Since $\mathcal S J_i'(0)=0$, integration gives the factor $1+4+1=6$ in $H_0$. The other two bounds follow directly from the estimates for $J_i,J_i'$, dropping terms with a favorable sign. This proves (3).

## 4. Checking the continuous cube

On an interval of length a, any twice differentiable function with second derivative at most H lies at least as high as its linear endpoint interpolation minus $a^2 H/8$. Apply this in each coordinate, keeping s fixed. On an M-dimensional cube of side a, the quadratic $M(P_0+sP_1+s^2P_2)$ is at least its multilinear interpolation minus

```math
\frac{M a^2}{8}(H_0+s H_1+s^2H_2^*).
```

It suffices to subtract these three coefficient bounds at each vertex and check the remaining quadratic strictly positive for $3/125\le s\le1/2$. Endpoints and the discriminant in the case of an interior minimum give an exact test. This argument uses a separate interpolation for each of the three parameter vertices. Taking the lesser of the two allowed values at the right edge of the parameter triangle at each cube vertex only lowers the bound.

The program [middle_exact.cpp](middle_exact.cpp) bisects every inconclusive cube along all axes. It uses permutation and simultaneous sign symmetry to keep $y_1\ge\cdots\ge y_M,\ y_1\ge |y_M|$. At a given dyadic level these inequalities exclude interiors of whole boxes with unsorted lower endpoints, negative first lower endpoint or nonpositive sum of the first and last upper endpoints. Boundary points are covered by closure. Every accepted box has certified all its vertices without requiring them individually to obey the ordering. The depth cap raises a failure on any undecided box.

The run gave the following counts.

| M | Terminal boxes | Corner tests |
|---|---:|---:|
| 1 | 36 | 107 |
| 2 | 1,204 | 5,253 |
| 3 | 57,162 | 468,355 |
| 4 | 2,113,520 | 34,079,946 |

## 5. Arithmetic and reproduction

On Windows the local build used [compile_exact.cmd](compile_exact.cmd) in this directory and ran the resulting program. On platforms with standard 128-bit integer extensions a C++20 build of the same source uses its other integer arithmetic branch. No floating-point sign tests are required.

* Coordinates are dyadic with denominators at most $2^{11}$. Interval endpoints use signed integer multiples of $2^{-42}$. A product uses a signed 128-bit intermediate and mathematical floor after shifting, with one additional unit for the upper bound. Division by positive small integers rounds outward from the truncated quotient. Ratios of nonnegative full products use exact wide division. Neither a square nor a square divided by a positive interval assumes the input has fixed sign.
* The exponential enclosure takes the Taylor series through degree 22 at $|z|/16\le3/4$. The omitted tail is below one unit by comparison with the geometric series starting at degree 23 with successive ratio $1/32$. Four squarings and a reciprocal for negative arguments complete the calculation. All exponential arguments have absolute value at most 12.
* To bound a logarithm, normalize by a power of two to $1\le u\le2$, form $t=(u-1)/(u+1)$, and evaluate $2t\sum_{j=0}^{19} t^{2j}/(2j+1)$ with downward rounding. Computing t loses less than one unit and its squared argument less than two. The series in $t^2$ is at most $9/8$ with derivative at most $81/64$. Rounding a coefficient and a product at each Horner step costs at most $2\cdot9/8$ units in total. The omitted series tail is below one unit. Together the error in the whole logarithm of the normalized argument is below 16 units, including the last product and doubling. The same bound is used for $\log 2$ and propagated with the signed power-of-two exponent.
* The interval calculations stay well inside the signed range of $2^{21}$ in unscaled units. For example $|y|\le4,\ e^{|y|}<55,\ \cosh(3y)<82000$, the sum of the latter values is at most 328000, and the interpolation cost is at most eight times $H_0<30000$ or either smaller bound. The exponential products, full ratios and discriminant comparisons use double-width intermediates. Each endpoint quadratic evaluation rounds at most two integer units toward an incorrect sign, so it requires a margin above two units. In the convex case a nonnegative derivative at the lower endpoint is tested with downward division. The discriminant test compares exact integer products.
* The optional speedup in the code stores previously computed lower bounds at vertices. Its index can collide but a hit requires the exact full tuple of grid indices, packed into 15 bits per coordinate. The stored entries are invalidated between choices of M.

This completes the proof of (2) on the cube and hence of the theorem.
