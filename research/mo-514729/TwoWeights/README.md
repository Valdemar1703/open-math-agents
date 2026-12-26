# Entropy of a weighted sum of two independent binomial counts

Valdemar1703 · 26 December 2026 · Research note for [MO 514729](https://mathoverflow.net/questions/514729)

Let $L$ and $J$ count successes in two independent groups of $n$ and $m$ coins. All coins have the same success probability $p$. We observe only $Y=w_1 L+w_2 J$. For example, with weights 2 and 3, six units of weight could come from three successes in the first group or two in the second. The number of ways to produce a given total can vary sharply.

**Theorem.** Suppose $w_1,w_2$ are positive real numbers, $n,m$ are nonnegative integers and $n+m>0$. The Shannon entropy $H(p)$ of $Y$, with natural logarithms and $0\log 0=0$, satisfies

```math
-p(1-p) H''(p)\ge 1/144 \qquad (0<p<1).
```

In particular it is strictly concave on the closed interval. The bound is uniform in the two multiplicities and the two weights.

This is a special case of [Neunhäuserer's Conjecture 3.1](https://arxiv.org/html/2609.05546v2#S3). The conjecture permits arbitrarily many distinct positive weights. In the recursive formulation a bit is selected with probability $1-p$, which just reflects the distribution. Unequal success probabilities varying independently are a different question, as [the counterexample on MathOverflow](https://mathoverflow.net/a/518301) illustrates.

**Idea.** Differentiate the two biases separately, then set them equal. Within either group, deleting one or two coins lets us shift indices in the sum for the entropy. For a pair of coins in different groups we use a different cancellation, involving the joint distribution of the two bits given the total. The latter calculation benefits from the fact that the two counts are negatively correlated given their weighted sum. We allow a small loss at some totals. A fourth-moment estimate bounds the average loss.

The proof below is self-contained. It includes a useful auxiliary assertion. Adding any fixed independent finite-support noise to a single binomial count of nonzero weight preserves concavity in the binomial bias. This is the pure derivative estimate in Sections 1–3 and Appendix A.

This is a paper proof produced with Codex (gpt-6.3-astra). It has not been verified by a proof assistant. No priority claim is intended. A [companion check](check.py) compares the formula with direct differentiation on 450 systems. The proof does not depend on these tests.

## 1. Conditional means and the two curvature corrections

If each bit is complemented then the output is reflected about half the total weight, leaving entropy unchanged. Thus suppose $0<p\le1/2$, and set $q=1-p,\ h=pq,\ g=q-p$. Conditional on an occupied bin $Y=s$, set

```math
a=E[L\mid s]/n,\quad b=E[J\mid s]/m,\quad
 x=a-p,\quad y=b-p,\quad A=a(1-a),\quad B=b(1-b),
```

```math
\lambda=\operatorname{Var}(L\mid s)/(nA),\qquad
 \mu=\operatorname{Var}(J\mid s)/(mB).
```

Use zero for a zero denominator. Empty classes are omitted. The bounds $0\le L\le n,\ 0\le J\le m$ give $0\le\lambda\le n,\ 0\le\mu\le m$.

Vary the two class biases separately, differentiating both at p. The common second derivative is the sum of the two pure class derivatives and twice the mixed derivative. In a pure derivative the other class acts as fixed independent noise. For the pure terms use the two index-shift cancellations of Appendix A. For the mixed derivative use the different cancellation in Appendix B. These changes of the integrand each have zero expectation under the same output law. Thus we can use both simultaneously without asserting equality before averaging.

Here are the resulting formulas with the normalization $-h^2H''$. For a class of size n and $0<a<1$, put

```math
z=q-a,\qquad u=a/p,\quad v=(1-a)/q,\qquad
 \varphi(t)=t-1-\log t,
```

```math
U=\int_0^1\varphi(v+t(u-v))\,dt,\qquad
 T=q\varphi(u)+p\varphi(v),\qquad
 \widehat T=q\varphi(1/u)+p\varphi(1/v).
```

The class contribution is

```math
C_n(a,\lambda)=n x^2+n(n-1)x^2 U+n(\lambda-1)A T+
 \frac{n(\lambda-1)^2}{n-1}\frac{g z A}{2h}. \tag{1}
```

Indeed, for $n\ge2$ the conditional covariance of two distinct bits of this class is $(\lambda-1)A/(n-1)$ by exchangeability. Appendix A gives the substitution explicitly. For a single bit use $C_1=x^2$, since the individual mass is affine. When $a=0,1$, all the bits of the class are determined and the formula reads $C_n=n x^2+n(n-1)x^2 U$, with an integrable endpoint logarithm. The contribution for J uses the same formula with b,m,$\mu$.

From now on in the mixed calculation both groups are nonempty. If either count is determined then both are, since the total is given. Otherwise their conditional correlation is $-1$. Hence for a specified light and heavy bit the posterior covariance is

```math
c=-\rho\sqrt{AB},\qquad \rho=\sqrt{\lambda\mu/(nm)}\ \in(0,1].
```

The names of the two classes here and below refer only to their roles in the calculation. When necessary we interchange them within a bin. For two binary posterior variables with means a,b and covariance c, let $P_{ij}$ denote their joint probabilities and $R_{ij}$ the products of the marginal probabilities. Set $D_{ij}=P_{ij}\log(P_{ij}/R_{ij})-P_{ij}+R_{ij}$, with zero mass terms understood by continuity. Set

```math
K_p(a,b,c)=\frac qpD_{11}+\frac pqD_{00}-D_{10}-D_{01}.
```

The combined curvature identity from the two calculations is

```math
-h^2H''=E[C_n(a,\lambda)+C_m(b,\mu)+2hnm K_p(a,b,c)]. \tag{2}
```

A deterministic count gives zero cross term because conditioning then leaves independent uniform choices in each class. When a class is empty there is no cross term.

## 2. A uniform lower bound for each pure contribution

We will use

```math
C_n(a,\lambda)\ \ge\ n\max(1/10,\lambda)x^2
 \qquad(0\le\lambda\le1). \tag{3}
```

For $n=1$ or $a=0,1$ this is immediate. If $a=p$, the last term of (1) is nonnegative and all the others vanish. Otherwise put

```math
k=n-1,\quad r=1-\lambda,\quad P=x^2/A,\quad
 D=T+\widehat T,\quad M=\max(u,v).
```

By direct algebra $D-P=P g(q-a)/h$. Equation (1) divided by $n x^2$ reads

```math
R=1+kU-rT/P+r^2(D-P)/(2kP^2).
```

We use $T^2\le2UD$, proved by the two integral Cauchy–Schwarz inequalities in Appendix A. Also when $M\le4$, $\widehat T\ge T/4$, so $\widehat T\ge D/5$. In fact $\varphi(1/t)\ge\varphi(t)$ for $0<t\le1$, and $\varphi(1/t)\ge\varphi(t)/t$ for $t\ge1$. These follow by differentiation or from the elementary bounds on $\log t$. When $M>4$, Jensen gives $U\ge\varphi((u+v)/2)\ge\varphi(2)>1/4$.

If $D\ge P$, AM–GM on the two nonnegative terms involving k gives

```math
R\ge 1-\frac{rT}{D(1+\sqrt{1-P/D})}.
```

In particular $R\ge1-r=\lambda$. If $M\le4$ this is also at least $1/5$. If $M>4$ and $D/P\le21/20$, use $R\ge1+U-T/P>1/5$. If $D/P>21/20$ then $\sqrt{1-P/D}>1/5$, giving $R>1/6$.

If $D<P$, then $a>q$ and $g>0$. Set $e=(P-D)/P=g(a-q)/h$. We have $\widehat T\ge e$. Indeed, putting $\beta=1-a,\ t=(a-q)/p\in(0,1)$, the bound $\varphi(q/\beta)\ge(q/\beta-1)^2/(2q/\beta)$ gives $2h\widehat T\ge p^2 x^2/\beta$. Also

```math
x^2=\big(g(1-t/2)+t/2\big)^2\ge 2gt(1-t/2)\ge2gt(1-t).
```

Since $\beta=p(1-t)$, these give the claim. Consequently

```math
R\ge1+kU-r(T+e/2)/P
 \ge1+kU-r(D-\widehat T/2)/P.
```

This is at least $\lambda$, and at least $1/10$ by the alternatives $M\le4$ or $M>4$. This proves (3).

## 3. Large conditional variances

Write

```math
V=x^2U+AT,\qquad W=V+g(q-a)A/(2h).
```

Two scalar bounds that we need are

```math
V\ge x^2/4\quad(0\le a\le1),\qquad
 W\ge x^2/4\quad(q\le a\le1). \tag{4}
```

For completeness, expanding the integral gives

```math
W=x^2+\frac{g(h+g^2)}{2h}x+\frac{g^2}{2}
 -q^2a\log(a/p)-p^2(1-a)\log((1-a)/q).
```

As a function of a, $V(p)=V'(p)=0$, and

```math
V''(a)=2-\frac{q^2}a-\frac{p^2}{1-a}+\frac{g(1+q-3a)}h
```

is concave. Hence $V(a)/(a-p)^2=\int_0^1(1-t)V''(p+t(a-p))dt$ is concave. The continuous endpoint values are $1/(2q)+\log q$ and $1/(2p)+\log p$, each at least $1-\log2>1/4$. This proves the first inequality.

For the second, $W''(a)=1-(q-a)^2/A$ decreases on $[q,1)$. At $a=q$,

```math
W'(q)=\frac{g(1-h)}{2h}-(1-2h)\log(q/p)\ge g/2
```

by $\log(q/p)\le g/(2h)$, the trapezoid bound for the reciprocal function. Thus $W-x^2/4$ starts with nonnegative derivative and has decreasing second derivative, so its minimum over $[q,1]$ occurs at an endpoint. At q and 1 we have $W=V$, proving the claim.

For $\lambda\ge1$, (1) and (4) now give

```math
C_n\ge n(3/4+\lambda/4)x^2+
 \begin{cases}
  (\lambda-1)^2 g(q-a)A/(2h),&a\le q,\\
  0,&a\ge q .
 \end{cases} \tag{5}
```

Indeed the U and T terms give at least $n(\lambda-1)V$. When $a\ge q$, the term with factor $g(q-a)$ is nonpositive, and $(\lambda-1)/(n-1)\le1$ permits combining it with the lower bound $n(\lambda-1)V$ into $n(\lambda-1)W$. For a single bit with $\lambda=1$ the bound holds directly.

## 4. A cubic improvement for the cross pair

The second derivative in c is

```math
K_p''(c)=\frac q{pP_{11}}+\frac p{qP_{00}}-\frac1{P_{10}}-\frac1{P_{01}},
 \qquad h K_p''(0)=\frac{(q-a)(q-b)}{AB}.
```

It decreases with c and $K_p(0)=K_p'(0)=0$. Thus for $c\le0$, the cross term is nonnegative whenever $(q-a)(q-b)\ge0$. When it could be negative, rename classes so $a<q<b$, and put $z=q-a,\ t=b-q$. We have

```math
hK_p(a,b,c)\ge -\tfrac12\rho^2(1-2\rho/3) z t. \tag{6}
```

To see this, integrate the second derivative from 0 to c. Over the basic quadratic lower bound, retain only the improvement from the $P_{10}$ denominator. With $l=a(1-b)$, this gain is at least

```math
h|c|^3\int_0^1\frac{v(1-v)}{l(l+v|c|)}\,dv
 \ \ge\ \frac{h|c|^3}{6l(l+|c|/2)}
```

by Jensen with the symmetric density $6v(1-v)$. Put $u_0^2=ap/((1-a)q), v_0^2=(1-b)q/(bp)$, both at most one. Then

```math
\frac{h(AB)^{3/2}}{l(l+|c|/2)zt}
 =\frac{1}{(1-u_0^2)(1-v_0^2)(u_0v_0+\rho/2)}
 \ge2
```

since $(1-u_0^2)(1-v_0^2)\le(1-u_0v_0)^2$ and $(1-u)^2(u+1/2)\le1/2$ on $[0,1]$. This proves (6), including zero joint cells by continuity.

## 5. A small allowance for the low-mean class

Continue with $a<q<b$. Define

```math
P_0=(p/q)z-\max(0,-x),\qquad \theta=1/27 .
```

This is nonnegative. It equals $p z/q$ if $a\ge p$ and $ga/q$ otherwise. We claim

```math
\frac{g z A}{2h}+\theta A^2\ge P_0^2. \tag{7}
```

Indeed if $a\ge p$, then $A\ge h,\ z\le g$. If $a<p$, then $z\ge g,\ 1-a\ge q$ and $P_0=ga/q$. In both cases

```math
\frac{g z A}{2h}\ \ge\ \frac{q^2}{2p^2}P_0^2,\qquad
 P_0^2\ \le\ \frac{p^2}{q^2}\frac{g^2}{h^2}A^2 .
```

These two estimates imply (7) as

```math
\frac{g^2}{h^2}\left[(p/q)^2-\tfrac12\right]
 =\frac{(1-u)^2(u-1/2)}{u}\le 1/27,\qquad u=(p/q)^2.
```

For $u\le1/2$ this is automatic. Otherwise bound the expression by $(1-u)^2(2u-1)$, whose maximum is $1/27$.

Set $l_0=\max(\lambda-1,0)$, and let $E_n=\theta(\lambda A)^2$ when $\lambda>1$, zero otherwise. The class lower bounds (3), (5) and (7) yield

```math
C_n+E_n\ge n(1/16+\lambda/4)x^2+l_0^2P_0^2. \tag{8}
```

For $\lambda\le1$ use $\max(1/10,\lambda)\ge1/16+\lambda/4$. For the higher mean class,

```math
C_m\ge (m/16+m\mu/4+\mu/4)y^2. \tag{9}
```

If $\mu\ge1$ this is immediate from (5) and $\mu\le m$. If $\mu\le1,\ m\ge2$ use (3) and $\max(1/10,\mu)\ge1/16+3\mu/8$. A single nondeterministic bit has $\mu=1$.

## 6. Combining the terms per output

The mixed loss in (2) is at most $\lambda\mu(1-2\rho/3)zt$ by (6). Since $t+g=y$, the part $\mu(1-2\rho/3)gt$ costs at most $\mu y^2/4$, covered by (9). For the rest, $t\le(p/q)y$, and

```math
(p/q)(\lambda z-g)\le\lambda|x|+l_0P_0 .
```

For $\lambda\le1$ use $\lambda z-g=(\lambda-1)g-\lambda x$. When $\lambda>1$, use $\lambda z-g=(\lambda-1)z-x$ and the definition of $P_0$. This proves that the remaining loss is at most

```math
\mu(1-2\rho/3)y\,(\lambda|x|+l_0P_0).
```

If the coefficient $\lambda z-g$ was negative, there was no further positive cost to bound.

Complete squares against $n\lambda x^2/4$ and $l_0^2P_0^2$ in (8). The total further amount needed is at most

```math
\mu^2(1-2\rho/3)^2y^2\left(\frac{\lambda}{n}+\frac14\right)
 \le m\mu y^2/4,
```

which is supplied by (9). The last inequality follows from $\mu/m\le1,\ \rho^2=\lambda\mu/(nm)$ and
$(1-2\rho/3)^2(\rho^2+1/4)\le1/4$ on $[0,1]$, since the derivative of the left-hand side is $(2\rho-3)(2\rho-1)(4\rho-1)/9$ and evaluating the original expression at the endpoints and the two interior critical points gives the claim.

We therefore have a lower bound $(nx^2+my^2)/16-E_n$ in every bin of the possible negative-cross case. In the nonnegative-cross case (3) and (5) give the bound even without the allowance. Deterministic counts are also covered. Because the names of the two classes can change between bins, we may always subtract the allowances of **both** original classes as an upper bound on the loss.

## 7. Averaging the allowance

For a fixed original class, no allowance is charged unless $n\ge2$. The conditional variance obeys

```math
E[(\lambda A)^2]\le E[(L-np)^4]/n^2
 =h\left[3h+(1-6h)/n\right]\le3h/4 \quad(n\ge2).
```

The first bound uses $\operatorname{Var}(L\mid Y)\le E[(L-np)^2\mid Y]$ and conditional Jensen. The fourth moment follows by expanding the sum of independent centered bits. The bracket is between $1/2$ and $3h$ in whichever order those endpoints occur. Thus the sum of the two expected allowances is at most $2(1/27)(3h/4)=h/18$.

Finally $Y-EY=nw_1x+mw_2 y$. Cauchy–Schwarz and independence give

```math
(nw_1^2+mw_2^2)E[nx^2+my^2]\ \ge\ \operatorname{Var}(Y)
 =h(nw_1^2+mw_2^2).
```

Taking expectations of the preceding estimates in (2) yields

```math
-h^2 H''\ge h/16-h/18=h/144 .
```

This proves the claim. If a class is empty, the surviving binomial class alone gives the bound from the pure-class formulas with deterministic count. For the closed interval, $H(p)-h_{\rm bin}(p)/144$ is concave in the interior, where $h_{\rm bin}$ is the binary entropy. It extends continuously to both endpoints, and binary entropy is strictly concave there as well.

## Appendix A. Computing a pure class derivative

Here only the n coins of weight w vary. The rest of the output is fixed independent noise with finite support. Its law need not be log-concave. Let $f_s,b_s^*,r_s$ be the output masses at s when the group has $n,n-1,n-2$ coins, respectively. A subscript $s-j$ in this appendix stands for $s-jw$. The support for a fixed group size is constant throughout the open bias interval. Assume first that $n\ge2$.

Direct differentiation of the convolution gives

```math
b_s^*=q r_s+p r_{s-1},\qquad f_s=q b_s^*+p b_{s-1}^*,
```

```math
f_s'=n(b_{s-1}^*-b_s^*),\qquad
 f_s''=n(n-1)(r_{s-2}-2r_{s-1}+r_s).
```

On each occupied output let

```math
u=b_{s-1}^*/f_s,\quad v=b_s^*/f_s,\quad d=u-v=x/h,\qquad
 X=r_{s-2}/f_s,\quad Z=r_s/f_s,\quad M=r_{s-1}/f_s.
```

These u and v agree with Section 1 by conditioning on any one of the coins. Two finite changes of index give

```math
-\sum_s(r_{s-2}-2r_{s-1}+r_s)\log f_s
 =E[(X-M)\log u+(Z-M)\log v],
```

```math
E\left[\frac{(X-M)^2}{u}-\frac{(Z-M)^2}{v}\right]=0.
```

For the first equality the extra terms cancel on shifting
$(r_{s-2}-r_{s-1})\log b_{s-1}^*$ against $(r_s-r_{s-1})\log b_s^*$. In the second, the summands after weighting are translates of $(r_{s-1}-r_s)^2/b_s^*$. If a denominator or logarithm argument vanishes, its accompanying numerator or coefficient is zero and we set that term to zero. Indeed a vanishing one-deletion mass forces both contributing two-deletion masses to vanish, since both coefficients are positive. The same holds for all three two-deletion masses when the full mass vanishes. Write

```math
G=(X-M)\log u+(Z-M)\log v-\frac g2
          \left[\frac{(X-M)^2}{u}-\frac{(Z-M)^2}{v}\right].
```

Since $\sum_s f_s''=0$, differentiation gives

```math
-H_{\rm pure}''=E[n^2 d^2-n(n-1)G].
```

Put $\gamma=(\lambda-1)A/(n-1)$ and $\eta=\gamma/h^2$. Conditional exchangeability gives

```math
X=u^2+q^2\eta,\quad M=uv-h\eta,\quad Z=v^2+p^2\eta .
```

Thus $X-M=ud+q\eta,\ Z-M=-vd+p\eta$. For $0<a<1$ direct expansion, using $u=1+qd,\ v=1-pd$, yields

```math
d(u\log u-v\log v)=d^2(1+gd/2-U),\qquad q\log u+p\log v=gd-T,
```

```math
\frac{(X-M)^2}{u}-\frac{(Z-M)^2}{v}=d^3+2d\eta+\frac{q-a}{uv}\eta^2 .
```

Consequently $G=d^2(1-U)-\eta T-g(q-a)\eta^2/(2uv)$. Multiplying $n^2d^2-n(n-1)G$ by $h^2$ gives (1), since $uv=A/h$. At $a=0,1$ the covariance is zero, the formulas with a zero coefficient give $G=d^2(1-U)$ directly, and U is finite. Specifically $G=q^{-2}\log(1/q)+g/(2q^3)$ at zero and $G=p^{-2}\log(1/p)-g/(2p^3)$ at one. For one coin $f_s''=0$, hence the contribution is just $x^2$.

### The integral estimate for Section 2

Take $0<a<1$. With $r=v+td$, write $I_1=\int_0^1 (r-1)^2/r\,dt$ and $I_2=\int_0^1 (r-1)^2/r^2\,dt$. Integrate the derivatives of $(t-p)\varphi(r)$ and $(t-p)\varphi(1/r)$. Since $r-1=(t-p)d$, we obtain

```math
T=U+I_1,\qquad\widehat T=I_1-U+I_2,\qquad D=2I_1+I_2 .
```

In particular $I_1-U=\int_0^1\varphi(1/r)\,dt$. For $r>0$, apply Cauchy–Schwarz to the integral of $|s-1|/s^2$ over the interval with endpoints 1 and r. The factors are the square roots of $|s-1|/s$ and $|s-1|/s^3$. Their squared integrals are $\varphi(r)$ and $(r-1)^2/(2r^2)$. The original integral is $\varphi(1/r)$. Applying Cauchy–Schwarz once more, now to the integral in t, gives

```math
(I_1-U)^2\le U I_2/2,\qquad
 T^2=4 U I_1+(I_1-U)^2\le 2 U D.
```

For a single group of nonzero weight with arbitrary fixed finite independent noise, (3) and (5) now show $-h^2 H_{\rm pure}''\ge (n/10)E[x^2]$ on the first half of the interval. This is strictly positive when $n>0$ by looking at an extreme output. Complementing the varying bits and changing the sign of their weight covers the other half. This proves the auxiliary assertion.

## Appendix B. Computing the mixed derivative

Give two individual coins $i$ and $j$ distinct parameters. Evaluate partial derivatives at the common bias p, with all other coins held fixed. In this appendix $f_s$ is the original output law, and $f_{-i},f_{-j},f_{-ij}$ omit the indicated coins. The marginal means of these two bits given s are $a$ and $b$. Set $p_1=p,\ p_0=q,\ \epsilon_1=1,\ \epsilon_0=-1$.

Where $P_{uv}>0$, Bayes' formula gives

```math
\log\frac{P_{uv}}{R_{uv}}
 =\log f_s+\log f_{-ij}(s-uw_i-vw_j)
 -\log f_{-i}(s-uw_i)-\log f_{-j}(s-vw_j).
```

Multiply by $f_s P_{uv}\epsilon_u\epsilon_v/(p_u p_v)$ and sum over all s and both bits. The factor $f_s P_{uv}/(p_u p_v)$ is $f_{-ij}(s-uw_i-vw_j)$. After shifting the summation index to that residual output, the last three logarithms are each independent of at least one of the two bit values. Thus they cancel in the signed sum, leaving $\sum_s \partial_i\partial_j f_s\log f_s$. All logarithms in this argument occur on the indicated support.

The signed sum with the remaining linear terms $-P_{uv}+R_{uv}$ in place of $P_{uv}\log(P_{uv}/R_{uv})$ is $E[(a-p)(b-p)]/h^2$, since $E[P_{uv}]=p_u p_v$ and the signed sum of the product of the marginals factors. This equals $\sum_s(\partial_i f_s)(\partial_j f_s)/f_s$ by the one-bit score formula. Adding the two sums shows that

```math
-h^2 \partial_i\partial_j H=h E[K_p(a,b,c)].
```

At a zero joint probability use the zero convention only for the logarithmic product and keep the term $R_{uv}$. If a marginal is deterministic all four discrepancies are zero. Summing over the $nm$ pairs between the groups and including both orders yields exactly the mixed term in (2).

## Sources and scope

The [original article](https://arxiv.org/abs/2609.05546) and [MathOverflow discussion](https://mathoverflow.net/questions/514729) give the recursive and weighted formulations. For the unweighted case with independent unequal biases see [Hillion and Johnson, Theorem 1.2](https://arxiv.org/pdf/1503.01570#page=2). For an earlier binomial convolution result with an initial sum of Bernoulli variables see [Hillion, Theorem 1.1](https://doi.org/10.1214/ECP.v17-1707). Related work on special weighted systems includes [koganei's proof guide](https://github.com/koganei/open-math-agents/blob/721d190f47b5d90c0616dc8cae076aff385ce805/research/mo-514729-entropy/README.md), including two well-separated groups. Thanks to brownjasonlee for the one-bit deletion calculation at fair bias in [LeftToSolve note 3146253](https://lefttosolve.com/api/desk/board?problem=mo-514729&since=3146252). These references provide context. Neither the finite experiments nor an unverified external claim is needed for the proof.
