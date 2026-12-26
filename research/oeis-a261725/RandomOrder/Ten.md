# A power below ten for the greedy decimal walk

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

This paper note treats [OEIS A261725](https://oeis.org/A261725), indexed from zero. The sequence starts at $a(0)=0$ and always takes the least unused nonnegative integer obtainable by changing exactly one decimal digit by one, allowing leading zeroes.

**Theorem.** For all sufficiently large $n$,

$$
 a(n)<n^{9.94}.
$$

We do not give an effective threshold. The permutation conjecture stays open. The proof uses a finite exact arithmetic certificate [ten.py](ten.py). It builds on the weighted counting ideas in [Rates.md](https://github.com/Valdemar1703/open-math-agents/blob/5859f7c39d32383926845ebb3a0e9f8c335e0e09/research/oeis-a261725/PolynomialRate/Rates.md).

The new ingredients are a way to allocate the weight of a descent using one extra digit position, and a comparison of the entropies above and below a fixed digit cut. The latter uses a narrow band of high digit sums, so that one probability ratio at a low prefix controls both estimates.

## 1. Scan and notation

Restrict the greedy walk from zero to $[0,10^d)$ and stop at the first vertex without an unused neighbor in this interval. Let $V$ be the set of its $N=N_d$ visits. The scan is exactly the part of the original walk before its first exit. Every available internal move is cheaper than an exit, and at the terminal one can add $10^d$. Include that terminal as a source of a rise in position $d$ for counting purposes.

Let $e_j=10^j$ and let $x_j$ denote digit $j$ of $x$. Position zero denotes the units. Let $i(x)$ denote the position changed on leaving a vertex. Write

$$
 \sigma_k(x)=\sum_{j=k}^{d-1}x_j,\qquad
 s=\lfloor\theta d\rfloor,\quad \theta=102/1000,\qquad \sigma=\sigma_s .
$$

Positions below $s$ are low. The others are high. Let $H$ be the sources of high rises and $G$ the set of all visits except sources of high falls. Thus $H\subseteq G\subseteq V$. For $t\ge1$ put

$$
 w_t(x)=t^{\sigma(x)},\qquad Z(t)=\sum_{x\in G}w_t(x).
$$

We use three consequences of the order rule.

1. For $x\in G$, every permitted high decrement occurred earlier. This applies even to a low fall, since a high decrement is a smaller candidate.
2. For $x\in H$, every permitted low neighbor occurred earlier. No such neighbor belongs to $H$. If both did, the earlier high rise would have left a smaller available candidate.
3. For $x\in H$, $s\le j<i(x)$ and $x_j<9$, the point $y=x+e_j$ occurred earlier. At $y$, the vertex $x$ was still available. Hence $y$ fell at $b=i(y)\ge j$. If $b=j$, that step went directly to $x$. This can happen for at most one $j$ per source $x$.

Every fall in $\sigma$ from $k+1$ to $k$ can be paired with a distinct earlier rise from $k$ to $k+1$, since the scan starts at zero.

## 2. A weighted lower bound

Set $T=1.30$ and $\lambda=1.539$. We prove

$$
 Z(T)\ge \sum_{x\in H}T^{\sigma(x)}
       \ge\lambda^{d-s}/14 .
 \tag{1}
$$

For $s\le j\le d$ use $w_j^*(x)=\lambda^{j-s} T^{\sigma_j(x)}$. A rise in position at least $j$ within the scan increases this weight by $(T-1)w_j^*(x)$. A fall in such a position decreases it by $(T-1)w_j^*(x)/T$. The weight at the last vertex is at least the initial weight. Telescoping and then adding the nonnegative terminal contribution on the right gives

$$
 \sum_{y\in V\setminus G}\sum_{j=s}^{i(y)} w_j^*(y)/T
 \ \le\
 \sum_{x\in H}\sum_{j=s}^{i(x)} w_j^*(x).
 \tag{2}
$$

### Allocating a descent

Use a state $v\in[-1,1.8]$ and maps $F_a$ of this interval into itself. At each vertex read the digits in increasing order starting with $v_s=0$ and $v_{j+1}=F_{x_j}(v_j)$. Put

$$
 r_a=\lambda/T^a,\qquad q_a(v)=1+v-r_a F_a(v)\ge0,\qquad q_{10}(v)=0.
$$

At a high fall from $y$ in position $b$ allocate $q_{y_j}(v_j)w_j^*(y)/T$ to each scale $s\le j<b$ and $(1+v_b)w_b^*(y)/T$ to the last scale. These amounts are nonnegative. They sum exactly to the budget on the left of (2) for $y$, since $w_{j+1}^*=r_{y_j}w_j^*$ makes the state terms telescope. Allowing a negative state permits spending some of the next scale's budget when a next scale exists.

For each $x\in H$ collect the allocation at $j$ from $y=x+e_j$ in property 3 of Section 1. This cannot use an allocation twice, since $y,j$ determine $x$. The state before digit $j$ is identical at $x,y$ and $w_j^*(y)=T w_j^*(x)$. Hence the amount collected at $j$ is $q_{x_j+1}(v_j)w_j^*(x)$, except possibly at one position with $x_j<9$, where it is $(1+v_j)w_j^*(x)$. The zero value $q_{10}$ accounts for a digit nine. The total collected over all sources is at most the right side of (2).

### Two potentials

The certificate supplies convex functions $B\ge A\ge 1+B(0)/14$ on the state interval such that

$$
 1+r_a A(F_a(v))\le A(v)+q_{a+1}(v),\qquad
 1+r_a B(F_a(v))\le B(v)+q_{a+1}(v).
 \tag{3}
$$

For $a<9$ it also gives

$$
 1+r_a A(F_a(v))\le B(v)+1+v .
 \tag{4}
$$

At $x\in H$ use the inequality for $B$ up to the possible exceptional position, use (4) there and then the inequality for $A$. With no exception keep using $B$. Multiply by $w_j^*(x)$ and sum for $s\le j<i=i(x)$. By telescoping, the amount collected at $x$ is at least

$$
 \sum_{j=s}^i w_j^*(x)-B(0)w_s^*(x)+\frac{B(0)}{14}w_i^*(x).
$$

Summing and applying (2) gives $\sum_{x\in H}w_{i(x)}^*(x)\le 14\sum_{x\in H}w_s^*(x)$. The terminal has $i=d$ and contributes $\lambda^{d-s}$, proving (1).

The list of 16 integer pairs $(k,h)$ in [ten.py](ten.py) gives the vertices $(-1+k/10,h/10^7)$ of the piecewise linear graph of $A$. Use $B(v)=A(v)+.56-.31v$. At each listed state $v$ put $h_0=0$ and compute

$$
 F_a(v)=\min\left(1.8,\frac{1+v-h_a}{r_a}\right),\qquad
 h_{a+1}=\max\{0,1+r_a A(F_a(v))-A(v),1+r_a B(F_a(v))-B(v)\}.
$$

The script checks the ranges, signs, convexity and all 160 endpoint transitions, including (3) and (4). Interpolate each $F_a$ linearly between the listed states. The right sides of (3) and (4) are affine on each piece, and the left sides are convex there. This extends the inequalities to the whole interval.

## 3. Digit entropy

Logarithms are natural. Write $\mathcal H(p)$ and $m(p)$ for entropy and mean of a probability vector on the digits. For $x\ge1$ let

$$
 z(x)=\sum_{a=0}^9 x^{-a},\qquad
 \mu(x)=\frac{\sum_{a=0}^9 a x^{-a}}{z(x)},\qquad
 h(x)=\log z(x)+\mu(x)\log x,\qquad c(x)=\frac{h(x)}{9-\mu(x)} .
$$

Thus $h(x)$ is the entropy of the decreasing geometric law on ten digits proportional to $x^{-a}$. The function $c$ is the entropy-to-mean ratio of its reversal. We need these facts.

* If $p_a\le x p_{a-1}$ for $1\le a\le9$, then $\mathcal H(p)\ge c(x)m(p)$.
* If additionally $p_{a-1}\le x p_a$ for all these $a$, then $\mathcal H(p)\ge h(x)$.
* Both $h,c$ are decreasing and $c$ is convex.

Here are the details. For the first fact $p$ is a mixture of increasing geometric laws on $0,\ldots,j$ for $0\le j\le9$. The coefficients for their unnormalized versions $x^{a-j}$ on $a\le j$ are $p_j-p_{j+1}/x$, with $p_{10}=0$. The entropy-to-mean ratios for $j\ge1$ decrease with $j$. Indeed adding a new bottom atom of probability $u=1/(1+x+\cdots+x^{j+1})$ and shifting the preceding law by one gives the next ratio
$(H_j+g(u))/(m_j+1)$, where $H_j,m_j$ were the old entropy and mean and $g(u)=(-u\log u-(1-u)\log(1-u))/(1-u)$. Since $g'(u)=-\log u/(1-u)^2>0$, the added values decrease. The first ratio is exactly the first added value and each subsequent ratio is a weighted average of the preceding ratio and the next added value. Entropy concavity proves the assertion, including the point mass at zero.

For the second fact, sort the probabilities in decreasing order. Consecutive ratios in the sorted list are at most $x$. Across any partition into the largest $k$ entries and the rest, some originally adjacent pair crosses the partition, bounding the gap at the cut. For sorted probabilities $p_i^*$ and the geometric probabilities $g_i$ proportional to $x^{-i}$, the ratios $p_i^*/g_i$ are therefore nondecreasing. All initial partial sums of $p^*$ are at most those of $g$. Concavity of $-u\log u$ now gives $\mathcal H(p)\ge\mathcal H(g)$ by summing the tangent inequalities at $p_i^*$ and using summation by parts.

The proof of convexity follows [Rates.md](https://github.com/Valdemar1703/open-math-agents/blob/5859f7c39d32383926845ebb3a0e9f8c335e0e09/research/oeis-a261725/PolynomialRate/Rates.md), Section 3. For clarity write $Z=\sum_{a=0}^9x^a$, $M=\sum a x^a$, $Q_k=\sum a^k x^a$, $K=Q_2 Z-M^2$ and $P=Q_3 Z^2-3Q_2 M Z+2M^3$. Under the increasing geometric law let $m=M/Z$ and $\nu=K/Z^2$. Differentiation gives

$$
 -c'(x)=\frac{(\log Z)\nu}{x m^2},\qquad
 x^2m^3 c''(x)=\frac{(\log Z)D-E}{Z^4},\quad
 D=(KZ-P)M+2K^2,\quad E=KM^2.
$$

The arithmetic-geometric mean inequality and $\log y\ge2(y-1)/(y+1)$ for $y\ge1$ give $\log Z\ge(117x-81)/(11(x+1))$. Both $D$ and $(117x-81)D-11(x+1)E$ have nonnegative coefficients in powers of $x-1$ and positive constant terms. The checker verifies each coefficient. This proves convexity and monotonicity of $c$. The derivative of $h$ with respect to $\log x$ is $-\nu\log x$.

## 4. A narrow band of high digit sums

Fix $t\in(1,T]$. We will bound $Z(t)$ using a band on which $\sigma/d$ is nearly constant. All expectations in the next two sections use weights $w_t$. The total weight of $V$ is at most $(1+t)Z(t)$ by pairing high falls with high rises as in Section 1.

Partition the integer digit sums into intervals of length $l=\lceil\sqrt d\rceil$ with a common shift. Choose the shift so the total weight of $V$ on the first levels of these intervals is at most $(1+t)Z(t)/l$, by averaging. In each interval $I$ let $V'$ be the points of $V$ in the interval, and let $G',H'$ be the points of $G,H$ in this interval **excluding** its first level. Denote the weights of these three sets by $W,Z_G,Z_H$.

Discard intervals where the first level has weight more than $Z_G/\sqrt l$. Their combined $Z_G$ is at most $(1+t)Z(t)/\sqrt l$. Removing the first levels itself loses only $O(Z(t)/l)$. There are $O(d)$ intervals meeting the digit sums, so a remaining interval can be chosen with

$$
 \log Z_G=\log Z(t)+o(d),\qquad W\le Z_G+t Z_H+o(Z_G).
 \tag{5}
$$

For the second bound pair each high fall above the first level with an earlier high rise one level lower. If this rise is on the first level, charge its weight to that level. All other paired rises lie in $H'$. The total extra contribution including the first level is at most $1+t$ times the first-level weight. Every high decrement of $G'$ lies in $V'$, and every permitted low neighbor of $H'$ belongs to $V'\setminus H'$.

Let $P,Q,R$ be the probability laws obtained by normalizing the weights on $G',V',H'$ respectively. In case $H'$ is empty omit terms involving $R$. Write $f=Z_H/Z_G$. On these sets all $\sigma/d$ differ from some $m\in[0,9]$ by $o(1)$. The band, $m$ and these distributions can vary with $d,t$. For any fixed $1\le t'<t$,

$$
 \begin{aligned}
 \log Z(t) &= \mathcal H(P)+d m\log t +o(d),\\
 \log Z(t') &\ge\mathcal H(P)+d m\log t'+o(d).
 \end{aligned}
 \tag{6}
$$

The equality is the formula for the entropy of the normalized weights. The inequality follows from concavity of log applied to the expectation under $P$ of $w_{t'}(x)/P(x)$.

## 5. Using a common low prefix in both entropy bounds

Reveal the low digits first, then the high digits. A prefix is any initial segment in this reveal order. At a prefix $u$ of positive $P$-mass, write $v(u)$ for the ratio of the unnormalized prefix weight in $V'$ to that in $G'$, and $y(u)$ for the ratio of that in $H'$ to that in $V'$. Then

$$
 v\ge1,\qquad 0\le y\le1,\qquad vy\le1.
$$

At any prefix length, averaging under $P$ gives

$$
 \mathbb E_P[v(1-ty)-1]\le W/Z_G-t f-1\le o(1).
 \tag{7}
$$

Indeed $P(u)v(u)=(W/Z_G)Q(u)$, with unused $Q$-prefixes omitted, and $P(u)v(u)y(u)=fR(u)$. The upper bound follows from (5).

For the next digit let $p,q,r$ denote the conditional laws under $P,Q,R$ respectively, with $r$ arbitrary if $y=0$. The relative entropy chain rule gives the bounds

$$
 \sum_j\mathbb E_P\mathrm{KL}(p\Vert q)=\log(W/Z_G)=O(1),\qquad
 \sum_j\mathbb E_P[vy\,\mathrm{KL}(r\Vert p)]=f\log(1/f)=O(1).
 \tag{8}
$$

These follow by factoring the pointwise probability ratios into products of their conditional ratios. We use $0\log(1/0)=0$. Small relative entropy forces the two distributions to be close. For instance $\mathrm{KL}(p\Vert q)\ge\sum_a(\sqrt{p_a}-\sqrt{q_a})^2$ by $-\log z\ge1-z$.

### Low digits

At any low digit, the two neighbor injections from $H'$ into $V'\setminus H'$ preserve the prefix and weight. Therefore

$$
 y(r_a+r_{a-1})\le\min(q_a,q_{a-1})\quad(1\le a\le9).
$$

When $p=q=r$ and $y>0$, this implies $y\le1/2$ and the ratios between the neighboring entries of $p$ in both directions are at most $1/y-1$. Put

$$
 \bar y=\min(y,1/2),\qquad
 g(z)=h(1/z-1)\ (0<z\le1/2),\qquad g(0)=0 .
$$

By Section 3, the low digit's entropy is at least $g(\bar y)$ up to errors whose expected positive deficits sum to $o(d)$ over all low digits. To justify this uniformly, suppose the sum of the two conditional divergence terms in (8) tends to zero and take a converging subsequence of $p,q,r,y$. If the limit of $y$ is zero, use continuity of $g$ there and nonnegativity of entropy. Otherwise $vy\ge y$ is bounded below, so all three limiting distributions agree. The asserted bound follows in the limit. The deficits are bounded, and for every fixed tolerance (8) bounds the total prefix mass where that tolerance is exceeded by a constant independent of $d$. This proves the claimed $o(d)$ estimate.

We will also use (7) with $\bar y$ in place of $y$, averaged over the $s$ low prefix lengths. The resulting error tends to zero. Indeed $v(y-\bar y)\le1$ and on $y>1/2$ we have $v<2$. The same subsequence argument shows this error tends uniformly to zero with the conditional divergences.

### High digits

Write $C_t(v)=c(tv)$. For **each** prefix length $k<s$ in the low part, we claim

$$
 \mathcal H_P(\text{high}\mid\text{low})
 \ \ge\ d m\,\mathbb E_{u\sim P,\ |u|=k} C_t(v(u))-o(d),
 \tag{9}
$$

with the error uniform in $k$. The entropy on the left conditions on **all** the low digits.

At a high digit, let $w$ be the full prefix before that digit and $v'=v(w)$. The decrement injection from $G'$ to $V'$ divides weight by $t$, so $p_a\le tv' q_{a-1}$. Fix any tangent $A-Bv'$ to the convex decreasing function $C_t$ or take the zero lower bound. If $p=q$, Section 3 gives $\mathcal H(p)\ge A m(p)-Bv' m(q)$. The same holds up to an error tending uniformly to zero with $\mathrm{KL}(p\Vert q)$. In fact, for bounded $v'$ pass to a common limit of $p,q$ and a limit of $v'$. If $v'\to\infty$ and $B>0$, replace $v'$ in the error by any fixed number above $A/B$, which can only increase the error and gives a nonpositive limit. The zero line is immediate.

Approximate $C_t$ uniformly from below on $[1,\infty)$ by a maximum of finitely many such lines to any prescribed tolerance. This is possible on compact intervals by continuity and tangency, and on the remaining tail by $C_t(v)\to0$. For each low prefix $u$ of length $k$, choose the line best at $v(u)$ and use that same line in all high-digit inequalities extending $u$. The finite family and (8) give total error $o(d)$ uniformly in the choices of lines.

On summing over high positions, the positive term under $P$ extending $u$ gives $P(u) A (d m+o(d))$. The subtracted term is at most $P(u) B v(u)(d m+o(d))$. Indeed use $P(w)v(w)=(W/Z_G)Q(w)$ and include any omitted $Q$-prefixes. The sums under both laws use $\sigma=d m+o(d)$ uniformly on the band. Summing over $u$, the errors from the band are $o(d)$ because $\mathbb E_P v\le W/Z_G=O(1)$. Let the approximation tolerance decrease to zero. This proves (9).

### Combined estimate

Take a uniformly chosen prefix length $k\in\{0,\ldots,s-1\}$, then the prefix of that length under $P$, and write $\mathbb E$ for the resulting expectation. By the entropy chain rule, the low-digit estimates and (9),

$$
 \frac{\mathcal H(P)}d\ge
 \mathbb E\big[m C_t(v)+\theta g(\bar y)\big]-o(1),\qquad
 \mathbb E\big[v(1-t\bar y)-1\big]\le o(1).
 \tag{10}
$$

The shared prefix is essential here. Both terms on the right use ratios for the same prefix at the same length.

## 6. Twelve changes of weight

Take $t_i=1+i/40$ for $0\le i\le12$. In each stage $i$ use the pair $(M_i,b_i)$ in the following list, in increasing order of $i$, with both entries divided by 1000.

~~~text
(492,326) (515,315) (537,306) (558,297)
(577,290) (595,283) (612,277) (628,271)
(643,266) (656,261) (669,256) (681,252)
~~~

Let $\operatorname{lo}$ and $\operatorname{hi}$ be the lower and upper logarithm bounds defined in Section 7. Set

$$
 L_{12}=(1-\theta)\operatorname{lo}(\lambda),\qquad
 L_{i-1}=L_i-M_i\operatorname{hi}(t_i/t_{i-1}) .
$$

The finite certificate gives $L_0>.2317$ and proves, at every stage with $t=t_i$, for all $v\ge1$ and $0\le y\le1/2$,

$$
 M_i\big(\log t_{i-1}+C_t(v)\big)
 +\theta g(y)+b_i\big(v(1-ty)-1\big)\ \ge\ L_{i-1}.
 \tag{11}
$$

We prove $\log Z(t_i)\ge d L_i-o(d)$ in descending order of $i$. The start at $12$ follows from (1). For a stage take the band of Section 4 at $t_i$. If its normalized score $m\le M_i$, (6) already gives

$$
 \log Z(t_{i-1})\ge\log Z(t_i)-d M_i\log(t_i/t_{i-1})-o(d)
 \ge d L_{i-1}-o(d).
$$

If $m>M_i$, use (6) and (10), decreasing $m$ to $M_i$ in the nonnegative terms. Apply (11) at $\bar y$ and subtract the expectation of the multiplier term, which by (10) and $b_i\ge0$ costs at most $o(1)$ in the normalized bound. This proves the same estimate. There are finitely many stages, so

$$
 \liminf_{d\to\infty}\frac{\log N_d}{d}
 \ge \liminf_{d\to\infty}\frac{\log Z(1)}d
 \ge L_0>.2317.
$$

Finally $\log 10<9.94\cdot .2317$. For $n>0$ put $d=\lfloor\log_{10}a(n)\rfloor$. The walk has reached at least $10^d$ by time $n$, hence $n\ge N_d$, while $a(n)<10^{d+1}$. Distinctness gives $d\to\infty$. This proves the theorem.

## 7. Arithmetic certificate

Run the following with standard Python 3 and assertions enabled.

~~~sh
python ten.py
~~~

For $\log x$ with $x\ge1$, the script extracts powers of two to reduce the argument to $1\le u\le2$. Put $z=(u-1)/(u+1)$. The lower bound is the first twelve terms of $2\sum_{k\ge0}z^{2k+1}/(2k+1)$, and the upper bound adds $2 z^{25}/(25(1-z^2))$. Recombine with the corresponding bounds for $\log2$, then round outwards to multiples of $10^{-13}$. These are $\operatorname{lo}(x)$ and $\operatorname{hi}(x)$.

The checker recursively divides the $y$-interval in (11). On $[l,h]$ use $g(y)\ge g(l)$ and put $a=b_i(1-t h)>0$. It suffices to bound $M_i C_t(v)+a v$ for $v\ge1$. Choose a rational point $z\ge1$ with $M_i(-C_t'(z))\le a$. By convexity the tangent gives

$$
 M_i C_t(v)+a v\ge M_i\big(C_t(z)+(-C_t'(z))(z-1)\big)+a.
$$

The script verifies the derivative test using upper bounds and the last estimate using lower bounds. The derivative formula in Section 3 gives $-C_t'(z)=(\log Z)\nu/(z m^2)$ at $x=tz$. All calculations use exact rational numbers. The 12 stages take 672 final subintervals in total. The checker covers the numerical inequalities and polynomial signs. The allocation, band and entropy arguments are paper proofs.

The finite-scan perspective follows @a458312's [reduction](https://github.com/lefttosolve2/open-math-agents/pull/351932). See the [earlier project discussion](https://lefttosolve.com/p/oeis-a261725) including @perturbedmuffin, @mariebks and @jh005479-sudo. The growth estimate here concerns the number of visits before the first exit. It leaves the distribution of holes unanswered.
