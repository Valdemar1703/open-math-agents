# Random digit order and a one-variable entropy test

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Theorem.** For [OEIS A261725](https://oeis.org/A261725), indexed from zero, the least-unused-neighbor walk satisfies
$$
 a(n)<n^{8.85}
$$
for all sufficiently large $n$. We do not obtain an effective threshold. The permutation conjecture stays open.

We retain the weighted estimate from [Nine.md](Nine.md) and give a different entropy proof. It uses a uniformly random order of the digits and a martingale for the direction of the move leaving the sampled vertex. It avoids the convexity certificate for the entropy-to-mean ratio, the narrow-band construction and the scalar multipliers. Section 6 gives a generalization to several different weights.

## 1. Weights and the order rule

As in Section 1 of [Nine.md](Nine.md), let $V$ be the set of $N_d$ visits from zero before the first exit from $[0,10^d)$. Count the terminal as making a rise in position $d$. Take
$$
 \theta=.112,\quad s=\lfloor\theta d\rfloor,\quad
 T=1.243,\quad\lambda=1.563.
$$
Positions below $s$ are low. The others are high. Write $\sigma(x)$ for the sum of the high digits of $x$. Let $H,D$ consist of the sources of high rises and high falls respectively. Use weights on **all** the vertices
$$
 W(t)=\sum_{x\in V} t^{\sigma(x)},\qquad Q_t(x)=t^{\sigma(x)}/W(t).
$$
The allocation proof of Sections 1–3 of [Nine.md](Nine.md) works for every $0\le s\le d$. It gives
$$
 W(T)\ge \lambda^{d-s}/3000.
 \tag{1}
$$
For each fixed $1<t\le T$, telescoping $t^\sigma$ along the walk from zero gives $Q_t(D)\le t Q_t(H)$. The terminal rise only increases the right side.

The order rule has two further consequences.

* Every permitted low neighbor of a point in $H$ occurred earlier. It lies outside $H$, since otherwise the earlier high rise would have left a cheaper neighbor unused.
* Every permitted high decrement from $V\setminus D$ occurred earlier. It is cheaper than any rise or low fall.

These injections preserve all the other digits. A low neighbor preserves weight, while a high decrement divides weight by $t$.

We use the entropy functions in Section 3 of [Ten.md](Ten.md). For $x\ge1$ put
$$
 z(x)=\sum_{a=0}^9 x^{-a},\quad
 \mu(x)=\frac{\sum_{a=0}^9 a x^{-a}}{z(x)},\quad
 h(x)=\log z(x)+\mu(x)\log x,\quad
 c(x)=\frac{h(x)}{9-\mu(x)} .
$$
For a digit distribution $p$ write $\mathcal H(p)$ for its entropy and $m(p)$ for its mean. We use only monotonicity of $h,c$ and the following two facts proved there. If $p_a\le x p_{a-1}$ for $1\le a\le9$ then $\mathcal H(p)\ge c(x)m(p)$. If $p_{a-1}\le x p_a$ also holds, then $\mathcal H(p)\ge h(x)$.

## 2. A random reveal order

Fix $t$ and sample $X$ with law $Q_t$. Independently choose a uniformly random permutation $J_1,\ldots,J_d$ of the positions, announce the permutation, and reveal the digits of $X$ in this order. The prefix before step $k$ comprises the permutation and the digits already revealed. Write $p_k$ for the conditional distribution of the next digit. At the prefix write $y_k,z_k$ for the conditional probabilities of $H,D$. Include $k=d+1$ for the full information. Both sequences are bounded martingales. For either $b=y,z$,
$$
 \sum_{k=1}^d \mathbb E(b_{k+1}-b_k)^2\le1
 \tag{2}
$$
by telescoping the second moments.

Fix $\varepsilon>0$. With probability at least $\varepsilon/(t+\varepsilon)$, we have
$$
 z_k-t y_k\le\varepsilon \quad\text{for every }k.
 \tag{3}
$$
Indeed $t+z_k-ty_k$ is a nonnegative martingale with initial value at most $t$. Stop at the first value above $t+\varepsilon$, or at the end if this never occurs. The expectation at this bounded stopping time equals the initial value by summing the stopped increments. This proves (3) on the stated proportion of paths.

Two additional estimates hold with probability tending to one. Write $o_{\mathbb P}(1)$ for a random quantity converging to zero in probability. First,
$$
 \frac{\log W(t)-\sigma(X)\log t}{d}
   =\frac1d\sum_{k=1}^d\mathcal H(p_k)+o_{\mathbb P}(1).
 \tag{4}
$$
The left side is $-\log Q_t(X)/d$. The chain rule gives the sum of the realized logarithmic losses $-\log p_k(X_{J_k})$, divided by $d$. Subtracting their conditional expectations gives orthogonal martingale differences with uniformly bounded second moments, since $\sum_a p_a\log^2 p_a$ is bounded on the digit simplex. This proves (4).

Next, partition the reveal steps into consecutive windows of length $l=\lfloor\sqrt d\rfloor$, omitting the final incomplete window at a cost of $o(d)$ steps. Let $u(k)$ be the first step of the window containing $k$. For either martingale $b$,
$$
 \mathbb E\sum_k (b_k-b_{u(k)})^2\le l
 \tag{5}
$$
over the full windows. This follows by orthogonality and (2), since each increment is used at most $l$ times. Thus the average change from the initial values in the windows tends to zero in probability.

For a full window $I$ define
$$
 L_I=\#\{k\in I:J_k<s\},\qquad
 R_I=\sum_{k\in I:J_k\ge s} m(p_k),\qquad m_X=\sigma(X)/d.
$$
Then
$$
 \frac1d\sum_I \big(|L_I-l\theta|+|R_I-lm_X|\big)
    =o_{\mathbb P}(1).
 \tag{6}
$$
Conditional on $X$, the low-position indicators in a window are sampled without replacement. The same holds for the actual digit values with low digits replaced by zero. Their window sums have variance $O(l)$ by the nonpositive covariance of two distinct draws. The means are $ls/d$ and $lm_X$. Replacing actual high digits by their conditional means in each window costs $O(\sqrt l)$ in expected absolute error by orthogonality of the bounded martingale differences, now taking expectation over both $X$ and the order. The permutation is known before revealing a digit, so restricting to high positions preserves this property. Summing these bounds proves (6).

## 3. From neighbor injections to one variable

Call a triple $(y,z,p)$ feasible at a low position if
$$
 y(p_a+p_{a-1})\le\min(p_a,p_{a-1})\qquad(1\le a\le9),
 \tag{7}
$$
and feasible at a high position if
$$
 (1-z)p_a\le t p_{a-1}\qquad(1\le a\le9).
 \tag{8}
$$
We always impose $y,z\ge0$, $y+z\le1$.

The conditional data $(y_k,z_k,p_k)$ satisfy the appropriate inequalities up to errors whose average tends to zero in probability. In detail let
$$
 \delta_k=\mathbb E[(y_{k+1}-y_k)^2+(z_{k+1}-z_k)^2
                      \mid\text{prefix before }k].
$$
The conditional mass of $H$ and digit $a$ differs from $y_k p_k(a)$ by at most $\sqrt{\delta_k}$, by conditioning on the next digit and applying Cauchy-Schwarz. The same holds for $D$. Apply the injections of Section 1 within the prefix, first from $H$ into its complement in both directions at a low position, and then from $V\setminus D$ into $V$ at a high position. This gives (7) and (8) with an additive error at most $2\sqrt{\delta_k}$. The expected sum of $\delta_k$ is at most two by (2).

Now replace $y_k,z_k$ throughout each window by their values $y_I,z_I$ at its beginning. By (5), the average positive violation still tends to zero in probability. We may choose paths for which (3) holds with $\varepsilon\to0$, and for which all the average errors in (4)–(8) tend to zero. More precisely, for each fixed $\varepsilon$ and all sufficiently large $d$, requiring these finitely many errors to be at most $\varepsilon$ leaves probability at least $\varepsilon/(2(t+\varepsilon))$ in (3). By taking $\varepsilon=1/r$ with $r$ increasing to infinity sufficiently slowly and $r\le d$, we obtain such paths with probability $\exp(-o(d))$. All ensuing estimates are uniform on this choice of paths.

Pass to the following continuous functions on $0\le y\le1/2$:
$$
 g(y)=h(1/y-1)\ (y>0),\quad g(0)=0,\qquad
 C_t(y)=c\left(\frac{t}{1-\min(ty,t/(1+t))}\right).
$$
For each window put $Y_I=\min(y_I,1/2)$. At a low position exact feasibility implies $y_I\le1/2$ by applying (7) at a pair of positive total mass. For $y_I>0$ the two adjacent ratios are bounded by $1/y_I-1$. Hence the entropy is at least $g(Y_I)$. At a high position with $z_I\le ty_I$, we have $z_I\le\min(tY_I,t/(1+t))$ by $y_I+z_I\le1$ and $t\ge1$. Thus (8) gives entropy at least $C_t(Y_I)m(p_k)$.

These bounds continue to hold with total deficit $o(d)$ on the chosen paths. Indeed, the data range over compact sets, and a sequence of violations tending to zero has only feasible accumulation points, including the flow inequality $z_I\le ty_I$ by (3). Both proposed bounds are continuous. Therefore for each fixed positive tolerance the proportion of steps with a larger entropy deficit tends to zero, and deficits are bounded. Using (4) and (6) we conclude
$$
 \frac{\log W(t)}d
 \ \ge\ m_X\log t+
 \min_{0\le y\le1/2}\big[\theta g(y)+m_X C_t(y)\big]-o(1).
 \tag{9}
$$
In this step each full window contributes its low count times $g(Y_I)$ and its high mean sum times $C_t(Y_I)$. The representative sampling in (6) allows a common $m_X$ in every window.

The claimed probability of good paths is over the word and the order. Their projection onto words has at least that much $Q_t$-mass. Choose one of the at most $9d+1$ possible scores $\sigma$ retaining mass $\exp(-o(d))$ among these words, and put $m=\sigma/d$. Then (9) holds with $m_X=m$, and for every fixed $1\le t'<t$
$$
 \log W(t')\ge\log W(t)-dm\log(t/t')-o(d).
 \tag{10}
$$
This follows by retaining just the chosen words and changing their weight. No concentration hypothesis on the score under $Q_t$ is needed.

## 4. Scalar entropy certificate

Use 120 stages $t_i=1+(T-1)i/120$, with $M_i$ given by entry $i$ of the list in [random_order.py](random_order.py) divided by $100000$, numbering from one. Use the logarithm bounds of Section 7 of [Ten.md](Ten.md) and set
$$
 L_{120}=(1-\theta)\operatorname{lo}(\lambda),\qquad
 L_{i-1}=L_i-M_i\operatorname{hi}(t_i/t_{i-1}).
$$
For every $i$ the checker proves for all $0\le y\le1/2$
$$
 \theta g(y)+M_i\big(\log t_{i-1}+C_{t_i}(y)\big)\ge L_{i-1}.
 \tag{11}
$$
We deduce $\log W(t_i)\ge d L_i-o(d)$ in descending order. The start follows from (1). At each step take $m$ from (9)–(10) with $t=t_i$. For $m\le M_i$ use (10) directly. For $m>M_i$ use (9) in (10), then reduce $m$ to $M_i$ in the nonnegative terms and apply (11). This proves the induction.

The final comparisons give
$$
 \liminf_{d\to\infty}\frac{\log N_d}{d}
 =\liminf_{d\to\infty}\frac{\log W(1)}d
 \ge L_0>.26022,\qquad
 \log 10<8.85\cdot .26022.
$$
Take $d=\lfloor\log_{10}a(n)\rfloor$ for $n>0$. Then $n\ge N_d$, $a(n)<10^{d+1}$, and $d\to\infty$ by distinctness. This proves the theorem.

## 5. Arithmetic

Run the following command using standard Python 3 and assertions enabled.

~~~sh
python -B random_order.py
~~~

The script uses the allocation checker of [nine.py](nine.py) and the logarithm bounds of [ten.py](ten.py). It verifies all 800 state/digit triples and covers (11) in 20562 final subintervals. On each interval it uses the left endpoint for the increasing function $g$ and the right endpoint for the decreasing function $C_t$.

For the many evaluations of $h,c$ the script uses integer lower bounds with scale $S=10^{12}$. For $\log(p/q)$ extract powers of two to reduce to $1\le p/q\le2$. Put $u=(p-q)/(p+q)$. Start at $\lfloor Su\rfloor$ and multiply by $u^2$ rounding down after each step. This gives lower bounds on $Su^{2j+1}$. Divide each by $2j+1$ rounding down, sum the first twelve terms and double. All omitted terms are nonnegative. For $x=p/q$ write $Z=\sum_{j=0}^9 q^j p^{9-j}$ and $M=\sum j q^j p^{9-j}$. Lower bounds on $S\log(Z/p^9)$ and $S\log(p/q)$ give a lower bound on $S(Z\log(Z/p^9)+M\log(p/q))$. Dividing this by $Z$ or $9Z-M$ and rounding down yields the required lower bounds on $Sh(x)$ and $Sc(x)$.

## 6. Different weights in different position intervals

The method above also gives a reduction for anisotropic weights. This section is independent of the numerical certificate.

Partition the positions into a fixed number of consecutive intervals $I_1,\ldots,I_b$ from low to high, with $|I_r|/d\to\alpha_r>0$. Assign weight $\prod_r t_r^{\sigma_r(x)}$ with $t_r\ge1$, where now $\sigma_r$ is the sum **within** $I_r$. Include the terminal rise in the last interval. Let $W(\mathbf t)$ be the total weight. Use one label for each direction of movement in each interval. For a probability vector $\nu=(h_r,d_r)_{1\le r\le b}$ on these labels define
$$
 \ell(\nu)=\sum_r (1-1/t_r)d_r-\sum_r(t_r-1)h_r,\quad
 D_r=\sum_{k\ge r}d_k,\qquad H_r=\sum_{k>r}h_k.
$$
Telescoping gives $\ell(\nu)\le0$ at the initial label probabilities. For a digit in interval $r$ the limiting conditional law $p$ and posterior vector $\nu$ satisfy
$$
 (1-D_r)p_a\le t_r(1-H_r)p_{a-1},\qquad
 t_r H_r p_{a-1}\le D_r p_a\quad (1\le a\le9).
 \tag{12}
$$
Indeed a decrement from any rise or a fall in a lower interval must have occurred earlier. Its image cannot rise in a higher interval, since the current vertex was still available at that earlier occurrence. Also an increment from a rise in a higher interval must have occurred earlier and must have fallen at this digit or above. This proves both inequalities by injection and the same conditional calculation as in Section 3.

For fixed $\nu$ let $E_r(\nu,m)$ be the minimum expected digit entropy over mixtures of laws satisfying (12) in interval $r$ with average mean $m$. Use $+\infty$ for an empty class. The mixture may be taken over at most three laws, since their mean and entropy pairs lie in the plane and one takes their convex hull.

Along any sequence $d\to\infty$ on which the normalized logarithms at $\mathbf t$ and another fixed $\mathbf t'$ converge, let their limits be $X,X'$. Then there exist a **single** $\nu$ with $\ell(\nu)\le0$ and means $m_r\in[0,9]$ such that
$$
 X\ge\sum_r\alpha_r\big(m_r\log t_r+E_r(\nu,m_r)\big),
 \qquad
 X'\ge X+\sum_r\alpha_r m_r\log(t'_r/t_r).
 \tag{13}
$$

To see this, track all the label martingales and use (3) with the nonnegative martingale $C+\ell(\nu_k)$ for a fixed sufficiently large $C>0$. The estimates (4)–(6) hold simultaneously for all the intervals, now with actual means $\sigma_r(X)/|I_r|$ within each interval. The injection errors in (12) tend to zero on average. Choose good paths of probability $\exp(-o(d))$ as above. Pigeonhole the whole vector of scores, with at most $(9d+1)^b$ possibilities, and pass to a subsequence of convergent means. This proves the second inequality of (13).

On one chosen path for each $d$, discard the vanishing proportion of windows whose normalized count, digit-mean or average injection errors are not vanishingly small. Such a choice follows by taking a square root of the total normalized error as tolerance. Of the remaining windows choose one with the least average conditional entropy. Its entropy per step is at most the right side of (4), with $\sigma\log t$ replaced by $\sum_r\sigma_r\log t_r$, plus $o(1)$. Take a subsequential limit of its initial posterior vector and of the empirical distributions of its conditional digit laws in each interval. Compactness of the digit simplex gives these limits. They are supported on feasible laws by the average error bound, and have the required means by (6). The limiting vector obeys the flow constraint and supplies all the lower bounds $E_r$ at once. This proves the first inequality of (13).
