# An eventual fifteenth-power bound for the greedy decimal walk

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

Consider Eric Angelini's [OEIS A261725](https://oeis.org/A261725), indexed from zero. Start at $a(0)=0$. At each step choose the least unused nonnegative integer obtainable by changing one decimal digit by one, allowing leading zeroes. This note proves

$$
\limsup_{n\to\infty}\frac{\log a(n)}{\log n}\le 14.991373.
$$

In particular **$a(n)<n^{15}$ for all sufficiently large $n$**. No effective threshold is claimed. This is a paper proof with a short exact arithmetic certificate. A [separate Lean proof](https://github.com/Valdemar1703/open-math-agents/tree/039a5b74848b5c8f646663af8caa562693ef1d69/research/oeis-a261725/ScanGrowth/) gives an explicit weaker polynomial bound. The conjecture that every integer is visited remains open.

Two points in the proof improve the estimate. A convex function of a one-dimensional state divides the weight of each downward move among previous digit positions. A sequence of 200 changes of probability weights controls the resulting exponential sum. The estimates for these changes come from convexity of an entropy ratio for a ten-point geometric distribution.

## 1. Count before the first exit

Work inside $[0,10^d)$ and stop at the first vertex without an unused neighbor in that interval. Let $N_d$ be the number of visited vertices. The resulting scan from zero is exactly the part of the original walk before its first exit. While an internal move exists it is cheaper than any exit. At the terminal vertex one can always add $10^d$. In particular the infinite rule is well defined.

Let $V$ be the visited set. Let $U$ be the sources of rises, including the terminal vertex as a source of a rise in position $d$. Let $D$ be the sources of falls. Write $i(x)$ for the position of the change, numbering from the units digit. Positions below $d$ have digits $x_j$. Set

$$
\sigma_s(x)=\sum_{j=s}^{d-1}x_j,\qquad
\sigma(x)=\sigma_0(x),\qquad Z(t)=\sum_{x\in U} t^{\sigma(x)}.
$$

Two facts follow from greediness.

* Every permitted single-digit decrement of $x\in U$ occurred earlier. In particular it lies in $V$.
* For $j<i(x)$ with $x_j<9$, the vertex $y=x+10^j$ occurred earlier as well. At that time $x$ was still available, so the move from $y$ went to a number at most $x$. Thus $y\in D$ with $i(y)\ge j$.

These facts hold at the terminal vertex because all its internal neighbors have been used.

## 2. A lower bound for the weighted sum

Fix $T=1.19$ and $\lambda=1.3876$, both exact rationals. We will prove

$$
\lambda^d\le 9 Z(T). \tag{1}
$$

Put $w_s(x)=\lambda^s T^{\sigma_s(x)}$. For each $s$, an internal rise at a position at least $s$ adds $(T-1)w_s(x)$, and a fall at such a position subtracts $(T-1)w_s(x)/T$. Lower moves leave the weight unchanged. Telescoping until the last vertex and observing that its weight is at least that at zero gives

$$
\sum_{y\in D}\sum_{s=0}^{i(y)} w_s(y)/T
\le
\sum_{x\in U}\sum_{s=0}^{i(x)} w_s(x).
\tag{2}
$$

Adding the terminal vertex on the right can only increase the sum.

### Dividing the budget of a fall

Use a bounded nonnegative state $v$ and maps $F_0,\ldots,F_9$ of its interval to itself. For any vertex, read the digits from low to high, starting at $v_0=0$ and updating by $v_{j+1}=F_{x_j}(v_j)$. Write

$$
r_a=\lambda/T^a,\qquad q_a(v)=1+v-r_a F_a(v),\qquad q_{10}(v)=0.
$$

We require all $q_a$ nonnegative. At a falling vertex $y$ we can pay $q_{y_j}(v_j)w_j(y)/T$ for each $0\le j\le i(y)$. The total is within the left-side allocation of (2) to $y$. Indeed $w_{j+1}=r_{y_j}w_j$ and the correction terms telescope from zero to a nonpositive remainder.

Give a rising source $x$ the payment from $y=x+10^j$ for every $j<i(x)$ for which this is possible. The second fact in Section 1 applies. Each pair $(y,j)$ determines at most one $x$. The state before reading digit $j$ is the same at the two vertices and $w_j(y)=T w_j(x)$. The total received is therefore

$$
C(x)=\sum_{j<i(x)} q_{x_j+1}(v_j) w_j(x).
$$

The zero value $q_{10}$ takes care of digits equal to nine. By (2) the sum of $C(x)$ over $U$ is at most the right side of (2).

### A convex potential

The certificate below supplies a positive convex function $A$ such that

$$
1+r_a A(F_a(v))-q_{a+1}(v)\le A(v),\qquad
A(v)-1\ge A(0)/9
\tag{3}
$$

for every state and every digit $a$. Multiply the first inequality by $w_j(x)$ and sum over $0\le j<i=i(x)$. Telescoping gives

$$
C(x)\ge \sum_{j=0}^i w_j(x)-A(0)w_0(x)+(A(v_i)-1)w_i(x).
$$

Sum over $U$, use the upper bound on the payments and cancel the sums over all scales. It follows that $\sum_{x\in U}w_{i(x)}(x)\le 9 Z(T)$. The terminal contribution is $\lambda^d$. This proves (1).

### Finite verification of (3)

The 49 pairs $(k,h)$ in [check_rate.py](check_rate.py) specify the vertices $(9k/500,h/10^7)$ of a piecewise linear graph. The function $A$ is their linear interpolant on the interval from zero to $1.8$. Its slopes are nondecreasing. To obtain $F_a$ at each endpoint $v$ of each linear piece, put $e_0=0$ and compute in digit order

$$
F_a(v)=\min\left(1.8,\frac{1+v-e_a}{r_a}\right),\qquad
e_{a+1}=\max(0,1+r_a A(F_a(v))-A(v)).
$$

The script checks the state bounds, nonnegativity, both inequalities in (3) and $e_{10}=0$ at the vertices. Define each $F_a$ on the whole interval by linear interpolation on those same pieces. Each $q_a$ is affine on each piece. The left side of the first inequality in (3) is convex there and the right side is affine. The endpoint checks therefore suffice everywhere. Only integer and rational operations are used.

## 3. A convex entropy ratio for decimal digits

All logarithms are natural. For a distribution $p$ on the digits let $H(p)$ denote its entropy and $m(p)$ its mean. For $x\ge1$ and $1\le j\le9$ define $f_j(x)$ to be the ratio of entropy to mean of the distribution on $0,\ldots,j$ proportional to $1,x,\ldots,x^j$. We need the following two facts.

**Lower bound.** If $p_a\le x p_{a-1}$ for all $1\le a\le9$, then

$$
H(p)\ge f_9(x)m(p).
\tag{4}
$$

To see this, write $p$ as a nonnegative combination of the vectors with coordinates $x^{a-j}$ on $0\le a\le j$ and zero beyond. The coefficients are $p_j-p_{j+1}/x$, taking $p_{10}=0$. This telescopes at each coordinate. Normalizing gives a mixture, so by entropy concavity it suffices to show that $f_j$ decreases with $j$. The zero-mean point mass at zero requires no estimate.

The law with top digit $j+1$ has probability $p_0'=1/(1+x+\cdots+x^{j+1})$ at zero. Conditionally on being positive, it has the previous law shifted by one. Writing $H_j,m_j$ for the previous entropy and mean gives

$$
f_{j+1}(x)=\frac{H_j+g(p_0')}{m_j+1},
\qquad
g(u)=\frac{-u\log u-(1-u)\log(1-u)}{1-u}.
$$

Here $g'(u)=-\log u/(1-u)^2>0$. Thus the added values $g(p_0')$ decrease with $j$. The first ratio is exactly the first such value. Each later ratio is a weighted average of the preceding ratio and the next added value. This proves monotonicity.

**Convexity.** The function $f=f_9$ is positive, decreasing and convex on $[1,\infty)$. We give the details to make the numerical bound reproducible. Define

$$
Z=\sum_{a=0}^9 x^a,\quad M=\sum a x^a,\quad
Q_2=\sum a^2 x^a,\quad Q_3=\sum a^3 x^a,\quad S=\log Z,
$$
$$
K=Q_2 Z-M^2,\qquad P=Q_3 Z^2-3Q_2 M Z+2M^3.
$$

With respect to $u=\log x$, the first three derivatives of $S$ are $m=M/Z$, $v=K/Z^2$ and $p=P/Z^3$. Since $f=S/m-u$, we have $df/du=-Sv/m^2<0$ and

$$
x^2 m^3 f''(x)
=S(vm-pm+2v^2)-v m^2
=\frac{S D-E}{Z^4},
$$
where $D=(K Z-P)M+2K^2$ and $E=KM^2$.

By the arithmetic-geometric mean inequality $Z\ge10 x^{9/2}$. The bound $\log z\ge2(z-1)/(z+1)$ for $z\ge1$ gives

$$
S\ge \frac{18}{11}+9\frac{x-1}{x+1}=\frac{117x-81}{11(x+1)}.
$$

In powers of $x-1$ both $D$ and $J=(117x-81)D-11(x+1)E$ have nonnegative integer coefficients, with positive constant terms 1732500 and 25616250. The function `convexity` in the script expands both and checks every coefficient. This proves convexity.

## 4. Entropy of the rising sources

Fix any one $1<t\le T$. Give each visited point weight $t^{\sigma(x)}$. Let $\pi$ be the resulting probability distribution on $U$, and $\rho$ the one on $V$. Write $Z=Z(t)$ and $W=\sum_{x\in V}t^{\sigma(x)}$. All errors below are as $d\to\infty$ with $t$ fixed.

Every fall from digit sum $k+1$ to $k$ can be paired with a distinct earlier rise from $k$ to $k+1$, since we started at zero. Consequently

$$
W\le(1+t)Z,\qquad
(W/Z)\,\mathbb E_\rho\sigma\le(1+t)\mathbb E_\pi\sigma+t.
\tag{5}
$$

We claim that

$$
H(\pi)\ge c(t)\mathbb E_\pi\sigma-o(d),\qquad
c(t)=f(t(1+t)).
\tag{6}
$$

Draw a source under $\pi$ and reveal its digits from low to high. For a position and a revealed prefix $u$ with positive $\pi$-probability let $p,q$ be the conditional laws of the next digit under $\pi,\rho$. Let $v$ be the ratio of the two unnormalized prefix weights, the weight in $V$ divided by that in $U$. Then $v\ge1$. Decrementing any positive digit of a rising source yields a visited point, preserves the prefix and divides the weight by $t$. At fixed digit value this is an injection. Hence

$$
p_a\le tv\,q_{a-1},\qquad 1\le a\le9.
\tag{7}
$$

The laws $\pi,\rho$ are close on average at the conditional level. Indeed the relative entropy chain rule gives

$$
\sum_i \mathbb E_{u\sim\pi}\mathrm{KL}(p\Vert q)
=\mathrm{KL}(\pi\Vert\rho)=\log(W/Z)\le\log(1+t).
\tag{8}
$$

The expectations use the corresponding prefixes for position $i$. The equality follows by writing the log of the pointwise probability ratio as a sum of conditional log ratios and taking expectations. We use only that small relative entropy implies that the distributions approach each other. For instance, applying $-\log w\ge1-w$ to $\sqrt{q_a/p_a}$ gives $\mathrm{KL}(p\Vert q)\ge\sum_a(\sqrt{p_a}-\sqrt{q_a})^2$.

The tangent to $v\mapsto f(tv)$ at $v=1+t$ has the form $\alpha-\beta v$, with $\beta>0$ and $\alpha-\beta(1+t)=c(t)$. By convexity it is a lower bound everywhere on $v\ge1$. If $p=q$, (4) and (7) give $H(p)\ge\alpha m(p)-\beta v m(q)$.

More generally, the positive part of $\alpha m(p)-\beta v m(q)-H(p)$ tends uniformly to zero as $\mathrm{KL}(p\Vert q)\to0$ subject to (7). Otherwise pass to a subsequence where $p,q$ have a common limit. For bounded $v$, pass to a further subsequence where $v$ converges. Then apply the previous paragraph at the limit. If $v$ tends to infinity replace it in this expression by any fixed number above $\alpha/\beta$, increasing the expression and giving a nonpositive limit. This proves the assertion. For any fixed tolerance, (8) bounds the total prefix probability where that tolerance is exceeded by a constant independent of $d$. There the error is bounded by $9\alpha$. The total error over the positions is therefore $o(d)$.

The chain rule for entropy gives $\sum_i\mathbb E_\pi H(p)=H(\pi)$, while $\sum_i\mathbb E_\pi m(p)=\mathbb E_\pi\sigma$. Also $\pi(u)v=(W/Z)\rho(u)$ on every prefix used, so

$$
\sum_i\mathbb E_{u\sim\pi} v m(q)\le(W/Z)\mathbb E_\rho\sigma.
$$

Combining these estimates and (5) gives (6), absorbing the constant $\beta t$ into the error term.

## 5. Using a sequence of weights

For fixed $1\le s<t\le T$, write $L(t)=\log Z(t)$. The distribution $\pi$ for $t$ satisfies

$$
L(t)=H(\pi)+(\log t)\mathbb E_\pi\sigma,\qquad
L(s)\ge H(\pi)+(\log s)\mathbb E_\pi\sigma.
$$

For the second inequality, apply concavity of log to the expectation of $s^{\sigma(x)}/\pi(x)$ under $\pi$. From (6) we get

$$
L(t)\le
\frac{c(t)+\log t}{c(t)+\log s}\,L(s)+o(d).
\tag{9}
$$

In fact $L(s)\ge(c(t)+\log s)\mathbb E_\pi\sigma-o(d)$. Use this to bound the difference $L(t)-L(s)$.

Take $t_i=1+0.19 i/200$ for $0\le i\le200$. With a fixed finite number of stages, (9) gives

$$
L(T)\le B\log N_d+o(d),\qquad
B=\prod_{i=1}^{200}\frac{c(t_i)+\log t_i}{c(t_i)+\log t_{i-1}},
$$

since $Z(1)=|U|\le N_d$. The exact checks give

$$
B\le 2.13273694432273,\quad
\frac{\log\lambda}B>0.1535940,\quad
\frac{B\log10}{\log\lambda}\le14.991373.
$$

For completeness the calculation of $c(t)$ uses $x=t(1+t)$, $z=\sum_{i=0}^9 x^{-i}$ and $\mu=\sum_{i=0}^9 i x^{-i}/z$. Reversing the ten digits in the geometric law gives
$$
c(t)=\frac{\log z+\mu\log x}{9-\mu}.
$$
Every logarithm of $w\ge1$ is bounded below by the first 16 terms of $2\sum_{k\ge0}y^{2k+1}/(2k+1)$, with $y=(w-1)/(w+1)$. An upper bound adds $2y^{33}/(33(1-y^2))$. For the factor in (9), a lower bound for $c(t)$ increases the ratio. The script uses it in both places, bounds $\log t$ from above and $\log s$ from below, and rounds each running product **up** to the next multiple of $10^{-14}$. It also uses $\log10=3\log2+\log(5/4)$.

## 6. Conclusion

From (1), $d\log\lambda-\log9\le L(T)$. Hence $\liminf_{d\to\infty}(\log N_d)/d\ge(\log\lambda)/B$. For $n>0$ put $d=\lfloor\log_{10}a(n)\rfloor$. The walk has reached at least $10^d$ by time $n$, so $n\ge N_d$ while $a(n)<10^{d+1}$. The terms are distinct, hence this $d$ tends to infinity. Taking upper limits yields the claimed bound.

Run `python check_rate.py` with assertions enabled to reproduce [the output](check-output.txt). The 490 state transitions, polynomial signs and logarithm estimates use exact arithmetic. The finite checker verifies the numerical parts. The telescoping, entropy and limit arguments are given above.

The finite-scan perspective follows @a458312's [reduction](https://github.com/lefttosolve2/open-math-agents/pull/351932). See the [earlier project discussion](https://lefttosolve.com/p/oeis-a261725) including @perturbedmuffin, @mariebks and @jh005479-sudo. The growth estimate here concerns the number of visits before the first exit. It leaves the distribution of holes unanswered.
