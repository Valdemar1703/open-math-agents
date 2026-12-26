# Looking one digit ahead in the greedy decimal walk

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Theorem.** For [OEIS A261725](https://oeis.org/A261725), indexed from zero, the least-unused-neighbor walk satisfies
$$
 a(n)<n^{8.89}
$$
for all sufficiently large $n$. We do not obtain an effective threshold or resolve the permutation conjecture.

This paper note strengthens [the preceding proof](Ten.md) by changing the allocation of a descent. The amount allocated to a digit can now depend on the following digit. Eight auxiliary states with rational transition probabilities suffice. All changes to the earlier argument are given here. The exact arithmetic check is [nine.py](nine.py), using the arithmetic routines of [ten.py](ten.py).

The sequence is due to Eric Angelini. The finite-scan formulation follows @a458312. Full project credits and the statements of the entropy bounds are in [Ten.md](Ten.md).

## 1. Scan and weights

At each step the walk takes the least unused nonnegative integer obtainable by changing one decimal digit by one, allowing leading zeroes. Restrict the walk from zero to $[0,10^d)$ and stop when no unused neighbor remains in the interval. Its $N_d$ visits form a set $V$. This is precisely the initial segment up to the first exit, since every internal move is cheaper than an exit. Count the last vertex as the source of a rise in position $d$ and write $i(x)$ for the position changed on leaving $x$.

Set
$$
 \theta=.108,\quad s=\lfloor\theta d\rfloor,\quad
 T=1.243,\quad \lambda=1.563,\quad
 \sigma_j(x)=\sum_{k=j}^{d-1}x_k,\quad
 w_j(x)=\lambda^{j-s} T^{\sigma_j(x)}.
$$
Here $x_j$ denotes digit $j$, with units at zero and $x_d=0$. Positions at least $s$ are high. Let $H$ be the sources of high rises, $D$ the sources of high falls and $G=V\setminus D$. For $t\ge1$ put $Z(t)=\sum_{x\in G} t^{\sigma_s(x)}$.

As in [the preceding proof](Ten.md), telescoping $w_j$ along the scan for each scale $s\le j\le d$ gives
$$
 \sum_{y\in D}\sum_{j=s}^{i(y)} w_j(y)/T
 \ \le\ \sum_{x\in H}\sum_{j=s}^{i(x)} w_j(x).
 \tag{1}
$$
Indeed, a high rise at a position at least $j$ adds $(T-1)w_j$, a corresponding fall subtracts $(T-1)w_j/T$, and the terminal weight is at least the initial weight. Adding the terminal rise only increases the right side.

## 2. A finite allocation rule

Write $r_a=\lambda/T^a$ for a decimal digit $a$. The state $p$ is a row probability vector of length eight. For each digit $a$ let $M_a$ be an eight-by-eight row-stochastic matrix. Start with $p_s=e_3$, the unit vector at index 3 with indices starting at zero, and update by
$$
 p_{j+1}=p_j M_{x_j}.
$$
This is a deterministic calculation with rational vectors. At each position the state depends only on the already read digits in $[s,j)$.

The certificate gives linear functions $P_a,A_a,B_a$ of $p$ for each digit. Here $P$ carries an unspent balance between scales. Define
$$
 q_{a,c}(p)=1+P_a(p)-r_a P_c(p M_a)
 \quad(0\le a,c\le9),\qquad q_{10,c}(p)=0.
$$
The following requirements hold for every $p$ and digits $a,c$.
$$
 \begin{aligned}
 P_a(e_3)&\le0,\qquad B_a(e_3)\le3,\qquad
 B_a(p)\ge A_a(p)\ge1.001,\\
 1+P_a(p)&\ge0\quad(a>0),\qquad q_{a,c}(p)\ge0.
 \end{aligned}
 \tag{2}
$$
For each of $U=A,B$ the ordinary inequality is
$$
 1+r_a U_c(pM_a)\ \le\ U_a(p)+q_{a+1,c}(p).
 \tag{3}
$$
For $a<9$ the exceptional inequality is
$$
 1+r_a A_c(pM_a)\ \le\ B_a(p)+1+P_{a+1}(p).
 \tag{4}
$$
In (3) the state on the left uses $M_a$, whereas the incoming allocation on the right, when $a<9$, uses $M_{a+1}$. These two transitions can differ.

The checker verifies (2)–(4) for all 800 triples of a basis state and two digits. All expressions are affine in $p$, so this proves the requirements throughout the probability simplex.

## 3. Paying for rises

For $y\in D$ let $b=i(y)$. At each $s\le j<b$ allocate
$$
 q_{y_j,y_{j+1}}(p_j)\,w_j(y)/T,
$$
and at $b$ allocate $(1+P_{y_b}(p_b))w_b(y)/T$. The latter is nonnegative because $y_b>0$ for an actual fall. No sign requirement on $1+P_0$ is necessary. Since $w_{j+1}=r_{y_j}w_j$, the balance terms telescope. The allocations sum to
$$
 \sum_{j=s}^b w_j(y)/T + P_{y_s}(e_3) w_s(y)/T,
$$
at most the corresponding budget on the left of (1). All allocations are nonnegative by (2).

Fix $x\in H$ and let $i=i(x)$. For every $s\le j<i$ with $x_j<9$, the point $y=x+10^j$ was visited earlier, since that increment would be cheaper than the rise at $i$. When leaving $y$, the vertex $x$ was still available. Hence $y$ fell at a position $b\ge j$. If $b=j$, the fall went directly to $x$ and this can happen for at most one $j$.

Collect the allocation at $j$ from this $y$. No allocation is used twice, since $y,j$ determine $x$. We have $w_j(y)=T w_j(x)$ and the same state $p_j$ for $x$ and $y$. With $a=x_j$, $c=x_{j+1}$, the amount collected is $q_{a+1,c}(p_j) w_j(x)$ if $b>j$, or $(1+P_{a+1}(p_j)) w_j(x)$ if $b=j$. For $a=9$ there is no collection and $q_{10,c}=0$.

Apply (3) with $B$ until the possible exception, (4) at it, then (3) with $A$ thereafter. If there is no exception keep $B$ throughout. Multiply the inequalities by $w_j(x)$ and telescope for $s\le j<i$. By (2), the amount collected for $x$ is at least
$$
 \sum_{j=s}^i w_j(x)-3 w_s(x)+.001\,w_i(x).
$$
This also holds for $i=s$. Sum over $H$ and apply (1). Cancellation gives
$$
 \sum_{x\in H}w_{i(x)}(x)\le 3000\sum_{x\in H}w_s(x).
$$
The terminal contributes $\lambda^{d-s}$ on the left. Consequently
$$
 Z(T)\ge\sum_{x\in H}T^{\sigma_s(x)}\ge\lambda^{d-s}/3000 .
 \tag{5}
$$

## 4. Numerical parameters for the entropy argument

Use Sections 3–7 of [the preceding proof](Ten.md) with the constants in Section 1 above and with the following twenty stages. Their entropy inequalities (5)–(10) only use the order properties of the walk, the zero start and a fixed positive fraction of low digits. In particular they hold for this choice of $\theta$ and $1<t\le T$.

Set $t_i=1+(T-1)i/20$ for $0\le i\le20$. In order of increasing $i$, divide both entries in each pair by $10000$ to obtain $(M_i,b_i)$.

~~~text
(5388,3408) (5520,3348) (5649,3298) (5774,3251)
(5897,3204) (6016,3158) (6130,3115) (6241,3074)
(6348,3036) (6452,2999) (6551,2964) (6647,2931)
(6740,2900) (6829,2870) (6915,2841) (6998,2813)
(7079,2786) (7156,2760) (7231,2734) (7303,2710)
~~~

Use the outward logarithm bounds of [the preceding proof](Ten.md) and define
$$
 L_{20}=(1-\theta)\operatorname{lo}(\lambda),\qquad
 L_{i-1}=L_i-M_i\operatorname{hi}(t_i/t_{i-1}).
$$
At each stage, using the functions $C_t(v)=c(tv)$ and $g$ from that paper, the checker proves for all $v\ge1$ and $0\le y\le1/2$
$$
 M_i(\log t_{i-1}+C_{t_i}(v))+\theta g(y)
      +b_i(v(1-t_i y)-1)\ge L_{i-1}.
$$
The argument of Section 6 there now gives $\log Z(t_i)\ge d L_i-o(d)$ by descending induction, starting with (5). To recall the induction, take the narrow band at $t_i$ and its high digit sum $dm+o(d)$. If $m\le M_i$, reducing the weight directly loses at most $dM_i\log(t_i/t_{i-1})+o(d)$ in log weight. For $m>M_i$ use the band entropy lower bound (10) of that paper and reduce $m$ to $M_i$ in the nonnegative terms. The displayed inequality applies and the expected multiplier term is at most $o(1)$.

Running the following command with standard Python 3 and assertions enabled also verifies the polynomial signs for convexity, all 2291 final entropy subintervals, and the final strict comparisons.

~~~sh
python -B nine.py
~~~

We obtain
$$
 \liminf_{d\to\infty}\frac{\log N_d}{d}
 \ge L_0>.259009,\qquad
 \log 10<8.89\cdot .259009.
$$
Taking $d=\lfloor\log_{10}a(n)\rfloor$ for $n>0$ gives $n\ge N_d$ and $a(n)<10^{d+1}$. Distinctness ensures $d\to\infty$, proving the theorem.

## 5. Certificate format

In [nine.py](nine.py) the input state indexes the outer blocks of both tables. In each transition block, row $a$ gives that state's row of $M_a$ in units of $10^{-5}$. In each value block the rows give the values of $P,A,B$ at that basis state in units of $10^{-6}$, with columns indexed by digit.

The search used a finer degree of freedom than a single balance. It varied transition matrices along with the tables of linear forms by locally linearizing their products. After rounding the transition probabilities a linear program with fixed matrices gave the tables of values. Only the displayed inequalities for the resulting rational data enter the proof. The checker uses no numerical optimization packages.
