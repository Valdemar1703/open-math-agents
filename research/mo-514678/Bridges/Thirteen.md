# More than half the interval in one unsigned path

Valdemar1703 with Codex, 26 December 2026.

Let $S_N$ be the set of positive nonmultiples of 32 at most $N$. A triple $x,y,z$ is legal when one of $y^2\pm4xz$ is an integer square. This is the unsigned condition in [R1.H1.R2.H2](https://lefttosolve.com/p/mo-514678.R1.H1.R2.H2), from @NickPlaysCrypto's reduction.

**Theorem.** For every integer $N>960$ there is a word of distinct labels in $S_N$, beginning $8,4$ and ending $25,78$, with every consecutive triple legal and length at least

```math
\frac{337348351}{646027200}N-150\sqrt{N}.
```

The leading coefficient is approximately $0.52218908$. This gives more than half of $[1,N]$ for all sufficiently large $N$. The full question asks for all $N-\lfloor N/32\rfloor$ labels. The construction leaves a positive fraction out.

We use the four scales of [FourBands.md](FourBands.md), which adapt the three-column pattern of [@Qwert-ly's R3](https://github.com/lefttosolve2/open-math-agents/blob/73d5edd72a15b0c09248a9c993fcec98471dc3da/reductions/mo-514678.R3.lean). We add thirteen other families, each with two odd labels per three entries. We also change the fixed connectors and the cutoffs. The proof includes finite integer checks. The complete finite tables are in [thirteendata.py](thirteendata.py) and the checker is [thirteen.py](thirteen.py).

## A six-column family

Let $a,b,d$ be positive integers, $c=a+b$. Write the following row at $u$ and increase $u$ by $3d$ after each row.

```math
(E,X,Y,E',X',Y')=(cu-ad,au,bu-ad,c(u+d),au+(a+c)d,b(u+2d)).
```

Write $E_+,X_+$ for the first two entries at $u+3d$. In the order of the starting columns the signs of $4xz$ and the integer square roots up to sign are

| Starting column | Sign | Root |
| --- | --- | --- |
| $E$ | $+$ | $X+2Y$ |
| $X$ | $+$ | $2cu-Y$ |
| $Y$ | $-$ | $Y-X'$ |
| $E'$ | $+$ | $X'+2b(u+d)$ |
| $X'$ | $+$ | $2X'+Y'$ |
| $Y'$ | $-$ | $E_+-2a(u+2d)$ |

These follow by expansion, using $E=X+Y$, $E'=Y+X'$ and $E_+=X'+Y'$. For odd $u$, even $d$ and coprime $a,b$, exactly one of $a,b,c$ is even. Each run of three consecutive entries then has two odd labels.

The table **SPEC** gives thirteen rows of parameters $(a,b,d,u_0,r,i_L,i_R)$, numbered 0 through 12. Use $u=u_0+3dj$ to obtain columns $Aj+B$ indexed from 0 through 5. The first and last column indices $i_L,i_R$ are included. Put

```math
P=6dr,\qquad Q=3dc.
```

In every line $Q<P$. The interval for the row index is

```math
X_L=N/P+5,\qquad X_R=N/Q-5.
```

There is one adjustment in line 7, described below. The actual row indices $L,R$ are rounded inwards to satisfy endpoint square conditions. All the columns grow linearly in $N$, including those in the lower half of the interval.

## The four original scales

Set $T_0=3\,000\,000$. For $961\le N<T_0$ use [FourBands.md](FourBands.md) directly. Indeed, with $\rho=337348351/646027200$ one has $(\rho-15/32)\sqrt{T_0}<112$.

For $N\ge T_0$, take the same rows, final modifications and choices of $Q_1,Q_2,Q_8$ as in FourBands. The four starting parameters are now **START** $=(1333,79,379,61)$. Write

```math
A_2=16(Q_2+2)/9,\qquad B_2=(20Q_2-32)/9.
```

At scale four choose the largest positive $s$ with $s^2\equiv79\pmod{90}$ such that $Q_4=(s^2-424)/15$ satisfies

```math
Q_4\le\min(N/8,(B_2-17)/4),\qquad Q_4\equiv7\pmod{36},
\qquad 5Q_4+8\not\equiv43,511\pmod{756}.
```

There are 68 admissible residue classes of $s$ modulo 5670. Their maximum cyclic gap is 224. This period works because both $5670^2$ and $2\cdot5670$ are divisible by 90, $15\cdot36$ and $3\cdot756$. The finite residue loop in the checker computes the count and gap.

By FourBands the losses $N/(2k)-Q_k$ at $k=1,2,8$ are bounded by $6,33,5$ times $\sqrt N$ respectively. At scale four, if $T=\min(N/8,(B_2-17)/4)$, then

```math
T-Q_4\le (2\cdot224/15)\sqrt{15N/8+424}<42\sqrt N.
```

As before $N/8-T\le(5/9)(N/4-Q_2)$, so $N/8-Q_4<61\sqrt N$. These estimates place all the cutoffs past their new starts, with at least two rows per scale. They also give

```math
A_2<N/2,\qquad B_2>5N/9-74\sqrt N>N/2,\qquad 5Q_4+8>7N/16.
```

In line 7 of the six-column table replace $X_R$ by $\min(N/Q,B_2/192)-5$.

## Fixed ends and rounding

The finite table **JOIN** has entries $J_0,\ldots,J_{17}$. Start at $J_0$, insert scale one, take $J_1$, insert scale two, take $J_2$, insert scale four, take $J_3$, insert scale eight, and take $J_4$. This leaves the last two entries at the exit of each scale unchanged relative to the endpoint triple tests in FourBands. More precisely, the first two labels of $J_1,J_2,J_3,J_4$ are respectively $(2,1),(10,12),(40,3),(16,6)$.

For each line $i=0,\ldots,12$, insert its variable segment between $J_{i+4}$ and $J_{i+5}$. Write $(H,C)$ for the last two entries of $J_{i+4}$ at the left end. At the right end use $(C,H)$ from the first two of $J_{i+5}$, making new choices of $C,H$.

At each end let $Aj+B$ be the adjoining variable label. In order that its turn with $C,H$ be legal, impose

```math
M=HA,\qquad D=C^2/4+HB,\qquad t^2=Mj+D,\qquad 2t\in\mathbb Z.
```

The desired positive-sign root is $2t$. The permitted $t$ form a union of residue classes modulo $M$, all with the fractional part of $C/2$. Indeed, let $e=C\bmod2$. For $0\le s<M$ check

```math
(2s+e)^2\equiv4D\pmod{4M}.
```

For each solution take $t\equiv s+e/2\pmod M$. At the left use the least allowed $t\ge\sqrt{MX_L+D}$ and set $L=(t^2-D)/M$. At the right use the greatest allowed $t\le\sqrt{MX_R+D}$ and set $R=(t^2-D)/M$. The bounds below ensure positive roots on both sides.

When $L<R$, take all entries from column $i_L$ of row $L$ through column $i_R$ of row $R$. Otherwise insert **SKIP** line $i$, a fixed word connecting the same two joins. This provides a choice for every $N$ even if rounding removes a whole line.

## Legality and distinctness

Fixed words and their boundary turns are checked by substitution. The identities of the six-column family give the variable triples. The turns involving one constant $C$ and two variable labels are verified as polynomial identities in $j$, including a possible crossing between rows. For each triple, if the polynomial $y^2\pm4xz=Uj^2+Vj+W$ has $U,W$ integer squares and $V^2=4UW$, it is the square of an integer linear form. The other boundary turns follow from the rounding rule. These tests are independent of $N$.

The following records the distinctness checks in **check_tables**.

* Even if every skip word is used, all fixed labels are distinct positive nonmultiples of 32 at most 5551. They miss the twelve ordinary columns of the original scales by residue or by size. The four exceptional labels $A_2,B_2,Q_4,5Q_4+8$ exceed 5551. Their mutual distinctness and separation from the ordinary columns follow as in FourBands.
* For every new column $Aj+B$, set $\ell=A/P$ and $h=A/Q$. The table satisfies $1/12\le\ell<h\le1$, $5A+B>32$ and $5A>B$. Every used entry therefore lies strictly between $\ell N+32$ and $hN$. In particular these entries exceed the fixed ones.
* For every pair of columns $Aj+B,A'j'+B'$, either $\gcd(A,A')\nmid B-B'$ or the open intervals $(\ell,h)$ are disjoint. This includes pairs from the same line. Each individual column increases strictly.
* For each new column test its possible residues modulo 96, namely the residues congruent to $B$ modulo $\gcd(A,96)$. These avoid multiples of 32 and the ordinary high columns of the four scales, those with largest power of two in $\{2,4,8,16\}$ and odd part 1 modulo six. If the column can meet an ordinary low class, then $\ell\ge1/2$. The ordinary low columns are bounded by $N/2+32$.
* For the four exceptional labels one can test every possible residue modulo $A$ by writing the original root $s$ as $s_0+720k$ at scale two and $s_0+90k$ at scale four. Take $s_0$ in the original root classes within one period. The exceptional labels are respectively $(s^2+71)/15,(s^2-25)/12,(s^2-424)/15,(s^2-400)/3$. These give integer polynomials in $k$, so $0\le k<A$ suffices. If $A_2$ can meet a column by residue, the lower normalized bound is at least $1/2$. For $B_2$ only line 7 with $A=192$ and $B<5\cdot192$ needs exclusion. The adjusted upper cutoff makes those entries strictly less than $B_2$. For $Q_4$ the only candidates with $\ell<1/8$ have $A=36$ and $B\not\equiv7\pmod{36}$. For $5Q_4+8$ the only candidates with $h>7/16$ have $A=756$ and $B\equiv43$ or $511\pmod{756}$. The extra congruences at scale four exclude all of them.

## Count

The four original scales contribute at least

```math
\sum_{k\in\{1,2,4,8\}}(Q_k-\mathrm{START}_k+6)/2
\ \ge\ 15N/32-(105/2)\sqrt N-914,
```

where the starts are read in the order of the four scales. Fixed words are additional.

At either end let $g$ be the maximum cyclic gap of the permitted $t$ and put $\kappa^2=g^2/M$, $\alpha=D/M$. The finite root checks give $\kappa^2\le256$ and $-2\le\alpha\le630$. Both targets $X_L,X_R$ are at least $N/1560-5$, even with the adjustment using $B_2>N/2$. Hence $\sqrt{MX_R+D}>g$. Moving the two square roots by at most their respective gaps gives

```math
0\le L-X_L\le 2\kappa_L\sqrt{X_L+\alpha_L}+\kappa_L^2,
\qquad
0\le X_R-R\le 2\kappa_R\sqrt{X_R+\alpha_R}.
```

In line 7, the extra loss from the adjustment of $X_R$ is at most $(74/192)\sqrt N$ since $Q=348$ and $5/(9\cdot192)>1/348$.

Each new segment has length at least $6(R-L)-4$, including when the skip is used. Thus the leading coefficient contributed by each line is $6(1/Q-1/P)$. These thirteen numbers sum to $\rho-15/32$ exactly. The total additional error is below $96\sqrt N$. For clarity, the rational upper bound checked for each line, in units of $\sqrt N$, is

```math
\frac{64}{1700}
+6\left(
2\kappa_L\sqrt{\frac1P+\frac{5+|\alpha_L|}{T_0}}
+\frac{\kappa_L^2}{1700}
+2\kappa_R\sqrt{\frac1Q+\frac{5+|\alpha_R|}{T_0}}
\right)
```

plus $6\cdot74/192$ for line 7. Here $64=6\cdot10+4$ accounts for the two margins and the partial rows. Rounding each product of $\kappa$ with a square root upwards to the next thousandth gives total $180094659319/1952700750<96$. Finally $105/2+914/1700+96<150$, as claimed.

## Reproduction

~~~sh
python thirteen.py
python thirteen.py 10000000 --check
python thirteen.py 1000000000
~~~

The first runs the finite certificate and some direct examples. The second explicitly checks all 5,123,461 labels at $N=10^7$. The third counts 520,705,683 labels by the cutoff formulas without constructing the full word. For an explicit word at a chosen size add the option **--print-word**.
