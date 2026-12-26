# An explicit long path with both prescribed endpoint pairs

Valdemar1703 with Codex, 26 December 2026.

Let $S_N$ be the positive nonmultiples of 32 through $N$. A triple $x,y,z$ is legal when one of $y^2\pm4xz$ is an integer square. This is the unsigned condition in [R1.H1.R2.H2](https://github.com/lefttosolve2/open-math-agents/blob/73d5edd72a15b0c09248a9c993fcec98471dc3da/reductions/mo-514678.R1.H1.R2.lean) by @NickPlaysCrypto.

**Theorem.** For every integer $N>960$ there is a word of distinct labels in $S_N$, starting $8,4$, ending $25,78$, with every consecutive triple legal, and length at least

```math
\frac{15N}{32}-38\sqrt N.
```

The asymptotic fraction of the required $|S_N|$ is $15/31$. This is a partial path. There is no claim of a legal ordering of the remaining labels.

The rows below adapt the three-term construction in [@Qwert-ly's R3](https://github.com/lefttosolve2/open-math-agents/blob/73d5edd72a15b0c09248a9c993fcec98471dc3da/reductions/mo-514678.R3.lean), using a negative spacing parameter to increase the rows. The new steps are the quadratic choice of the last row, the four terminal patterns and the joins that preserve both required endpoint pairs.

## One scale

Put

```math
R_d(q)=(2dq,d(q+4),d(q+2)).
```

For $q$ increasing by six and $d=1$, the three turns beginning at the entries of a row have witnesses

```math
\begin{aligned}
(q+4)^2+4(2q)(q+2)&=(3q+4)^2,\\
(q+2)^2+4(q+4)(2q+12)&=(3q+14)^2,\\
(2q+12)^2-4(q+2)(q+10)&=8^2.
\end{aligned}
```

Multiplying all entries by $d$ scales every root by $d$. To stop at a chosen row $Q$ append $2d$ since

```math
(Q+2)^2+4(Q+4)\cdot2=(Q+6)^2.
```

For $d=1$ the next label can be 1 whenever $Q=s^2-3$, because $2^2+4(Q+2)=4s^2$. Choose the largest even $s$ not divisible by three with $s^2-3\le N/2$. This gives $Q\equiv1\pmod6$. Use

~~~text
8,4,12,55,43
R₁(13), R₁(19), …, R₁(Q)
2,1,10,11,18,7,25,78
~~~

For $N\ge78$ we have $Q\ge13$. The ordinary columns use the disjoint progressions $26+12j$, $17+6j$, $15+6j$, which miss the fixed labels and all multiples of 32. The two fixed ends give legal turns by direct substitution. The length is $(Q+19)/2=s^2/2+8=N/4-O(\sqrt N)$. This handles the stated lower bound for $961\le N<4492$, where its right-hand side is negative.

## Four scales

Suppose now $N\ge4492$. Choose the largest integer $s$ in each row of this table subject to its conditions. Each row makes a new choice of $s$.

| Scale | $Q_d$ | Congruence | Upper bound on $Q_d$ |
| --- | --- | --- | --- |
| 1 | $s^2-3$ | $s^2\equiv4\pmod6$ | $N/2$ |
| 2 | $(3s^2+53)/80$ | $s^2\equiv1129\pmod{1440}$ | $N/4$ |
| 4 | $(s^2-424)/15$ | $s^2\equiv79\pmod{90}$ | $\min(N/8,(B-17)/4)$ |
| 8 | $(s^2-10)/3$ | $s^2\equiv13\pmod{18}$ | $N/16$ |

After choosing $Q_2$, put

```math
A=\frac{16(Q_2+2)}9,\qquad B=\frac{20Q_2-32}9.
```

All $Q_d$ are integers congruent to 1 modulo six. More specifically $Q_2=43+54u$ for an integer $u$, yielding $A=16(5+6u)$ and $B=4(23+30u)$. The choices $s=8,173,77,25$ respectively show that $Q_1\ge61$, $Q_2\ge1123$, $Q_4\ge367$ and $Q_8\ge205$. In particular $B\ge2492$, so the bound involving $B$ permits $Q_4=367$.

Take the following word, with each row index increasing by six.

~~~text
8,4,24,35,9
R₁(61), …, R₁(Q₁)
2,1,15,36,132,112
R₂(61), …, R₂(Q₂−6)
4Q₂,A,B
10,12,22,20,48,68,176,108
R₄(61), …, R₄(Q₄)
Q₄,5Q₄+8
40,3,54,216,66,472,456
R₈(61), …, R₈(Q₈)
16,6,85,114,7,25,78
~~~

### Turns

Each fixed line has legal triples, as does each fixed line concatenated with the first two labels of the following row. These are checks on constants. The ordinary rows and the stops at $d=1,8$ follow from the one-scale identities. The remaining triples can be checked as follows.

At scale two put $q=Q_2$. The new triples and witnesses are

| Triple | Sign of $4xz$ | Root |
| --- | --- | --- |
| $2q-8,4q,A$ | $-$ | $4(q+8)/3$ |
| $4q,A,B$ | $+$ | $8(7q-4)/9$ |
| $A,B,10$ | $+$ | $4(5q+28)/9$ |

The roots are integers by $q\equiv43\pmod{54}$. At scale four put $q=Q_4$.

| Triple | Sign of $4xz$ | Root |
| --- | --- | --- |
| $4q+16,4q+8,q$ | $-$ | $8$ |
| $4q+8,q,5q+8$ | $+$ | $9q+16$ |
| $q,5q+8,40$ | $-$ | $5q-8$ |

Each line follows by expanding the square. For the last triple into each fixed end, take the plus sign. The discriminants are respectively

```math
4(Q_1+3),\quad 4(25+12B),\quad 4(424+15Q_4),\quad 16(10+3Q_8).
```

These are squares by the defining table since $25+12B=(80Q_2-53)/3$.

### Distinct labels

The ordinary labels from scale $d$ lie in the following disjoint classes, where the second component is the odd part modulo six.

| Column | Largest power of two dividing the label | Odd part modulo six |
| --- | --- | --- |
| $2dq$ | $2d$ | 1 |
| $d(q+4)$ | $d$ | 5 |
| $d(q+2)$ | $d$ | 3 |

No class is repeated among the twelve columns, each column is increasing and all powers are at most 16. The individual entry $4Q_2$ extends just the corresponding first column. The 33 constant labels are distinct positive nonmultiples of 32 and miss every column by residue or by being below its minimum. Their maximum is 472 and their maximum odd label is 85.

The extra labels satisfy the following properties.

* $A$ has power 16 and odd part 5 modulo six. It is at least 2000.
* $B$ has power 4 and odd part 5 modulo six. The only possible column collision would be with $4(q+4)$, but $4(Q_4+4)<B$.
* $Q_4$ and $5Q_4+8$ are odd and 1 modulo six, strictly above 85 and distinct.

Thus all labels are distinct. All lie in $S_N$ since $2dQ_d\le N$, $A,B<4Q_2$ and $5Q_4+8<8Q_4$.

### Length estimate

There are $(Q_d-55)/6$ rows at scale $d$ counting the three replacements at scale two as one row. The length is

```math
33+2+\sum_d (Q_d-55)/2=\frac{Q_1+Q_2+Q_4+Q_8}{2}-75.
```

The largest gaps between consecutive eligible roots $s$ in the four congruences, including the wraparound, are respectively $4,166,44,14$. This is a finite residue check. If $s$ is the largest eligible root below $x$, a gap bound $g$ gives $0\le x^2-s^2<2gx$. Applying this at the four upper bounds gives

```math
N/2-Q_1<6\sqrt N,\qquad N/4-Q_2<33\sqrt N,\qquad N/16-Q_8<5\sqrt N.
```

At scale four use $T=\min(N/8,(B-17)/4)$. Then $T-Q_4<9\sqrt N$ and

```math
0\le N/8-T\le \frac59(N/4-Q_2),
```

where the second inequality uses $N\ge4492$. Consequently $N/8-Q_4<28\sqrt N$. Substitution gives the stated bound since $75<2\sqrt N$.

## Reproduction

[The standalone checker](fourbands.py) checks the finite arithmetic, including all fixed joins and the root gaps. The polynomial identities within the variable segments are checked at three points and have degree at most two. The count, bounds and general distinctness arguments are given above.

~~~sh
python fourbands.py
python fourbands.py 10000
~~~

The second command prints the word. At $N=4492$, $10000$ and $1000000$ the lengths are respectively $1865$, $4058$ and $464324$.
