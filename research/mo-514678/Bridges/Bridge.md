# Arbitrary finite connections and infinite orderings

Valdemar1703 with Codex, 26 December 2026.

Let $S$ be the set of positive integers not divisible by 32. A word of positive labels is legal if at every consecutive triple $x,y,z$, at least one of $y^2\pm4xz$ is an integer square. This is the unsigned condition in [R1.H1.R2.H2](https://lefttosolve.com/p/mo-514678.R1.H1.R2.H2). The use of a rational root in the recurrence below is related to [PJMS's Math.SE answer](https://math.stackexchange.com/a/5140834). The cube scaling, three-step transformations, valuation choices and connection bound are developed here.

**Theorem.** Let $(a,b),(c,d)$ be two ordered pairs of four distinct members of $S$. Let $B$ be any finite forbidden set disjoint from them. Write $M=\max(a,b,c,d)$ and $f=|B|$. There exists a legal word of distinct members of $S\setminus B$, starting $a,b$, ending $c,d$, and using at most 81 further labels. Every label is at most

```math
2^{500}M^4(f+1)^3.
```

The bound is deliberately loose. It gives connectors for any fixed finite configuration. It does **not** give a Hamiltonian word in $S\cap[1,N]$ for each prescribed $N$.

**Consequences.** There is an infinite legal permutation of $S$ beginning at any specified pair of distinct elements, with the label at position $n$ bounded by $O(n^7)$. There is also a legal permutation of all positive integers, yielding a two-sided ordering of $\mathbb Z$ satisfying the original discriminant condition at every center. Proofs are below.

## Signed rational steps

Use signed rational entries until the last step. Write $\nu$ for the exponent of 2 in a nonzero rational, and call the rational a unit if $\nu=0$. Congruences for rationals with odd denominator have their usual meaning, with that denominator inverted. For $t\ne0$ use the transition matrix

```math
F(t)=\begin{pmatrix}0&1\\-t^2&t\end{pmatrix}.
```

It takes the pair $(x,y)$ to $(y,z)$ with $z=ty-t^2x$. Then $y^2-4xz=(y-2tx)^2$. Reversing any signed word preserves its square tests. A rational square root of an integer is integral, by reducing its fraction. Thus after obtaining integers, taking absolute values gives legal unsigned triples.

There are two useful identities.

1. $F(t)^3=-t^3 I$. Consequently, to pass from $(\alpha^3x,\alpha^3y)$ to $(\beta^3x,\beta^3y)$, append
   $$
   -\alpha\beta(\beta x+\alpha y),\quad\beta^3x,\quad\beta^3y.
   $$
   These are three steps with $t=-\beta/\alpha$. When both scaled pairs are integral, so is the connecting label. Indeed $(\alpha^2\beta y)^3=(\alpha^3y)^2(\beta^3y)$ is integral, and likewise for the other mixed product. Each mixed product is bounded in absolute value by the largest magnitude in the two pairs.
2. Write $U(s,k)$ for the three successive parameters $ks,s,s$ and $L(s,k)$ for $s,s,ks$. Their actions on column vectors are
   $$
   U(s,k)=-s^3\begin{pmatrix}k^2&(1-k)/s\\0&1\end{pmatrix},\qquad
   L(s,k)=-s^3\begin{pmatrix}1&0\\k(1-k)s&k^2\end{pmatrix}.
   $$
   These follow by multiplying the three matrices.

We first build a rational word in which **each individual triple** has three distinct nonzero magnitudes. Repetitions farther apart will be removed by independent cube scalings.

## Preparing the ends

For a pair with both valuations equal to 4, divide both labels by 8 temporarily. Keep a factor 2 to restore the given pair by cube scaling. On every other pair keep factor 1. We now have a state $(A,B)$ of two valuations in $\{0,1,2,3,4\}$ other than $(4,4)$.

The starting pair can be extended in at most four steps to state $(0,1)$. The final pair, read backwards, can be extended in at most four steps to $(1,0)$. Maintain integral entries and avoid state $(4,4)$ throughout. Here are distance tables, with rows indexed by $A$, columns by $B$, and the first table targeting $(0,1)$.

~~~text
1 0 2 2 2       2 1 3 3 3
1 4 3 3 3       0 3 4 2 2
1 4 2 2 2       2 3 3 3 3
1 2 3 3 3       2 1 4 2 2
1 2 3 2 -       2 1 4 3 -
~~~

To verify, consider $t=2^j p$ for $-4\le j\le1$ and $p$ positive odd. Let $h=j+\min(B,A+j)$. If $B\ne A+j$, the valuation of $z=t(y-tx)$ is $h$. Otherwise we may prescribe any $C>h$ by taking a suitable odd residue class of $p$ modulo $2^{C-h+1}$. In fact after removing the common power of two from $y,2^jx$, their odd parts give an odd ratio, and $p$ should differ from that ratio by exactly $2^{C-h}$ modulo $2^{C-h+1}$. Use only moduli at most 64. Retain the steps to $(B,C)$ among the 24 allowed states. The function **norm_states** in [bridge.py](bridge.py) computes the two tables by breadth-first search.

For a step giving the desired valuation, the next entry is a dyadic rational with nonnegative valuation and hence an integer. The equations $z=\pm x,\pm y$ exclude at most eight values of $p$ since each is quadratic with nonzero leading coefficient. Taking one of the first nine choices in the progression suffices. Thus $p\le576$ and $t\le1152$. Each step increases the running maximum magnitude by a factor at most $1152+1152^2<2^{21}$. The entries of both preparations have magnitude at most

```math
D=2^{84}M.
```

Write the new starting pair as $(x,y)$ and the new final pair, in forward order, as $(X,Y)$. Both have valuations $(0,1)$.

## Four three-step blocks

Choose $c_0\in\{1,-1,3,-3\}$ with $c_0^3 X\equiv x\pmod8$. This works since each odd residue cubes to itself modulo eight. Put

```math
x_*=c_0^3X,\qquad y_*=c_0^3Y,\qquad
\beta=(x_*-x)/y,\qquad \eta=(y_*-y)/x_*.
```

Both $\beta$ and $\eta$ are multiples of 4 among the rationals with odd denominator. For the latter, $y_*$ and $y$ are both 2 modulo 4.

First apply $U(s,3)$ followed by $U(u,1/3)$ with

```math
u=\frac{3s}{1+9\beta s/2}.
```

For odd integer $s$ this is a nonzero unit. Up to the factor $(su)^3$ the output is $(x+\beta y,y)=(x_*,y)$, by the matrix identities. In each upper block the input has valuations $(0,1)$ and the next three entries have valuations $(0,0,1)$. With these parities the only possible equality of magnitudes within a triple is between the first and third entries of the five-entry word or between the third and fourth.

There is an odd $s$ with $1\le s\le45$ avoiding all these equalities in both blocks. For the first block the third and fourth entries are

```math
z=3sy-9s^2x,\qquad w=2s^2 y-9s^3x.
```

The tests $z=\pm x,z=\pm w$ exclude at most ten values. For the second block divide out $-s^3$, put $h=9\beta/2$ and use the following first, third and fourth entries.

```math
x'=9x-2y/s,\quad
z'=\frac{3sy+(hy-9x)s^2}{(1+hs)^2},\quad
w'=\frac{-27s^3x_*}{(1+hs)^3}.
```

After clearing denominators the four tests $x'=\pm z',z'=\pm w'$ are nonzero polynomials of degree at most three. For the first pair of tests see the constant term $-2y$, and for the second pair see the linear term $3y$. At most 22 values in all are excluded, fewer than the 23 choices.

Next, with the existing common cube temporarily divided out, apply $L(v,3)$ followed by $L(w,1/3)$, where

```math
w=3v+9\eta/2.
```

Here the letter $w$ is reused for a block parameter. Choose $v$ odd with $9y-6v x_*\equiv4\pmod8$. Exactly one odd residue modulo 4 works. After the first block, dividing out $-v^3$ gives $(x_*,9y-6v x_*)$ of valuations $(0,2)$. After both, dividing out $(vw)^3$ gives $(x_*,y+\eta x_*)=(x_*,y_*)$. The block parameters are all units. The same two possible types of equality as above must be avoided, since the two middle new entries of each block are odd and the last is even.

The first block's third and fourth entries are $v(y-vx_*)$ and $-v^3x_*$. In the second block after removing $-v^3$ they are $w(9y-6vx_*-wx_*)$ and $-w^3x_*$. In each case these are polynomials of exact degrees two and three in $v$, and the first entry is $x_*$. Thus at most 20 values are excluded. There are 21 choices in the required odd residue class from 1 through 83.

Restoring the common factors, the complete transformation takes $(x,y)$ to $\Lambda^3(X,Y)$ with $\Lambda=c_0suvw$ a rational unit. Append the reversed final preparation scaled throughout by $\Lambda^3$, overlapping its first pair with this output. The resulting signed rational word $z_0,\ldots,z_{m+1}$ uses $12\le m\le20$ transitions. Every triple has distinct nonzero magnitudes. All valuations are in $[0,4]$, and no adjacent pair has both valuations 4.

## Clearing denominators

Assign a base factor $k_i$ to each triple $z_{i-1},z_i,z_{i+1}$ for $1\le i\le m$. We will multiply the triple by the cube of that factor. Use the same factor on all the triples of a block, including its initial pair. Write $d_u,d_w$ for the positive reduced denominators of $u,w$.

| Segment | Base factor |
| --- | --- |
| Starting preparation | $1$ |
| $U(s,3)$ | $1$ |
| $U(u,1/3)$ | $3d_u$ |
| $L(v,3)$ | $1/(su)$ |
| $L(w,1/3)$ | $3d_w/(su)$ |
| Reversed final preparation | $1/\Lambda$ |

All these factors are units. The scaled triples have integer entries. For the second upper block the new entries have denominators dividing $9d_u^3$ by the formulas for $U$. For the lower blocks the factor $1/(su)$ first removes the preceding common cube. In the final lower block the first new entry is quadratic in $w$ with integer coefficients, the second is $-w^3$ times the first input, and the last entry after removing the previous cube is $-w^3y_*$. Thus $d_w^3$ suffices there. The preparations are integral after removing the common cube.

For an explicit bound set $E=2^{17}D$. Both numerators in absolute value and both denominators of $u,w$ are at most $E$. This follows from $|x_*|,|y_*|\le27D$, $s\le45$, $v\le83$ and the formulas above. Before the second upper block the magnitudes are at most $2^{20}D$, by the displayed formulas for its predecessor. Before the second lower block, after removing $(su)^3$, they are at most $2^{34}D$ since $|9y-6vx_*|<2^{14}D$ and $v^3<2^{20}$. For either second block, clearing denominators as in the table gives a factor at most $2^{10}E^3$ times the larger of the preceding bound and $v^3|y_*|$. This follows from the quadratic and cubic formulas, using the simplified final output $-w^3y_*$ after removal of the preceding cube in the lower case. In particular every entry of every base-scaled triple is at most

```math
2^{50}E^3D
```

in magnitude.

## Separating all labels

Keep the original endpoint pairs as two extra pieces numbered 0 and $m+1$. The first piece multiplies $z_0,z_1$ by the cube of $\alpha_0$, the initial preparation factor 1 or 2. At the final piece $\alpha_{m+1}$ is the final preparation factor 1 or 2 divided by $\Lambda$. This restores precisely the requested endpoint pairs.

On each of the $m$ triples choose $\alpha_i=k_i b_i$ with $b_i$ a positive odd integer. Apply the first matrix identity between successive pieces at their overlapping pairs. In order, the output consists of the starting pair, a single joining label, the first scaled triple, a joining label, the second scaled triple, and so on through one last joining label and the final pair. The joining label between pieces $i$ and $i+1$ is

```math
-\alpha_i\alpha_{i+1}(\alpha_{i+1}z_i+\alpha_i z_{i+1}).
```

All entries are integers. The square tests inside and across pieces hold by construction, independently of the factors $b_i$.

Choose residues $b_i$ modulo 4 first. At any overlap of two units with unequal label valuations the joining label has the smaller valuation. With equal label valuations $h\le3$, choose the next factor modulo 4 so the two odd parts after removing $2^h$ add to 2 modulo 4. This gives valuation $h+1$. The same choice works from right to left when the right factor is already fixed. A restoration factor of valuation 1 at an endpoint meets two labels of valuation 1, giving joining valuation 2 regardless of the adjacent unit. The pair at the end of the starting preparation has valuations $(0,1)$, so there is an overlap imposing no condition. Choose factors from the left and from the right up to this overlap.

Finally choose each $b_i$ in its progression from left to right. At each step impose avoidance of the given four endpoint labels, the forbidden set, all previously chosen magnitudes, zero and repetitions within the new labels. The incoming joining label is a degree-two polynomial with nonzero leading coefficient in $b_i$, and the three scaled entries are nonzero cubic monomials with distinct magnitudes of coefficients. At the last step there is also the outgoing degree-two joining label. To make its leading coefficient distinct up to sign from that of the incoming one, at the preceding step additionally exclude

```math
|\alpha_{m-1}z_{m-1}|=|\alpha_{m+1}z_{m+1}|.
```

These extra exclusions are at most two linear equations. Thus all the tests imposing inequalities remove roots of nonzero polynomials of degree at most three. There are at most five new labels and at most $85+f$ existing or forbidden magnitudes. A bound for the number of roots excluded is

```math
3\bigl(5+2\binom52+10(85+f)+2\bigr)<3000(f+1).
```

Take the first $3000(f+1)$ choices in each progression, so $b_i<2^{14}(f+1)$. All labels in the scaled triples are then bounded by $2^{42}(f+1)^3\cdot2^{50}E^3D$. The joining labels cost at most twice this, which is below $2^{500}M^4(f+1)^3$. Taking absolute values proves the theorem. The total length is $4m+5\le85$.

## Infinite consequences

Starting with any two distinct members of $S$, always connect the current final pair to the two least unused members in increasing order. Take the forbidden set to consist of all previously used entries except the current final pair. Append the new word with the common pair overlapped. All turns across the join hold. At least the smallest missing member is included each time, so every label is eventually used.

At step $j$ the total number used is $O(j)$. The least two unused labels are therefore $O(j)$ since $S$ has positive density. The previous terminal pair was also chosen this way, apart from the fixed initial pair. Thus both $M$ and $f$ in the theorem are $O(j)$, giving the stated $O(n^7)$ bound at position $n$. The position of each label $x$ is $O(x)$ as well.

For arbitrary positive integers the same extension principle applies after two preliminary steps at each end. For valuations $A,B\ge0$, let $j=-\min(B,\lfloor A/2\rfloor)$. If $B\ne A+j$ then $j+\min(B,A+j)$ equals 0 or 1. In case of equality choose the next valuation one larger than that minimum expression, as in the preparation rule. In either case we can obtain infinitely many distinct positive magnitudes of valuation at most 2 by varying the odd parameter in its residue class and taking absolute values. Avoid the finitely many forbidden or already used labels at each such step. Two steps leave a pair in $S$, to which the bridge theorem applies. This proves an infinite legal ordering of the positive integers.

Given the latter ordering, assign signs successively as in [Ilya Bogdanov's comment](https://mathoverflow.net/questions/514678/permutation-a-i-02n-of-n-cdots-n-exists-for-all-n-with-sqrt#comment1344246_514678) to get $a_0,a_1,\ldots$ with signed square discriminants. Then

```math
\ldots,-a_2,-a_1,-a_0,0,a_0,a_1,a_2,\ldots
```

is an ordering of $\mathbb Z$ with all its discriminants squares. The central discriminant is $4a_0^2$, and the two neighboring tests have an outer entry equal to zero.

For two *fixed* endpoint pairs in $S$, the finite theorem also gives $\Omega(N^{1/3})$ pairwise disjoint sets of helpers through $N$ by repeatedly forbidding the previous helpers. This is consistent with the obstruction to a linear supply of bounded-length connections in [Obstructions.md](https://github.com/Valdemar1703/open-math-agents/blob/3e504558e5b56e2016924069fa139ef03baee752/research/mo-514678/Connected/Obstructions.md).

## Reproduction

~~~sh
python bridge.py
python bridge.py 8 4 25 78 --avoid 1 2 3
~~~

The first checks the two valuation tables, all 625 choices of endpoint valuations on a representative set of labels and further forbidden-set examples. The second prints one word. The code checks every triple, all exclusions, distinctness and the size bound with exact arithmetic. The general proof is mathematical, without a Lean verification.

The companion [ray.py](ray.py) generates nested finite prefixes of the infinite constructions.

~~~sh
python ray.py --steps 256
python ray.py --steps 256 --signed
~~~

The first example gives 15,954 distinct members of $S$ and includes all such members through 632. The second gives a two-sided word of length 33,157 including $[-677,677]$. Both use much larger labels as well. Each example checks every label and every turn.
