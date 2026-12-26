# Arbitrarily narrow rows with two odds per three columns

Valdemar1703 with Codex, 26 December 2026.

Let $S_N$ be the positive nonmultiples of 32 through $N$. An unsigned triple $x,y,z$ is legal when one of $y^2\pm4xz$ is a square. The affine-row approach is related to @Harry-Jing's LeftToSolve notes 3055920 and 3056630 on [MO 514678](https://lefttosolve.com/p/mo-514678), which include a slope ratio $32/27$. We address a narrower interval and require the extremal parity pattern as well.

**Theorem.** Fix $0<\lambda<1$. There are constants $\gamma>0$ and $N_0$ such that for every $N\ge N_0$ there is a legal word of distinct labels in $S_N$ starting $8,4$ and ending $25,78$, of length

```math
\gamma N+O_\lambda(\sqrt N).
```

Except for two fixed words at the ends, every label is in $(\lambda N,N]$. In this variable segment every run of three has exactly two odds and one even, and each even label is twice an odd multiple of 3. Every internal turn of this segment uses the positive sign. The segment is formed by repeating six positive-slope affine columns and trimming the ends.

There is no uniform lower bound on $\gamma$ in this argument. It does not show how to cover the full interval. In the upper half, the indicated even labels avoid all ordinary high columns of [FourBands.md](FourBands.md). This assertion about residues concerns the variable segment.

## Rational slope triples near equality

We first prove that there are primitive positive integer triples $(w_0,w_1,w_2)$ with pairwise distinct entries, $\nu_2(w_0)=1$, $w_1,w_2$ odd, and $\max w_i/\min w_i$ arbitrarily close to one, such that all three cyclic expressions $w_{i+1}^2+4w_iw_{i+2}$ are squares. Indices on the slopes are read modulo three.

Write $\varphi=(1+\sqrt5)/2$. Choose a rational $r$ arbitrarily close to $\varphi$ satisfying

```math
r\equiv3\pmod8,\qquad r\equiv2\pmod5,\qquad r\equiv4\pmod{11}.
```

For example take a large denominator 1 modulo 440 and the nearest numerator in the required residue class. Put

```math
t=\frac{r^2-k}{r+k^2},\qquad h=r^2-rt=k+k^2t.
```

The rational triple $(1,t,h)$ has $t^2+4h=(2r-t)^2$ and $1+4th=(1+2kt)^2$. Requiring $h^2+4t$ to be a square gives the equation

```math
Y^2=r^4k^4+(2r^3-4)k^3+5r^2k^2-4rk+4r^3.
```

In fact the right side is $(rk(rk+1))^2+4(r^2-k)(r+k^2)$. At $r=\varphi$ and $k=\varphi-1$ the three slopes coincide. We want rational points with $k$ close to this value and with a prescribed 2-adic residue.

### A cubic with a point of infinite order

Define

```math
a=r^2,\quad b=r-2/r^2,\quad c=2+2/r^3-2/r^6,\quad W=ak^2+bk+c,
```
```math
L=-4r-2bc,\qquad K=4r^3-c^2.
```

Then the equation reads $Y^2=W^2+Lk+K$. Put $U=Y+W$, $V=4aUk+2bU+L$ and $(x,y)=(8aU,8aV)$. Completing the square in the resulting quadratic in $k$ yields

```math
y^2=x^3+A x^2+B x+C,\qquad
A=4b^2-16ac,\quad B=8a(4bL-8aK),\quad C=(8aL)^2.
```

Where $U\ne0$, one recovers $k=(V-2bU-L)/(4aU)$ and $Y=U-W$. The cubic has the following good reductions. The discriminant listed is that of the monic cubic polynomial, and the counts include the point at infinity.

| Prime | $r$ | $A$ | $B$ | $C$ | Discriminant | Point count |
| --- | --- | --- | --- | --- | --- | --- |
| 5 | 2 | 2 | 4 | 1 | 3 | 4 |
| 11 | 4 | 7 | 3 | 9 | 2 | 18 |

These are direct finite counts in [narrowproof.py](narrowproof.py). At these odd primes the Weierstrass discriminant is nonzero as well. If needed, clear the denominators globally by scaling $x,y$ with the square and cube of a common denominator coprime to 55. This preserves the two point counts. By [Michael Stoll, *Elliptic Curves*, Theorem 19.5](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ElliptischeKurven-SS2023/Notes-EllipticCurves-pub-screen.pdf), the rational torsion subgroup injects into both reduction groups. Its order therefore divides $\gcd(4,18)=2$. The curve has at least three rational points, namely the point at infinity and $(0,\pm8aL)$. Thus some rational point $P$ has infinite order.

### Simultaneous real and 2-adic approximation

There is a rational point on the quartic with $Y=W$ at

```math
k_0=-K/L=\frac{r^{12}-2r^6-r^3+1}{r^4(2r^6+r^3-2)}.
```

Here $k_0\equiv7\pmod8$ by substitution of $r\equiv3\pmod8$. For any $k$ in this residue class, the numerator and denominator of $t$ are respectively 2 and 4 modulo eight. Hence $\nu_2(t)=\nu_2(h)=-1$.

At $r=\varphi$ the value of $k_0$ is $(19\sqrt5-23)/18$. For $r$ sufficiently close, both $k_0$ and $\varphi-1$ belong to $(0,r^2)$. On this interval $W>0$ and the quartic right side is positive. Its positive square root gives a continuous real arc, with $U>0$, joining the image $P_0$ of the rational point at $k_0$ to the desired point at $k=\varphi-1$.

We justify retaining the congruence while approximating this real arc. The map to $k$ is continuous near $P_0$ over $\mathbb Q_2$ since $U\ne0$. Take a 2-adic neighborhood of the identity on the cubic such that translating $P_0$ by any member keeps $k\equiv7\pmod8$. This neighborhood contains an open subgroup of finite index. Indeed the projective curve over $\mathbb Q_2$ is compact, by normalizing the largest coordinate norm to one. The projective residue classes give a basis of clopen sets, and the group operations are continuous. In a clopen neighborhood $V$ of the identity contained in our neighborhood, compactness of $V$ gives a symmetric open identity neighborhood $D$ with $D+V\subseteq V$. The subgroup generated by $D$ is open, contained in $V$, and has finite index by compactness.

Some positive multiple $mP$ is therefore in that subgroup. On the real curve, the identity component is a circle and its index is at most two, by [*The Real Case*, Theorem 5.1](https://www.maths.tcd.ie/pub/Maths/Courseware/EllipticCurves/2016/RealCase.pdf). The point $2mP$ lies on that circle and still has infinite order. Its integral multiples are dense on the circle. The points $P_0+n(2mP)$ consequently approach any point on the indicated arc while preserving the 2-adic congruence.

This proves that $r$ and $k$ can be taken rational and arbitrarily close to the desired real values, with the three rational square conditions and valuations above. We may exclude the finitely many $k$ giving equal slopes, since $t$ varies nontrivially with $k$ and $h=r^2-rt$. Clear denominators of $(1,t,h)$ and divide out the gcd. The resulting primitive triple has the stated valuations. Every rational square root of an integer is integral. This completes the slope construction.

## From three slopes to six affine columns

Let $p_i>0$ and $-q_i<0$ be the two rational roots of

```math
w_i Z^2-w_{i+1}Z-w_{i+2}=0,
```

and set $d_i=p_i/q_i$. Use the six successive root parameters $p_0,p_1,p_2,-q_0,-q_1,-q_2$ and repeat. Define the six gaps

```math
(\delta_0,\ldots,\delta_5)=(1,-d_0,d_0d_1,-d_0d_1d_2,d_1d_2,-d_2).
```

Put $s_0=0$ and $s_{i+1}=s_i+\delta_i$, extending the gaps periodically. Write $\Delta=s_6$. The recurrence $s_{i+6}=s_i+\Delta$ holds. If the root parameter at index $i$ is $u_i$, then

```math
w_{i+2}\delta_{i+1}=-u_i^2w_i\delta_i
```

because $p_i q_i=w_{i+2}/w_i$.

At the limit of equal slopes all three ratios $d_i$ tend to $d=\varphi^2$. The limiting $\Delta$ is $1-2d+2d^2-d^3\ne0$, and the limiting three numbers $(s_{i+3}-s_i)/\Delta$ for $0\le i<3$ are

```math
1-\varphi,\qquad \varphi,\qquad 1/2.
```

Choose the slopes close enough that $\Delta\ne0$, these three ratios are nonintegral, $\lambda<\min w_i/\max w_i$, and $d_0w_0/w_2\ne1$.

We next choose a nonzero rational $T$ of the same sign as $\Delta$, making $m=T\Delta$ a positive integer. The valuation constraints can be met as follows. In the first root equation $w_0$ is even of valuation one and $w_1,w_2$ are odd. The two roots have valuations $0,-1$ in some order, by their sum and product. For the second equation the valuations are $0,1$ and for the third they are $0,0$. Thus $\nu_2(d_0),\nu_2(d_1)\in\{-1,1\}$ and $\nu_2(d_2)=0$. The six gap valuations have range at most two. Choose $\nu_2(T)$ to make their scaled minimum two. All $T\delta_i$ then have valuation from two to four.

By multiplying $T$ by a sufficiently divisible odd integer, make each $T\delta_i$ integral and divisible by 3 and by a common prime $P>\max(w_i,3)$. Increase the odd factor as needed to ensure that the following two constants are integers exceeding 78.

```math
C=|T\delta_1|w_1^2/w_2,\qquad D=|T\delta_0|w_1^2/w_0.
```

Their valuations are respectively in $[2,4]$ and $[1,3]$, so no further power of two is needed. Their ratio is $d_0w_0/w_2\ne1$.

Choose $r_0$ a sufficiently large positive odd multiple of 3 coprime to $P$. The six entries of row $j\ge0$ are

```math
X_i(j)=w_i(r_0+mj+Ts_i),\qquad i=0,\ldots,5.
```

They are positive integers. Extending to $i+6$ advances $j$ by one. The two slope and gap equations imply $X_{i+2}=u_i^2X_i-u_iX_{i+1}$. Thus $X_{i+1}^2+4X_iX_{i+2}$ is the square of $2u_iX_i-X_{i+1}$, with integral root. The factor in parentheses in $X_i(j)$ is always an odd multiple of 3. The valuation pattern is therefore $1,0,0,1,0,0$.

Distinct slopes give distinct residues modulo $P$. The columns of equal slope differ by three indices, and equality of entries in such columns would force $(s_{i+3}-s_i)/\Delta$ to be an integer. Each column itself increases. This proves pairwise distinctness across all rows.

## Two ends and prescribed outer pairs

Begin at column 1 of a row $j_L$ and end at column 1 of a later row $j_R$. Place $C$ immediately before the first entry and $D$ immediately after the final entry. To check a turn with one such constant, write the boundary label as $w_1 z$ and its variable neighbor as $w_i(z+h)$, where $h=T\delta_1$ on the left and $h=-T\delta_0$ on the right. With constant $|h|w_1^2/w_i$ one choice of sign gives $w_1^2(z+2h)^2$.

Let $Z=X_1(0)$ and $A=mw_1$. Put $H_C=Z+C$ and $H_D=Z+D$. These are distinct odd integers greater than 78. For either $K\in\{C,D\}$ choose the corresponding boundary row index from

```math
j=(2Z+K)n+A H_K n^2,\qquad n=0,1,2,\ldots .
```

Indeed $K^2+4H_K X_1(j)=(2Z+K+2A H_K n)^2$. Thus the left constant pair is $(H_C,C)$ and the right one is $(D,H_D)$. By [the bridge theorem](Bridge.md) we may connect $(8,4)$ to the former pair and the latter pair to $(25,78)$ using fixed words. In each call forbid all other endpoint labels and any already chosen fixed labels, so the two words are disjoint.

Write $w_-=\min w_i$, $w_+=\max w_i$ and $B=\max_i X_i(0)$. Choose the first eligible left index at least $\lambda N/(mw_-)$ and the last eligible right index at most $(N-B)/(mw_+)$. The gaps on both quadratics are $O(\sqrt N)$ at this scale. The choices have $j_L<j_R$ for sufficiently large $N$ since $\lambda<w_-/w_+$. All variable labels then lie in $(\lambda N,N]$ and miss the two fixed words. The coefficient claimed in the theorem is

```math
\gamma=\frac6m\left(\frac1{w_+}-\frac{\lambda}{w_-}\right)>0.
```

This proves the assertion with both prescribed outer pairs.

## Small explicit example and checks

For the upper half there is a separate example with the same parity pattern. Its even entries are 10 modulo 12, so this example drops the extra divisibility by 3. Take the row with slopes $186(119,69,110,119,69,110)$ and intercepts $(8041,7941,3190,35791,15525,29350)$. It starts at column 1 after the constant 3726 and ends at column 3 before 34986. This example uses a different choice of roots and intercepts from the general construction. The leading coefficient for $\lambda=1/2$ is $19/509082$.

~~~sh
python narrowproof.py
~~~

This checks the two finite-field counts, the 2-adic residue computation and the polynomial and integrality tests of the explicit example, including its fixed bridges. The general existence proof above uses the cited elliptic-curve theorems. It has not been formalized in Lean.
