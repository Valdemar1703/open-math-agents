# Random layers for the remaining finite design

This completes the last case in the [finite core argument](Core.md). The [overview](README.md) records the scope of the verification and prior work.

## Statement

Let $N,s,q,b$ be nonnegative integers. Assume

$$
s\ge16,\qquad q\ge2,\qquad H_0=s-q-2\ge12,\qquad N\le112(s+1),
$$
$$
2s+b\le N+2,\qquad
s+bd\le N,\qquad d=1+\left\lfloor\frac{H_0}{q-1}\right\rfloor.
$$

Put $p=q+b$. There is a surjective vertex coloring of $N$ vertices by some $H$ colors with $1\le H\le H_0$, together with $P=p+H$ pairs of edges of the complete graph, satisfying the following conditions.

* All $2P$ edges are distinct.
* Every set of $r$ vertices contains at most $r$ complete pairs.
* If $r=s$ and the set displays $h$ vertex colors, it contains strictly fewer than $q+h$ complete pairs.

This implies the design requested by R3.H3. Substitute $N=n+1,\ s=k+1,\ H_0=v-1,\ b=p-q$. Then $d=\lfloor(k-2)/(q-1)\rfloor$ and $s\ge16$ by $v\ge13,\ q\ge2$. Order the pairs and the two edges of each pair arbitrarily to get the required embeddings.

The proof uses finite counting, the arithmetic and geometric mean inequality for rational numbers, and a short [rational checker](verify_rational.py) with [numerical data](rational.json). It does not require logarithms or limits. The [partial Lean formalization](Random.lean) covers the construction and probability estimates up to the three bounds in Section 2, conditional on their numerical comparison with (2). The rest of the comparison here is a proof on paper with exact numerical certificates.

## 1. Random layers and two possible matchings

Put

$$
H=\min(H_0,\lfloor N/3\rfloor),\qquad P=H+q+b,\qquad
L=\lfloor N/H\rfloor,\quad D=LH,\quad
\ell=\left\lceil\frac{P}{\lfloor D/4\rfloor}\right\rceil .
$$

Call the case $H=H_0$ regular and the other case truncated. We have $N\ge2s-2\ge30,\ H\ge10,\ L\ge3,\ D\ge30$. In the truncated case $L=3$ and $N\le D+2$. In either case $D\le N\le D+H-1$, so

$$
P\le N-s\le D-q-3,\qquad D\ge s+q+1,\qquad 1\le\ell\le4.
$$

If $\ell=1$, the case is regular since in the truncated case $P>H>D/4$. **For this single-layer case only**, replace $L$ by $\lceil4P/H\rceil$ and $D$ by $LH$. This still gives $56\le4P\le D\le N$, since $H\ge12,\ q\ge2$. The original $D$ was a multiple of $H$ at least $4P$. The estimates involving $N-D$ above will only be used for multiple layers.

Split $D$ active vertices into $H$ classes of size $L$, each with its own color. Give every remaining vertex any of the $H$ colors. Take $\ell$ independent uniform permutations of the active vertices. Each gives a layer of disjoint ordered four-sets, called squares, obtained by grouping successive entries four at a time. Use all $\lfloor D/4\rfloor$ squares of each layer except possibly the last, where we take just enough initial squares to reach $P$ squares in total. Squares in different layers are indexed separately.

On a square $(a,b,c,d')$ use the pair $ab,cd'$ if neither edge has been used in earlier layers. Otherwise use $ac,bd'$ if both are available. If both choices fail, skip the square and record a failure. Within a layer the squares are disjoint.

In layer $j=0,\ldots,\ell-1$, the earlier graph of designated edges has maximum degree at most $j$. Failure requires one old edge from each of the two matchings. The four choices each prescribe two edges meeting at a specified one of the four positions. Conditional only on the previous layers, the probability for a given choice is at most $j(j-1)/((D-1)(D-2))$. Indeed, after the common vertex is fixed, the two ordered neighbors have at most $j(j-1)$ possibilities. Summing over choices, squares and layers gives

$$
\mathbb P(\text{some failure})\le
\frac{D}{(D-1)(D-2)}\sum_{j=0}^{3}j(j-1)
=\frac{8D}{(D-1)(D-2)}<\frac13 .
$$

For $\ell=1$ failure is impossible.

When there is no failure the $2P$ designated edges are distinct, and a pair is contained in a selection exactly when its whole square is contained. At most $\ell r/4\le r$ squares are contained on $r$ vertices.

## 2. A union bound for the remaining size

Fix $1\le h\le H$ and write $e=q+h$. If at least $e$ complete squares occur on $s$ vertices displaying $h$ colors, choose just $e$ such squares. Their union has size at most $s$ and lies in the $Lh$ active vertices of some $h$ classes. Write $B_h$ for the probability of this last event in the original random layers, without conditioning on successful edge designation. We may assume

$$
4e\le\ell\min(Lh,s),\qquad e\le P .
\tag{1}
$$

Otherwise the event is impossible. We will prove, for $\rho=5/6$ in one layer and $\rho=4/5$ in multiple layers,

$$
B_h\le \rho^e/F,\qquad F=
\begin{cases}4 & h<H,\\ 1 & h=H.\end{cases}
\tag{2}
$$

Then $\sum_{h=1}^H B_h\le\rho^3/(4(1-\rho))$. Indeed $e$ starts at $q+1\ge3$, and the final term $\rho^{q+H}$ is at most $\rho^{q+H}/(4(1-\rho))$. The finite geometric sum gives the bound. This is $125/144<1$ in one layer and $16/25<2/3$ in multiple layers. Including the probability of edge failure gives a total strictly below one, proving the statement.

### Containment of fixed squares

For $e$ specified squares, with $e_j$ from layer $j$, the probability of containment in a fixed set of $X$ active vertices equals the product of falling factorial ratios

$$
\prod_j\frac{(X)_{4e_j}}{(D)_{4e_j}}
\le V(X):=\left(\frac{X+1/2-2e/\ell}{D+1/2-2e/\ell}\right)^{4e}.
\tag{3}
$$

Use $X=Lh$, or $X=s$ when $s\le D$, so $4e/\ell\le X\le D$. A zero product is immediate. Otherwise consider the $4e$ factors $f(t)=(X-t)/(D-t)$, with $t=0,\ldots,4e_j-1$ in each layer. Their average index is $2\sum_j e_j^2/e-1/2\ge z:=2e/\ell-1/2$ by the sum of squares inequality. Direct subtraction gives

$$
f(t)\le f(z)-\frac{D-X}{(D-z)^2}(t-z).
$$

The difference between right and left is $(D-X)(t-z)^2/((D-z)^2(D-t))$. Thus the arithmetic mean of the factors is at most $f(z)$. The arithmetic and geometric mean inequality gives (3).

The following are upper bounds for $B_h$ wherever indicated.

| Mode | Bound | Selection |
|---|---|---|
| 0 | $\binom Pe\binom Hh V(Lh)$ | Choose classes. |
| 1 | $\binom Pe\binom Hh\binom{Lh}s V(s)$ | Choose classes and slots, if $Lh\ge s$. |
| 2 | $\binom Pe\binom Ds V(s)$ | Choose any $s$ active slots, if $D\ge s$. |

These are union bounds. In the last two modes, extend the occupied slots to a set of size $s$. One layer uses only mode 0. In fact we show that at least one of the applicable upper bounds is at most the right hand side of (2). All contradictions below need only the assumption that *every* applicable bound exceeds that target. The existence of a successful bound is called `fits` in [the Lean proof](Random.lean).

## 3. Rational comparison of products

We recall the arithmetic and geometric mean inequality in the form $\prod r_j\le(\sum r_j/n)^n$ for $n>0$ nonnegative rational factors. One can prove this entirely over the rationals. Divide by the mean when it is positive. For a list of sum at most its length, if some factor $r>1$, another factor $t<1$ must exist. Replace these by $rt$, using $rt\le r+t-1$, and induct on the length. Otherwise all factors are at most one.

For $t>0$, the binomial theorem gives

$$
\binom nj\le (1+t)^n(1/t)^j .
\tag{4}
$$

If $0<j<n$, the left side may be doubled. Indeed the adjacent terms divided by the term at $j$ sum to $j/((n-j+1)t)+(n-j)t/(j+1)\ge1$ by the mean inequality. When $h<H$ we have $e<P$. Hence modes 0 and 1 gain a factor of four from $\binom Pe,\binom Hh$. Mode 2 gains the same factor from $\binom Pe,\binom Ds$ in multiple layers because $s<D$.

Fix $K=4096$. For any positive rational $a$, choose a rational $g(a)$ satisfying

$$
1+g(a)/K>0,\qquad (1+g(a)/K)^K\ge a .
\tag{5}
$$

In each application these numerical inequalities suffice. In particular $g(a)>0$ for $a>1$. Take all the parameters in this comparison to be rational. Suppose a product

$$
\prod_j a_j^{n_j}\ (A/B)^{4e}>1
$$

has positive rational factors, integer exponents $n_j\ge0, e>0$, and $0<a\le B\le b'$ with $a<b'$. For any $C>0$ put

$$
\mathcal R(A,B;C,a,b')=
4\left(\frac AC-1+
\frac{b'-B}{b'-a}\,g(C/a)+\frac{B-a}{b'-a}\,g(C/b')\right).
$$

Then

$$
\sum_j(n_j/e)\,g(a_j)+\mathcal R(A,B;C,a,b')>0.
\tag{6}
$$

To prove this, choose an integer $J>0$ and an integer $0\le j\le J$ with $j/J=(b'-B)/(b'-a)$. By the mean inequality $B^J\ge a^j(b')^{J-j}$. Raise the given product to power $J$, and bound $(A/B)^J$ above by $(A/C)^J(C/a)^j(C/b')^{J-j}$. Replace the constants $a_j,C/a,C/b'$ by the right powers from (5). The resulting product of rational factors still exceeds one, so the sum of each factor minus one, with multiplicity, is positive. Divide by $Je$. The factors $A/C$ occur $4Je$ times. This gives (6).

For brevity put

$$
\mathcal T(U,V,t)=U g(1+t)+V g(1/t).
$$

Use (6) on products obtained from (4). In particular, when dividing by $\rho^e$, combine $(1/t_2)^e$ from $\binom Pe$ with $(1/\rho)^e$ before applying (6).

## 4. One layer. Five intervals

Only the regular case occurs, with $H=s-q-2$ and the reduced $L=\lceil4P/H\rceil$. Write

$$
x=q/e,\quad i=1/e,\quad c=1-x=h/e,\quad y=H/e .
$$

We have $2i\le x<1,\ i\le1/3$ and $y\ge4-x-2i$ by (1). In particular $h<H$ and $e<P$.

Fix an interval $l\le x\le r$ in $[0,1]$. Put

$$
W=4-2r,\quad
G=112x-111i+\frac{111((l+r)x-lr)+223ri}{W},\quad
U=112r+\frac{111r^2}{W}+\frac16,\qquad
\gamma=\frac{1}{5+4U/W}.
$$

Then $y\ge W$ and

$$
\frac Pe-y
\le x+\frac{(111(y+x)+334i)(x-i)}y
=112x-111i+\frac{111x^2+223xi-334i^2}{y}
\le G\le U.
$$

The first inequality uses $bd\le N-s\le111s+112$ and $d>H/(q-1)$. The numerator in the middle fraction is $(111x+334i)(x-i)\ge0$. Use $x^2\le(l+r)x-lr$, then $-111+223r/W\le1/2$ and $i\le1/3$. Consequently $L\le5+4U/W=1/\gamma$.

Put $\delta=(2e-1/2)\gamma$. Mode 0 gives

$$
B_h\le\binom Hh\binom{H+p}e
\left(\frac{h-\delta}{H-\delta}\right)^{4e}.
\tag{7}
$$

Here $P=H+p$ and $0<\delta\le (2e-1/2)/L<h$ by $Lh\ge4e$. Dividing numerator and denominator in (3) by $L$ gives the ratio $(h-z)/(H-z)$ at $z=(2e-1/2)/L$. This ratio decreases for $z<h<H$, so replacing $z$ by $\delta$ is an upper bound.

In (7) we can decrease $H$ to $H_*=4e-q-2$, with $h,p,\delta$ fixed. We have $H\ge H_*\ge2e$. At each step the quotient of the two original binomial coefficients by their counterparts at $H-1$ is

$$
\frac{H}{H-h}\frac{H+p}{H+p-e}\le\left(\frac H{H-e}\right)^2.
$$

This is covered by the increase of the last factor, because

$$
\left(\frac{H-\delta}{H-1-\delta}\right)^{2e}
\ge1+\frac{2e}{H-1-\delta}\ge\frac H{H-e}.
$$

The denominators are positive since $\gamma\le1/5$.

Now put

$$
Y=4-x-2i,\quad Z=Y+G,\quad
A=1-x-(2-i/2)\gamma,\quad B=Y-(2-i/2)\gamma .
$$

These give $Y=H_*/e,\ Z\ge(H_*+p)/e$. On the rectangle $l\le x\le r,\ 0\le i\le i_*:=\min(1/3,r/2)$, we have

$$
0<a:=4-r-2i_*-(2-i_*/2)\gamma\le B
\le b':=4-l-2\gamma .
$$

Both binomials at $H_*$ have interior indices. Thus if (2) fails, (4) and (6) imply

$$
\mathcal T(Y,1-x,t_1)+Zg(1+t_2)+g(6/(5t_2))+
\mathcal R(A,B;C,a,b')>0.
\tag{8}
$$

For each row of this table the expression is affine in $x,i$. The checker verifies that it is negative at all four corners. Only the affine expression is evaluated at these corners. The positivity hypotheses on the original factors need hold only for actual candidate parameters. The last three columns use units of $1/10000$.

| $l$ | $r$ | $t_1$ | $t_2$ | $C$ |
|---|---|---:|---:|---:|
| 0 | 1/5 | 2840 | 492 | 7880 |
| 1/5 | 1/4 | 2667 | 378 | 7490 |
| 1/4 | 3/8 | 2500 | 304 | 7180 |
| 3/8 | 1/2 | 2500 | 324 | 6050 |
| 1/2 | 1 | 2143 | 139 | 4950 |

This proves (2) for one layer.

## 5. Multiple layers. Linear inequalities

Here $2\le\ell\le4$ and $L=\lfloor N/H\rfloor$. Use the normalized variables

$$
y=H/e,\quad x=q/e,\quad i=1/e,\quad u=(H_0-H)/e,\quad c=1-x=h/e,
$$
$$
R=D/e=Ly,\qquad M=Lh/e=Lc,\qquad S=s/e=y+x+u+2i,\qquad Z=P/e.
$$

The last coordinate $Z$ is called `P` in the checker.

First suppose $y\ge64$. Then $Z\le R\le116y$, as $R=3y$ if truncated and $R\le112(S+i)\le112(y+2)$ otherwise. Use mode 0 with the crude probability $(h/H)^{4e}$ and $\binom nj\le(3n/j)^j$. The latter follows from (4) at $t=j/n$, with the same doubling for interior indices. Indeed $(1+j/n)^n\le(1+1/n)^{jn}\le3^j$ since $(1+1/n)^n\le\sum_{k=0}^n1/k!\le3$ by $k!\ge2^{k-1}$ for $k\ge1$. It follows that

$$
F B_h\le(3Z)^e\,3^h(h/H)^{4e-h}
\le(9Z/y^3)^e\le(1044/64^2)^e<(4/5)^e.
$$

For $0\le y\le64$, all seven coordinates $y,x,i,u,R,M,Z$ are nonnegative. They obey

$$
\begin{gathered}
x\ge2i,\quad c\ge i,\quad y\ge c,\quad S\ge16i,\quad S,M\ge4/\ell,
\quad R\ge S,M,\quad R\le112(S+i),\\
Z\ge1,\qquad Z\ge(\ell-1)(R-3i)/4,\qquad Z\le\ell R/4 .
\end{gathered}
$$

The last two inequalities follow from the layer count. There are also the following constraints.

| Regular | Truncated |
|---|---|
| $u=0,\ y\ge12i$ | $u\ge i,\ y\ge10i$ |
| $R+y+i\ge2S$ | $y\ge2u+2x$ |
| $Z\le R-x-3i$ | $Z\le2y-x-2u$ |
| $Z\le y+x+L(x-i)$ | $Z\le y+x+2(x-i)$ |

The middle rows use $N\ge2s-2+b$ and $N\le D+H-1$ or $N\le D+2$ respectively. The final row uses $bd\le N-s,\ d>H_0/(q-1)$, and $N-s\le LH_0$ or $N-s\le2H_0$ respectively.

Split into $M\ge S$ and $M\le S$. Use mode 1 only in the first case. Set

$$
B=R+i/2-2/\ell,\quad A_0=M+i/2-2/\ell,\quad A_1=A_2=S+i/2-2/\ell.
$$

Initially $2/\ell\le B\le7400$, reduced to $B\le192$ when truncated. This follows from $R\ge4/\ell$ and $R\le112(y+x+3i)\le7392$ in the regular case or $R=3y\le192$ otherwise. On an interval $a\le B\le b'$ with $0<a<b'$, a violation of (2) implies the following for every admissible mode $m$ and positive $t_1,t_2,t_3,C$, by (4) and (6).

$$
\begin{aligned}
0<{}&Zg(1+t_2)+g(5/(4t_2))+\mathcal R(A_m,B;C,a,b')\\
&+{\bf1}_{m\ne2}\mathcal T(y,c,t_1)
+{\bf1}_{m=1}\mathcal T(M,S,t_3)
+{\bf1}_{m=2}\mathcal T(R,S,t_3).
\end{aligned}
\tag{9}
$$

These expressions are affine in the seven coordinates.

For an interval $l\le\min(L,1024)\le h'$, use also

$$
l y\le R\le h'y,\quad l c\le M\le h'c,\quad
l(y-c)\le R-M\le h'(y-c).
$$

In the regular case $Z\le y+x+h'(x-i)$ and $Z\le y+x+h'-M-li$, since $L(x-i)=L-M-Li$. **Omit every upper bound relying on $L\le h'$ when $h'=1024$.** Thus arbitrarily large class sizes are covered.

At each terminal interval the certificate supplies a nonnegative integer combination of the elementary inequalities and (9). The checker puts this sum in the form $z_0+\sum_{j=1}^7 z_j X_j$, where $X=(y,x,i,u,R,M,Z)$. Put $R_*=b'+2/\ell,\ Y_*=\min(64,R_*/l)$ and $U_*=0$ if regular or $Y_*/2$ if truncated. Then $0\le X\le W$ coordinatewise for

$$
W=(Y_*,1,1/3,U_*,R_*,R_*,R_*).
$$

The checker verifies $z_0+\sum_{j=1}^7\max(0,z_j)W_j<0$, contradicting nonnegativity. This proves (2) in the remaining cases, so the required design exists.

## 6. Reproduction

Run the adjacent file with Python 3.10 or later.

    python -B verify_rational.py

Each instance of (5) uses an integer $z>0$ and $\Delta=2^{40}$. Set $g(a)=K(z-\Delta)/\Delta$. Starting at $v_0=z$, compute $v_{j+1}=\lfloor v_j^2/\Delta\rfloor$ twelve times. The checker verifies $v_{12}\ge a\Delta$, which suffices since $v_{12}/\Delta\le(z/\Delta)^{4096}$. Integer square roots merely propose $z$.

The [data](rational.json) give 12 trees, for each choice of regular or truncated, $\ell=2,3,4$, and $M\ge S$ or $M\le S$. Tag 1 splits the integer interval for $\min(L,1024)$ at successive integers. Tag 2 splits the interval for $B$ at a shared rational endpoint. Tag 0 gives two lists, one of elementary inequalities with positive multipliers, one of modes with four parameters and positive multipliers. Elementary inequalities are indexed from zero in the checker's `gaps` list. Parameters and split points for $B$ use units of $2^{-16}$. The five intervals for (8) are in the checker itself.

The data were suggested by numerical optimization. Neither the optimizer nor its accuracy is used in verification. The independent [second checker](audit.py) also checks each power directly and reconstructs the affine coefficients from values at the origin and unit vectors. Both scripts use only the standard library.
