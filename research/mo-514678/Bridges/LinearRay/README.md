# Square discriminants with a linear bound on the auxiliary labels

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

Call an integer word **legal** if every consecutive triple $(x,y,z)$ satisfies $y^2-4xz=d^2$ for some integer $d$. This is the condition in [Myungheon Lee's question, MO 514678](https://mathoverflow.net/questions/514678). Deletion below always leaves the order and the actual signs of the retained labels unchanged.

**Finite theorem.** There is an absolute constant $C$ such that for every positive integer $M$ there is a legal word of distinct integers containing $[-M,M]$, with no magnitude above $CM$. Every subset of $[-M,M]\setminus\{0\}$ may be deleted, with the result still legal. The length is at most $612M+1$. The word has the form

```math
-a_l,\ldots,-a_2,-a_1,0,a_1,a_2,\ldots,a_l .
```

In fact the extra magnitudes can all be required to exceed $D M$, for any fixed $D\ge1$, with $C$ then depending on $D$.

**Infinite theorem.** For every $\epsilon>0$ there is a legal ordering $(a_i)_{i\in\mathbb Z}$ of all the integers, with $a_0=0$ and $a_{-i}=-a_i$, and constants $c,C>0$ such that

```math
c|i|\le |a_i|\le C|i|.
```

There is a set of nonzero labels of lower density at least $1-\epsilon$ from which any subset, finite or infinite, may be deleted. In each direction infinitely many terms remain, and the remaining sequence is legal. Density here uses the symmetric intervals $[-n,n]$. On the positive side of the index set, the absolute values form a permutation of the positive integers with the same two growth bounds.

We also obtain a deletable set of density one if the upper growth bound is relaxed by any nondecreasing unbounded factor.

**Scope.** These are paper proofs. The constants for the sizes of the helpers are large. The finite theorem leaves gaps among the larger labels. Lee's original question requires an exact permutation of a prescribed interval and remains open in this work.

## Idea

A short switch carries one optional label. To connect two switches, we use affine linear forms in the label and a common scale. There are finitely many kinds of transition. This last assertion takes some care in the finite problem. Ordering the targets by modular doubling makes it possible.

Every connection admits a choice among many prime numbers. All the additional labels in the connection are multiples of its chosen prime. The other primes that divide them can be controlled by avoiding a short list of coincidences between linear forms. For two connections to collide, one of a small number of primes must be chosen. With that prime and the type of the other connection fixed, an affine equation then determines its possible positions. The local lemma completes the simultaneous selection. This is how the constant $C$ stays independent of the number of switches.

We give all algebraic details below. Related ingredients are the [single-label switches](https://github.com/Valdemar1703/open-math-agents/tree/3e504558e5b56e2016924069fa139ef03baee752/research/mo-514678/Connected/) and the rational-root transition used in [PJMS's Math.SE answer](https://math.stackexchange.com/a/5140834). The cube scaling and shears also give [a separate bridge theorem for nonmultiples of 32](../Bridge.md). Here we work with signed labels directly and impose no divisibility restriction on the magnitudes. No priority claim is intended.

## 1. Targets and the switch

Fix a large integer $R$ to be specified later. In the finite construction take an integer $K>D$, and in the infinite one take $K=1$. Set $B\equiv3\pmod9$ with $B>100KR^2+100$, and increase $B$ as needed for the promised density or size separation. Write the target magnitudes as $w$, in an order specified below, with common parameter $V$. At a position with target $w$ choose $u\in\{1,\ldots,R\}$ and put

```math
b=B w+K h u^2 V,\qquad h\in\{1,2,3,6\}.
```

The number $h$ is fixed by the position. The switch is

```math
2b+4w,\quad b,\quad [-w],\quad -b-w,\quad -2b+2w.                 \tag{1}
```

The bracketed entry is optional. The roots, up to sign, for the three discriminants with it present are $b+4w,2b+w,b-3w$. With it absent the two roots are $3b+4w,3b-w$. Both end pairs stay unchanged. The four mandatory magnitudes are distinct and larger than $w$.

### Finite order

For $M\ge1$ let $V=3^k$ be the least power of three strictly greater than $M$. Then $V\le3M$. We take every $1\le w<V$ as a target. For $i=0,\ldots,k-1$ start at $3^i$ and repeatedly double modulo $V$, using representatives in $[1,V-1]$ until just before the start would repeat. Concatenate these lists in increasing order of $i$.

Each list contains exactly the numbers with 3-adic valuation $i$. Indeed the order of 2 modulo $3^j$ is $2\cdot3^{j-1}$ for $j\ge1$. The order begins at 2 and triples at each step, since cubing $1+3^m z$ with $3\nmid z$ and $m\ge1$ increases the valuation of its difference from 1 by exactly one. Apply this starting with $4=1+3$. There are $2\cdot3^{j-1}$ units modulo $3^j$.

Within a list the next target is $w'=2w$ or $2w-V$. The last entry of a list is $(V+3^i)/2$, so the transition to the first entry of the next list is $w'=6w-3V$. The only transition types are therefore

```math
w'=a w+j V,\qquad (a,j)\in\{(2,0),(2,-1),(6,-3)\}.             \tag{2}
```

For each type we use the whole compact interval $0\le w/V\le1$, $0\le w'/V\le1$ where it makes sense, including the endpoints.

### Infinite order

Use $V=1$ and $w=1,2,3,\ldots$ in order. The single transition type is $(a,j)=(1,1)$. For uniform comparisons of homogeneous linear forms we normalize by $w$, so the compact interval here is $0\le V/w\le1$. In particular the direction at infinity is included.

### Determinants and injectivity

Begin with $h=1$ and put $h'$ equal to the squarefree part of $a h$ at every transition. This gives only $1,2,3,6$ and makes $a h'/h$ a rational square.

For a fixed role among the four mandatory switch labels, its absolute value determines the position and $u$ uniquely. After dividing a possible common factor of 2, the expression is

```math
(B+z)w+K h u^2 V,\qquad z\in\{-1,0,1,2\}.
```

Here $\gcd(B+z,V)\le3$. Equality of two values forces the difference of the two numbers $K h u^2$ to be divisible by $(B+z)/\gcd(B+z,V)>6KR^2$. The difference is therefore zero, giving the same $w$ and then the same $u$. This leaves only collisions between different roles to control.

Write the last two entries of (1) as $(x,y)$, and the first pair of the next switch, with choice $v$, as $(X,Y)$. Regard them as homogeneous linear forms in $(w,V)$. Taking the coefficients of $w,V$ as columns, the two determinants are

```math
\det(x,y)=4K h u^2,\qquad \det(X,Y)=4a K h' v^2.
```

Thus their ratio is a positive rational square. All four forms have nonzero $w$ coefficient and are bounded away from zero in the specified normalization. The absolute values within either pair are uniformly separated, since $b>3w$ and $b'>3w'$ on these intervals, including at the endpoints. This is the input needed for our connections.

## 2. Connecting two pairs of forms

A **template** specifies $(a,j,h,h',u,v)$. There are finitely many, independent of $V$ and the number of targets. Call two nonzero forms of the same direction if they are rational multiples of one another. We will compare directions across templates for the same $(a,j,h,h')$.

For each template we construct a word starting with $x,y$ and ending with $X,Y$. It uses exactly $H=97$ additional entries. Each added entry is a homogeneous integral linear form in $w,V$ whose coefficients may depend on an extra positive integer $\lambda$. The coefficients are integer polynomials in $\lambda$, divisible by $\lambda$. We will arrange the following properties.

* At $\lambda=1$ all added forms have nonzero $w$ coefficient. For each fixed $(a,j,h,h')$, any one direction occurs among the added forms for at most $4R+1$ choices of $(u,v)$.
* For every sufficiently large $\lambda$, all added forms have nonzero $w$ coefficient and are pairwise distinct in magnitude on the whole compact interval. The normalized magnitudes are as large as desired, uniformly on the interval. The normalization is division by $V$ in the finite problem and by $w$ in the infinite problem.
* All signed discriminants in the word are squares of integers when the arguments $w,V,\lambda$ are integers in the stated ranges.

### Rational moves

One move, on column vectors, is

```math
F(t)=\begin{pmatrix}0&1\\-t^2&t\end{pmatrix},
  \qquad (f,g)\longmapsto (g,tg-t^2f),\qquad t\in\mathbb Q^\times.
```

It gives the discriminant $(g-2tf)^2$. Every consecutive pair stays linearly independent. We first make 24 moves over the rationals, ending at $\Lambda^3(X,Y)$ for a nonzero rational $\Lambda$. We require nonzero $w$ coefficient for every form and nonvanishing throughout the compact interval. Within each consecutive triple the three magnitudes must be distinct throughout that interval.

The following operations, up to a common nonzero rational cube, each take six moves:

```math
U(p,\beta):(f,g)\mapsto(p^2f+\beta g,g),\qquad
  L(p,\beta):(f,g)\mapsto(f,p^2g+\beta f) .                     \tag{3}
```

Here $p\ne0$, and we may choose $p<0$. Input and output pairs are required to have the separation and nonvanishing properties above. All additional directions introduced in the six moves, other than the input and output directions, can be chosen to avoid any given finite list. We include the direction of $V$ in the list to ensure nonzero $w$ coefficients.

Indeed, three moves with parameters $ks,s,s$ have output $-s^3(k^2 f+(1-k)g/s,g)$. In the order $s,s,ks$ they give $-s^3(f,k^2g+k(1-k)s f)$. Both follow by multiplication. Use two such blocks with $k=3$ then $q=p/3<0$, and respective parameters $s,t$ in place of $s$.

For $U$, put $F_*=p^2 f+\beta g$ and choose

```math
t=\frac{1-q}{\beta+2q^2/s}.
```

After dividing out $-s^3$, the first output pair is $(9f-2g/s,g)$. The second block then gives $(F_*,g)$ after its own common factor is removed. In the first block the three appended entries are

```math
3sg-9s^2 f,\quad 2s^2g-9s^3f,\quad -s^3g .
```

In the second, omitting the previous common cube, they are

```math
t(g-t F_*),\quad -t^3 F_*,\quad -t^3 g.
```

As $s$ tends to zero through positive rationals, $t$ tends to zero proportionally to $s$. In the first block the three new magnitudes have orders $s,s^2,s^3$. In the second the two input magnitudes have orders $s^{-1},1$, and the outputs have orders $s,s^3,s^3$. The last two are distinct by the separation of $F_*,g$. All these estimates are uniform by nonvanishing on the compact interval. Each new direction other than those of the given pairs varies nontrivially with $s$, as is seen in the formulas. Thus only finitely many parameter values need be avoided for the prescribed directions.

For $L$, put $G_*=p^2g+\beta f$, and take

```math
t=\frac{\beta+6q^2s}{q(1-q)} .
```

The intermediate pair after the first factor is removed is $(f,9g-6sf)$. The three appended entries in each of the two blocks, again omitting the common factor from the first when writing the second, are respectively

```math
s(g-sf),\quad -s^3 f,\quad -s^3(9g-6sf),
```

```math
\frac{t}{q^2}(G_*-qt f),\quad -t^3 f,\quad -t^3 G_*.
```

Take $s$ large. The first three magnitudes have orders $s^2,s^3,s^4$. The second input pair has orders $1,s$, and the next three entries have orders $s^2,s^3,s^3$, with the last two separated. Again the new directions vary nontrivially. This proves (3), including all within-triple conditions.

### Four operations suffice

Write $X=A x+E y$ and let $\rho^2=\det(X,Y)/\det(x,y)$ with $\rho>0$. Choose a small positive rational $c$ with $c^2\ne A$ and a large positive rational $r$. Put

```math
x_1=x+r y,\qquad l=E-Ar,\qquad
  y_1=y+\frac{A-c^2}{l}x_1=\frac{X-c^2x_1}{l}.
```

We take $l\ne0$. Then $X=c^2x_1+l y_1$, and there is a rational $m$ such that $Y=(\rho/c)^2 y_1+m X$, by the determinants. Thus four operations of (3) take the pairs through

```math
(x,y),\quad(x_1,y),\quad(x_1,y_1),\quad(X,y_1),\quad(X,Y).
```

The order of choices ensures that each pair is separated. If $A\ne0$, as $r$ tends to infinity the form $y_1$ tends uniformly to $(c^2/A)y$. Choose $c$ so small that the magnitude of this limit is less than half that of $X$ everywhere. If $A=0$, then $E\ne0$ and $y_1=y-(c^2/E)x_1$. Take $c^2/|E|<1/2$. For large $r$, $|y_1|$ tends uniformly to infinity but is strictly smaller than $|x_1|$. In both cases all required inequalities follow. Both new directions vary nontrivially with $r$, for $y_1$ because $X-c^2x$ is independent of $y$. They too can avoid a finite list.

This gives the 24 moves. When constructing the templates successively, exclude all endpoint directions of all templates from new choices, and all non-endpoint directions previously introduced in other templates. Reappearance of an input or output direction within one template is harmless. Apart from the original endpoint directions, no direction now needs to occur in two different templates.

## 3. Separating the labels and recording the prime

Write the rational word as $z_0,\ldots,z_{m+1}$ with $m=24$. Use the actual starting and ending pairs as the outside pieces, with respective factors $\alpha_0=1$, $\alpha_{m+1}=1/\Lambda$. Between them use the $m$ triples, with a separate factor $\alpha_i=k_i\lambda$ on the triple $(z_{i-1},z_i,z_{i+1})$. A factor $\alpha$ means multiplying entries by $\alpha^3$. Take the $k_i$ to be sufficiently divisible positive integers to clear every denominator on their triples.

At the overlap of two consecutive pieces, with common raw pair $(f,g)=(z_i,z_{i+1})$ and factors $\alpha,\gamma$, insert one joining entry

```math
-\alpha\gamma(\gamma f+\alpha g).                           \tag{4}
```

Indeed $F(t)^3=-t^3 I$. Three moves with $t=-\gamma/\alpha$ take $(\alpha^3 f,\alpha^3g)$ to $(\gamma^3 f,\gamma^3g)$, with (4) as the intermediate label. This verifies all turns across each join. The $3m$ triple entries and $m+1$ joining entries give $H=4m+1=97$ added labels.

The two terms of (4) have integer coefficients even before addition. For a rational coefficient $e$ of one of the common forms, $(\alpha^2\gamma e)^3=(\alpha^3e)^2(\gamma^3e)$ is an integer at $\lambda=1$, hence so is $\alpha^2\gamma e$. The other mixed product is similar. Restoring $\lambda$ makes each term a monomial of positive degree in $\lambda$ with integer coefficients. Every rational square root of an integer is integral. Thus the rational moves verify actual integer discriminant squares.

Choose $k_1,\ldots,k_m$ in order, each sufficiently large compared with everything fixed so far. At $\lambda=1$ the incoming join for triple $i$ grows quadratically with $k_i$ with nowhere vanishing leading coefficient. All three of its entries grow cubically and are separated within the triple. Hence the join can dominate all earlier magnitudes, and the triple can dominate the join, uniformly on the compact interval. At the final triple there is also an outgoing join of degree two. Choose $k_{m-1}$ large enough that

```math
|k_{m-1}z_{m-1}|>2|\alpha_{m+1}z_{m+1}|
```

throughout the interval. This separates the leading magnitudes of the two joins in $k_m$. Both can again be made greater than every earlier magnitude. Each incoming join has a nonconstant direction as $k_i$ varies, by independence at the overlap. So does the last outgoing join as $k_m$ varies. We avoid the direction of $V$, all template endpoints, and all directions already used by other templates. The finitely many exclusions are compatible with divisibility and arbitrarily large choices.

When $\lambda$ increases, all interiors, including joins strictly between triples, scale exactly by $\lambda^3$. The two outside joins have degree two in $\lambda$. Their leading magnitudes are $k_1^2 |z_0|$ and $k_m^2|\alpha_{m+1} z_{m+1}|$. The final choice of $k_m$ can make the latter more than twice the former throughout the compact interval. Their leading forms have nonzero $w$ coefficient. This proves the claimed properties for sufficiently large $\lambda$.

For the direction count at $\lambda=1$, fix $(a,j,h,h')$. For any one of the first two endpoint roles, its direction determines $u$ since its ratio of coefficients is a fixed positive multiple of $u^2$. For the final two roles it determines $v$, by the invertible substitution $w'=aw+jV$. Each role therefore accounts for at most $R$ templates in any one direction. All other directions belong to at most one template each. This proves the bound $4R+1$.

### A finite menu of scales

Choose a prime $P>\max(6K,2R,3)$, and choose a set $\mathcal P$ of $R$ other primes larger than $P$. They can be taken so large that at $\lambda=1$ every added form has nonzero $w$ coefficient modulo each $q\in\mathcal P$, and distinct rational directions remain distinct modulo $q$. There are only finitely many nonzero coefficients and determinants to preserve.

For each $p\in\mathcal P$ take a positive integer $\lambda_p$ with

```math
\lambda_p\equiv0\pmod{pP},\qquad
    \lambda_p\equiv1\pmod q\quad(q\in\mathcal P,\ q\ne p).
```

The Chinese remainder theorem allows each to be arbitrarily large. Choose them so the separation properties hold and each added label has magnitude above $K V$ in the finite problem and above $B w$ in the infinite one. All magnitudes, including the switch helpers, are also bounded above by a finite constant times $V$ or $w$, respectively, by compactness and finiteness of the choices.

At a fixed transition position and for fixed $q\in\mathcal P$, at most $4R+1$ choices of $(u,v)$ have **any** added label divisible by $q$ when evaluated at $\lambda=1$. Indeed $V$ is a unit modulo $q$, so all such forms have the same direction modulo $q$. Call a choice of $(u,v)$ crowded at this position if more than $\sqrt R$ primes in $\mathcal P$ have this property. With independent uniform choices,

```math
\Pr(\text{crowded})\le\frac{R(4R+1)}{R^2\sqrt R}\le\frac5{\sqrt R}.
```

This is Markov's inequality. For an uncrowded choice, after using $\lambda_p$ the union of prime divisors from $\mathcal P$ across all $H$ added labels has size at most $1+\sqrt R$. The selected $p$ may have entered the union, and membership of every other prime is unchanged. Every added label is divisible by both $p$ and $P$.

## 4. Simultaneous choices

Take $R=10^{16}$ for definiteness. The scale of this constant reflects the existence argument. We make no efficiency claim. At every switch position $i$ independently choose $u_i$ uniformly from $1,\ldots,R$. At every transition $i$ from position $i$ to $i+1$ independently choose $p_i$ uniformly from $\mathcal P$. The connection uses $(u,v)=(u_i,u_{i+1})$ and $\lambda_{p_i}$. Its added labels exclude the two outside pairs. In assembling the word we therefore write the switch, the $H$ added entries, the next switch, and so on. Only mandatory magnitudes are under consideration for now.

We forbid four kinds of event.

1. Some mandatory label of switch $i$ is divisible by $P$. The probability is at most $4/R$. In each role there is at most one possible $u_i$, since $P$ is prime to $K h V$, and squares of $1,\ldots,R$ are distinct modulo $P$.
2. Switches $i$ and $j$, $i\ne j$, have a common mandatory magnitude. For fixed $i$, the **sum** of these probabilities over $j\ne i$ is at most $16/R$. Condition on $u_i$. For each of its four magnitudes and each of the four other roles, there is at most one pair $(j,u_j)$ giving a match, by the injectivity in Section 1.
3. Transition $i$ is crowded. Its probability is at most $5/\sqrt R$.
4. Two uncrowded transitions $i,j$ have a common added magnitude. For fixed $i$, the sum of these probabilities over $j\ne i$ is bounded by

```math
(2+2T H^2)(1+\sqrt R)/R,\qquad T=12.                              \tag{5}
```

To see (5), condition on all three choices at transition $i$. If it is crowded the event cannot occur. Otherwise at most $1+\sqrt R$ primes can serve as $p_j$ for a match to be possible. For the at most two adjacent transitions this observation suffices, since $p_j$ remains independent even though a switch is shared. For the other transitions, fix a candidate prime and a candidate pair of switch choices for $j$. For any one of the $H^2$ pairs of slots, the equation for the other target is equality up to sign with an affine function with nonzero slope. **Within any one transition type** this gives at most two possible positions $j$, since targets do not repeat. There are at most $T=12$ types from (2) with the four possible values of $h$ in the finite problem and only one in the infinite problem. There are at most $(1+\sqrt R) R^2\cdot 2T H^2$ possible matches with their candidate positions and choices specified, each having conditional probability $R^{-3}$, in addition to the adjacent transitions.

Once the forbidden events are excluded, all mandatory magnitudes are distinct. Switches and added labels cannot meet by their divisibility at $P$.

### Applying the local lemma

Each event depends on at most six independent variables. The sum of the probabilities of the events involving any one variable is at most

```math
\frac{20}R+\frac{10}{\sqrt R}
        +2(2+2T H^2)\frac{1+\sqrt R}{R}<\frac1{24},                \tag{6}
```

since a switch is used in at most two connections. Join two events when they share a variable. With $x_E=2\Pr(E)$, the sum of $x_F$ over the neighbors of $E$ is below $1/2$, so

```math
\Pr(E)\le x_E\prod_{F\sim E}(1-x_F).
```

For completeness, in a finite family this implies positive probability of avoiding all events. By induction on the size of a conditioning set of other events, the conditional probability of $E$ given their avoidance is at most $x_E$. First condition on avoiding the non-neighbors, which leaves $\Pr(E)$ unchanged. Avoiding the remaining neighbors costs a denominator of at least the product of their $1-x_F$ by successive conditioning and the induction hypothesis. The same induction keeps all denominators positive, and multiplying the avoidance probabilities proves the assertion. This is the variable form of the Lovász local lemma.

For the infinite sequence apply this reasoning to each finite initial segment. Each variable has a finite set of choices and every bad event uses finitely many variables. Taking a subsequence stabilizing successively on each initial segment gives a full choice avoiding all the events.

## 5. Completing the words

In the finite case all mandatory magnitudes exceed $K V$ and are at most $C_0V$, with $C_0$ independent of $M$. Insert precisely the targets $-w$ with $w\le M$. We can also omit any of those individually. All resulting words have legal signed discriminants. The length on this side is at most $(4+1+97)(V-1)$.

In the infinite case every mandatory magnitude of the block at $w$ is at least $B w$ and at most $C_0 w$, counting the outgoing connection as part of the block. Insert $-w$ exactly when magnitude $w$ is absent from the entire mandatory set. This uses every positive magnitude once. A block has 101 or 102 entries. Hence its indices are between $w$ and $102w$, and every magnitude is between $w$ and $C_0w$. At most $101n/B$ mandatory magnitudes are at most $n$. Choose $B>101/\epsilon$. Every subset of inserted entries can be removed, because both end pairs of each switch stay fixed.

In both problems reflect this half-word through zero and negate its labels to form the other half. The reflected triples pass by reversal and negation. The central discriminant is $4a_1^2$, and the neighbors of the center have an outer entry equal to zero. The two halves can make their deletions independently. This gives the asserted signed orderings and, since $V\le3M$, the finite bounds.

## 6. Density one with arbitrarily slow additional growth

Let $g:\mathbb N\to[1,\infty)$ be any nondecreasing unbounded function. In the infinite theorem one can replace the linear upper bound by $C |i| g(|i|)$ and obtain a deletable set of density **one**. The linear lower bound still holds.

Choose an increasing unbounded sequence $B_1,B_2,\ldots$ satisfying the earlier size and congruence conditions. Use each on a consecutive stretch of targets. The transition types now appear chronologically as

```math
(B_1,B_1),\ (B_1,B_2),\ (B_2,B_2),\ (B_2,B_3),\ldots .
```

The two determinants in Section 1 are independent of these constants, so the template argument applies to each type separately. The switch injectivity for a fixed role holds globally, since increasing $B$ makes the bands of values for successive $w$ even farther apart. The same $P$ works throughout.

Prepare the finite menus in chronological order, separately for each type. Choose its added magnitudes between $L_jw$ and $C_jw$, with $L_j>C_{j-1}+1$ and $L_j$ larger than both constants of type $j$. Increase $C_j$ to cover the mandatory switch at its start too. No added label from one type can now meet an added label from a different type, since $w$ increases. We need the probability estimate (5) only within each type, with $T=1$. The argument in (6) and the finite initial segment argument still apply.

Schedule each jump to $B_{k+1}$ so late that at the target just before the jump, $g(w)$ already exceeds the constants $C_j$ for the crossing transition and the next constant stretch. This can be done in order, leaving at least two positions in each stretch. A single overall factor covers the finite initial stretch. Every mandatory magnitude divided by its target tends to infinity, and the number of mandatory entries per block is bounded. For any $A>0$, all but finitely many blocks use mandatory magnitudes above $Aw$, so their upper density is at most $101/A$. Letting $A$ increase proves the density-one claim. Completion and reflection are unchanged.

## Checks

The optional [symbolic check](identities.py) uses Python with SymPy. Run `python -B identities.py`. It checks the switch, the determinant identities, both three-step matrix products, the splitting formulas, the shear factorization and the joining step. It also checks the target traversal for each $V=3^k$ through $k=11$. These computations are diagnostics. The argument is uniform and does not rely on an enumeration or on running a solver at $R=10^{16}$.
