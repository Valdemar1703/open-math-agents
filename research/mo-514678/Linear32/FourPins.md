# Making every low entry except the four pins optional

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

This strengthens [PinnedLinear32.md](PinnedLinear32.md), using its notation and the local and real transfer arguments in [the local extension](README.md) and [Linear](https://github.com/Valdemar1703/open-math-agents/tree/21f1fc97fb1f458864aed9fd366ec09a063daa05/research/mo-514678/Bridges/LinearRay/).

**Theorem.** For any fixed $D\ge1$ there is $C_D$ such that for every $M\ge78$ one signed legal word begins with $(8,4)$, ends with $(25,78)$ and has distinct positive magnitudes, none divisible by 32. It includes all such magnitudes through $M$, all other magnitudes lie in $(DM,C_D M]$, and **every low entry except the four pins can be deleted independently**. The length is at most $34460M$. Legality means that $y^2-4xz$ is a square on each consecutive triple.

## Two large entries next to each pin pair

Let $V=5^k$ be the least power of five greater than $M$. Thus $V\le 5M$. Write $f=1$ for even $k$, $f=5$ for odd $k$, and $t=5^{\lceil k/2\rceil}$, so that $fV=t^2$. Choose positive $q_L,q_R$ satisfying

```math
q_L t\equiv12\bmod2048,\qquad q_R t\equiv337\bmod9984.
```

These congruences are soluble since $t$ is a power of five. We need only finitely many choices of $q_L,q_R$ independent of $M$, one pair per residue of $t$ modulo the least common multiple of the two moduli. Take them large enough that $q_L^2/32>D+10$ and $q_R^2/312>q_L^2/32+10$. Put

```math
c_L=(16-fq_L^2V)/32,\quad d_L=c_L-4,\qquad
c_R=(625-fq_R^2V)/312,\quad d_R=c_R-25.
```

Start with $8,4,c_L,d_L$ and end with $d_R,c_R,25,78$. The two outside discriminants are $(q_Lt)^2,(q_Rt)^2$. The next steps viewed from either end are $F(1)$. The four large entries are integral and congruent respectively to $-4,-8,-362,-387\bmod32$ in the order $c_L,d_L,c_R,d_R$. Indeed the moduli for the two squares are multiples of $32\cdot32$ and $312\cdot32$, respectively. By the slope inequalities the four distinct magnitudes all exceed $DV$ for $M\ge78$. Fix an odd square $K$ so they also stay below $KV$ over the whole finite menu.

In the basis $(1,V)$ the coefficient determinants are

```math
\det(c_L,d_L)=-fq_L^2/8,\qquad \det(d_R,c_R)=25fq_R^2/312.
```

Their signed square classes are $-2f,78f$. This dictates the orientation of the two ends of the sweep.

## Sweep

For $0\le i<k$, list $i$ consists of doubling modulo $V$ starting from $5^i$, ending at $(V+5^i)/2$. The list consists of all numbers of 5-adic valuation $i$ in $[1,V)$. Indeed 2 has order four modulo 5 and $2^4-1$ has valuation one at 5. The binomial expansion of $(1+5^m u)^5$ for $5\nmid u$ raises the valuation of the difference from 1 by exactly one, proving the order assertion at each power.

First traverse lists $0,\ldots,k-1$ with every target reflected by $w\mapsto V-w$, preserving list order. Next traverse lists $k-1,\ldots,0$ without reflection. Use two disjoint switch menus as in PinnedLinear32. Include optional entries only on the first pass, for precisely those magnitudes below or equal to $M$ that avoid multiples of 32 and are not the four pins.

Inside each list the next target is $2w$ or $2w-V$. Between successive reflected lists it is $10w-4V$, and between successive unreflected lists it is $(2w-V)/5$. Use the squarefree multiplier rule of Linear, so that for slope $a$ the ratio $ah'/h$ is a square. Start with $h=2f$ on the first pass. Set $h=39f$ at the final position of the second pass and work backwards on that pass. All $h$ lie in
$\{1,2,5,10,39,78,195,390\}$.

At the central join the targets are $2V/5$ and $V/5$. For any two required multipliers $h,h'$ choose

```math
a=(h/h')\cdot 4^{\nu_2(h')>\nu_2(h)},\qquad
w'=aw+(1-2a)V/5,
```

where the exponent is the indicator of the comparison. Thus $ah'/h$ is a square and $\nu_2(a)$ is zero or one. Denominators in the target coefficients are odd. For integrality use a basis of the lattice where $w'$ is integral. Explicitly if $a=A/B_0$ in lowest terms, $B_0$ odd, the central positions are in the lattice
$(w,V)=(2Q+B_0 n,5Q)$ for integral $n,Q$. This change has odd determinant. Its only possible prime factors are 3, 5 and 13, which are excluded from all prime menus. For the other descending transitions use $(w,V)=(5W,5Q)$ as in PinnedLinear32. All real intervals for the new transitions can be taken compact with both normalized targets between 0 and 1, using the singleton at the centre.

The constants in the switch tests still apply because only the odd unit of $h$ and its valuation zero or one enter those tests. Choose $B$ congruent to 1 modulo 8 and 2 modulo 5, with $B>1000K(64R)^2+100$, and $P>\max(390K,128R)$. Then $B+z$ for $z=-1,0,1,2$ is prime to $V$, so each role is injective exactly as before. There are at most $5\cdot8^2\cdot4\cdot2^{10000}$ transition types including the central join and both pass flags. The same numerical local lemma inequality with this enlarged type count is still below $1/24$ for $R=2^{30000}$. The determinant valuations in Linear32 are unchanged in their bounds. Thus we get a legal sweep with distinct mandatory magnitudes in $(KV,C_0V]$ avoiding all multiples of 32.

## Connecting to the four large entries

The first target is $V-1$ with $h=2f$, and the final one is $(V+1)/2$ with $h=39f$. In the basis $(1,V)$, the initial pair of the sweep has determinant $-8fKu^2$, and the final pair has determinant $78fKu^2$ with the respective menu choices $u$. These match the two square classes of the exterior pairs.

For each of the finitely many endpoint choices use the matrix transfer of Linear32 from $(c_L,d_L)$ to the initial pair and from the final pair to $(d_R,c_R)$. These extra transfers are chosen **after** the sweep. They need no prime tags. Choose all new labels in the first transfer larger in magnitude than $C_0V$, and those of the second larger than a uniform bound for the first, by the freely large triple scales in Linear. Uniformity here uses the following details.

* In the real calculation use normalized coordinates $(1/V,1)$ on a sufficiently small compact interval about $1/V=0$. All endpoint forms are nonzero there, since their coefficients of $V$ are nonzero. Pairs are independent as forms by the determinants. Each successively chosen real parameter can avoid any finite list of directions as before. For exterior forms to avoid coincident directions with the corresponding switch forms, increase $B$ if necessary, with $K$ and the menus fixed. As $B$ grows the switch directions approach those of $V-1$ or $(1+V)/2$, whereas neither exterior pair contains a form of either direction. A uniform interval suffices by finiteness.
* There is one necessary qualification at the limiting real point 0. The exterior forms $c,d$ there have equal magnitudes. Insist on at least one preparation step from each exterior pair. If zero local steps would have been used for the reversed right pair, take $F(1)^3=-I$ locally instead, with valuation sequence $1,0,0,1,0$. This stays within the four-step allowance. At the real place all these steps have freely chosen, large parameters. After the first step separation is uniform even at 0. In the first or last scaled triple containing both exterior forms, the two magnitudes are distinct at every actual specialization by their fixed difference 4 or 25 before scaling, since they have the same sign. The hierarchy between different triples and joins requires only nonvanishing and boundedness, both uniform up to 0.
* At 2 fix a positive integer $V_0$ representing the residue of $V$ modulo $39\cdot2^{10000}$ and evaluate at $(1,V_0)$. There are finitely many such representatives. The exterior valuations are $2,3$ on the left and $0,1$ on the right in word order. The initial switch has odd $u$ since $V-1\equiv0\bmod4$, and the final one also has odd $u$ since $h=39f$ is odd. The determinant valuations on the two transfers are respectively $(1,3)$ and $(1,-3)$, so the root bounds hold. For the left transfer the source coefficients have valuation at least $-1$ and the target coefficients are integral. For the right transfer the source coefficients are integral since the final two entries of the switch are $-b-w,-2b+2w$ and $B$ is odd. The target coefficients have valuation at least $-3$. Hence both transfer matrices have entries of valuation at least $-4$, by the inverse formula. The raw coefficient lower bound can be decreased from $-6880$ to $-6883$ without affecting the precision or lattice estimates.
* On the realization lattice take the first coordinate $m$ in place of 1, imposing $V\equiv V_0 m\bmod 39\cdot2^{10000}$. This includes every actual $(1,V)$ and makes the exterior forms integral coefficientwise in the resulting lattice basis. The basis $(1,V_0),(0,39\cdot2^{10000})$ gives the same precision argument as in the local extension. The odd denominators for all other forms are handled by the odd parts of the triple scales as in Linear32. This proves integrality, distinctness and the stated linear bounds on both transfers.

There are $s=2(V-1)$ switches, $s-1$ internal transfers and two extra transfers. Including eight entries in the outside pieces gives

```math
5s+3441(s+1)+8=6892V-3443<34460M
```

as an upper bound for the length. The unused targets at the switch positions carry no optional entry. Each remaining low label except the four pins is placed in its own switch and stays independently deletable. All extra magnitudes exceed $DM$. A constant $C_D$ bounds them by $C_D M$, by finiteness of the choices and $V\le5M$. For the bounded initial range where the real boundary intervals have not yet been reached, use the bounded initial construction of PinnedLinear32 with only four mandatory low labels. Its length is at most $86M+85$, and enlarging $C_D$ suffices.

The excess labels above $DM$ remain outside the finite target in [R1.H1.R2.H2](https://lefttosolve.com/p/mo-514678.R1.H1.R2.H2). This is a mathematical argument and has not been formalized in Lean. The accompanying [finite checks](pinchecks.py) illustrate the endpoint arithmetic, the sweep and the correction matrices.
