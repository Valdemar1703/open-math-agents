# Keeping all mandatory magnitudes away from multiples of 32

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Main application.** The [four-pin theorem](FourPins.md) gives a signed legal path beginning with $8,4$ and ending with $25,78$. It covers every positive integer through $M$ outside the multiples of 32. Every covered low magnitude except the four pins is independently deletable. The length is at most $34460M$. Extra labels are necessary in this construction and lie above $DM$ for any fixed $D\ge1$, with an upper bound $C_D M$. The [shorter variant](PinnedLinear32.md) has length at most $13784M$ and up to two additional mandatory low entries. Both are partial results on [MO 514678](https://mathoverflow.net/questions/514678).

This appendix is an extension of the separate paper [Square discriminants with a linear bound on the auxiliary labels](https://github.com/Valdemar1703/open-math-agents/tree/21f1fc97fb1f458864aed9fd366ec09a063daa05/research/mo-514678/Bridges/LinearRay/), referred to here as **Linear**. Its section numbers, switch, ordering, real-parameter construction and probabilistic argument are used below. The local construction also uses [Bridge.md](https://github.com/Valdemar1703/open-math-agents/blob/21f1fc97fb1f458864aed9fd366ec09a063daa05/research/mo-514678/Bridges/Bridge.md). This is a paper argument. The finite checks in [local32.py](local32.py) verify some of its arithmetic.

Let $S$ denote the positive integers not divisible by 32. As in Linear, keep the actual signs in the discriminants $y^2-4xz$.

**Proposition.** The finite and infinite constructions of [Linear](https://github.com/Valdemar1703/open-math-agents/tree/21f1fc97fb1f458864aed9fd366ec09a063daa05/research/mo-514678/Bridges/LinearRay/) can additionally require all mandatory nonzero magnitudes to lie in $S$. The finite length bound becomes $20676M+1$. The upper linear factor in the sizes is still absolute for fixed separation factor $D$. In particular, if one omits every optional entry with magnitude a multiple of 32, the finite half-word has distinct magnitudes in $S$, contains every member of $S$ through $M$, and its other magnitudes lie between $DM$ and $CM$. Every low entry can independently be deleted. In the infinite construction omitting such entries gives a one-sided permutation in magnitude of $S$. The density conclusions for deletable magnitudes then use relative density within $S$.

This first construction uses switch endpoints. The subsequent two notes add the fixed pairs. Covering only the prescribed interval remains open.

## 1. Switch choices

Write $\nu=\nu_2$. A rational unit means a rational of valuation zero. Take $K$ odd, $R=2^{30000}$, and choose $B$ congruent to 1 modulo 8 and 3 modulo 9 with $B>100K(32R)^2+100$. Allow further increases in $B$ in this progression. At each position take

```math
u=u_0+32i,\qquad 0\le i<R,\qquad 1\le u_0\le31.
```

Put $r=w/V$ in the 2-adic sense. The denominator is odd. Choose $u_0$ according to $r\bmod32$ and $h$, so $u$ is odd except that $\nu(u)=1$ when $h$ is even and $\nu(r)=1$. All four helper forms divided by $V$ should have valuations in $[0,4]$, and neither of the two pairs may have both valuations 4.

Here is a direct check, with $b=Br+Kh u_0^2$ in normalized coordinates. The four magnitudes to test up to sign are $2(b+2r),b,b+r,2(b-r)$.

* If $h$ is odd and $r$ even, $b$ is odd. If $h,r$ are odd, $b$ is even and the last two tests are automatic. The four odd squares modulo 32 give four values of $b$, of which at most one is 0 modulo 32 and at most two have $b+2r=0$ modulo 16. The first pair cannot have both valuations 4 because $2r$ has valuation one.
* If $h$ is even and $r$ odd, $b$ is odd and $b-r$ has valuation one. The two possible residues of $Kh u_0^2$ differing by 16 allow $b+r$ to avoid zero modulo 32.
* If $h$ is even and $\nu(r)\ge2$, including $r=0$, all of $b,b+r,b-r,b+2r$ have valuation one. If $\nu(r)=1$, take $u_0=2$. Then $b,b+r,b-r,b+2r$ have valuations $1,2,3,1$ respectively.

The switch role injectivity proof of Linear holds, using $u\le32R$. Use a common auxiliary prime $P>\max(6K,64R,3)$, so squares of all these positive choices are distinct modulo $P$.

## 2. Two local bases for one matrix identity

For a fixed transition, write the starting and target pairs of homogeneous forms as $(x,y)$ and $(X,Y)$. There is an invertible rational matrix $T$ taking the first to the second. Its determinant is a square. Both coefficient determinants have valuation at most 5 on the input side and 6 on the target side, by the formulas in Linear and the choices of $h,u$. In fact $2+\nu(h)+2\nu(u)\le5$ and the same expression for the target gains at most one from $\nu(a)$, where $w'=aw+jV$. The coefficient entries are integers. Thus all entries of $T$ have valuation at least $-5$, interpreting zero as infinite. Its determinant square root has valuation of absolute value at most 2.

Split the templates further according to $w/V$ modulo $2^{10000}$. Before the real construction, fix the representative $r\in[0,2^{10000})$ and evaluate the endpoints at $(w,V)=(r,1)$. Their magnitudes need not be distinct in this local calculation, but they are nonzero and satisfy the valuation conditions.

We first produce rational parameter values valid at this representative. The aim is to express $T$ up to a common scalar cube by matrices

```math
F(t)=\begin{pmatrix}0&1\\-t^2&t\end{pmatrix}
```

so each consecutive triple, scaled by a suitable power of $2^3$, has valuations in $[0,4]$. The scaling may differ from one triple to the next. We also retain room to perturb these rational parameters and solve the same matrix identity at the real place. Distinctness and separation in the real construction will be ensured there.

### Preparing the endpoint pairs

Use the valuation tables of Bridge to move the input pair to valuations $(0,1)$, in at most four steps. Call the resulting matrix $A$. At the target do the same procedure backwards, moving the reversed pair to valuations $(1,0)$. In forward orientation this gives a matrix $D$ taking the target to a prepared pair of valuations $(0,1)$. Concretely, reverse the row order, apply at most four moves, and reverse again. Undoing this preparation in forward order uses $F(1/t)$ for the backward parameters taken in reverse, since $J F(t)^{-1}J=F(1/t)$ for the swap $J$.

The two prepared numerical pairs can be mapped to one another up to a unit cube by the four three-step blocks of Bridge. Write $C$ for that matrix and $\lambda_0$ for the unit whose cube scales the target. All twelve parameters are units. The construction of these blocks works for any numerical inputs of valuations $(0,1)$. It does not require distinctness between the two prescribed pairs. For local purposes one may ignore the tests for equal magnitudes.

The required correction

```math
G=\lambda_0^3 D T A^{-1} C^{-1}
```

fixes the prepared numerical target pair, written $(x_0,y_0)$ with valuations $(0,1)$. We next give a uniform factorization of $G$.

### Matrices fixing a numerical pair

On an arbitrary pair $(f,g)$ use normalized coordinates

```math
\delta=f/x_0-g/y_0,\qquad \zeta=g/y_0.
```

The prepared pair is $(0,1)$ in these coordinates. Define transformations

```math
U_k=\begin{pmatrix}k^2&0\\0&1\end{pmatrix},\qquad
L_k=\begin{pmatrix}k^2&0\\1-k^2&1\end{pmatrix},\qquad
H_z=\begin{pmatrix}1&0\\z&1\end{pmatrix}.
```

In the original coordinates $U_k$ changes $f$ to $k^2 f+(1-k^2)x_0g/y_0$, keeping $g$ fixed. Similarly $L_k$ changes $g$ to $k^2g+(1-k^2)y_0f/x_0$, keeping $f$ fixed.

Use the three-step operations of Bridge, each with its common factor $-s^3$.

* For $U_k$ use $ks,s,s$ with $s=y_0/((1+k)x_0)$. We only need $k=-3,-1/3$. The five valuations are $0,1,0,0,1$.
* For $L_k$ use $s,s,ks$ with $s=(1+k)y_0/(kx_0)$. When $\nu(k)=1$ the valuations are $0,1,0,0,1$. When $\nu(k)=-1$ they are $0,1,3,3,4$.

The valuations here remove the scalar cube accumulated before a block. All three are direct substitutions, using $-s^3(x_0,y_0)$ as the numerical output. Since $L_kL_l=L_{kl}$, any $L_k$ is a product of at most $\max(2,|\nu(k)|)$ such blocks. For valuation zero use $k=(2k)(1/2)$.

In the normalized coordinates $G$ must have shape

```math
\begin{pmatrix}k^2&0\\ z&1\end{pmatrix}=L_k H_{z-1+k^2},
```

by the fixed pair and square determinant. The determinant root has valuation of absolute value at most 22. Indeed the four preparation parameters at either end have valuations in $[-4,1]$, so the correction to the valuation of the original determinant root is between $-20$ and 20. The entries of $G$ before changing coordinates have valuations at least $-45$. This follows from the bounds $-32,-5,-8,0$ for entries of $D,T,A^{-1},C^{-1}$ respectively. The coordinate change loses at most one more. Thus $\nu(z-1+k^2)\ge-46$.

Write $d=z-1+k^2$ and take

```math
S=2^{-60},\qquad a=(S+d/(8S))/2,\qquad b=(S-d/(8S))/2.
```

Both $a,b$ have valuation $-61$ and $8(a^2-b^2)=d$. Use

```math
L_{1/3}U_{-3}=H_8,\qquad L_3 U_{-1/3}=H_{-8/9},
\qquad L_{1/t} H_h L_t=H_{ht^2}.
```

The two conjugations with $t=a,3b$ respectively give $H_d$ when multiplied. Thus $G$ costs at most $4\cdot61+6+22=272$ three-step blocks. Crucially this bound is independent of every residue and of the menu size.

## 3. Enforcing the identity at both places

Append the correction blocks to the starting preparation and twelve moves. Let $P_0$ be this whole prefix matrix. We have the exact matrix equality

```math
P_0=\Lambda^3 D T,
```

where $\Lambda$ is $\lambda_0$ times the signed block factors $-s$. We keep this rational number fixed while varying the individual move parameters in the prefix and in the backwards preparation. Its valuation lies between 0 and 272.

For variable prefix $P$ and target preparation $D'$ with the same numbers of moves, leave a further 24 moves to realize, up to a common cube, the residual matrix

```math
R_*=\Lambda^3 D' T P^{-1}.
```

At the chosen local values this matrix is the identity. Its determinant is always a rational square with a rationally varying square root, by taking the products of the individual move parameters and the original determinant root. Choose the sign giving 1 at the local point. After the residual solver undo $D'$ by the reciprocal moves. The final matrix is then $T$ times a common rational cube for all allowed parameter choices.

### Local residual solver

Use the four-operation factorization in Section 2 of Linear. At the identity take $c=17,r=4$ in that factorization. The four operations, written as $(\text{kind},p,\beta)$ in notation (3) there, are

```math
(U,1,4),\qquad(L,1,72),\qquad(U,17,-4),\qquad(L,1/17,-72/17^2).
```

All $p\equiv1\pmod4$, and all $\beta\equiv0\pmod4$. Choose the split $k=3,q=p/3$, so $q\equiv3\pmod4$. Both signs of $q$ are allowed in the algebra of Linear, provided $q\ne0,1$. In each operation choose $s$ a unit. In a lower operation choose its residue so $9g-6sf$ has valuation two on the numerical input after removing the previous cube. This is possible since the two valuations are $0,1$ at the start of each operation. In both splits the second parameter $t$ in Linear is a unit. The residual solver therefore uses only units and keeps the valuations between zero and two after the previous cube is removed. Its own output factor is a unit cube.

### Real choices and simultaneous approximation

Treat the prefix parameters and the parameters used backwards from the target as independent variables, even when their local values came from the three-step identities. At the real place choose them one at a time, large in absolute value, making each new magnitude dominate the previous two uniformly on the compact interval. This works since the leading term in $tg-t^2f$ is $-t^2f$, with $f$ nowhere zero. The new form has nonconstant direction in $t$ by independence of the previous pair. Avoid all the finitely many forbidden directions in Linear. The two pairs now presented to the residual solver are separated, nonvanishing and independent as required. The extra fixed factor $\Lambda^3$ on the target pair does not affect these properties.

Use the real solver of Linear for the residual, choosing the parameters there to give the required nonvanishing and separation. Its real proof works for either sign of $q\ne0,1$. In choosing the small $c$, avoid $p=3$ in all four operations. The two values of $p$ with $p^2=1$ are taken to be 1, and those for $c^2$ and $\rho^2/c^2$ are $c,\rho/c$ with the determinant root chosen as above. All operations and the resulting common cube factor are rational functions of the free parameters. Their denominators are nonzero at the local parameters and at the real choices.

The real requirements are open, using compactness of the interval and a finite list of exclusions. The local requirements on the valuations of the finitely many nonzero numerical entries and parameters are open as well. Choose rational values simultaneously in both neighborhoods. For clarity, rationals are dense in the product of the real and 2-adic lines. After clearing a power of two in the local condition, take a large odd denominator and choose a numerator in the required residue class nearest to the real target times that denominator. Apply this to each free parameter. The formula for $R_*$ keeps the transfer matrix exact throughout.

### Uniformity in the residue

The total number of moves is at most $4+12+3\cdot272+24+4=860$. Each move parameter has valuation in $[-4,4]$ at the local point and we preserve this. Hence each coefficient of each raw homogeneous form has valuation at least $-8\cdot860=-6880$. At the representative point, the raw values have valuation at most $3\cdot272+4=820$. Indeed every correction block contributes to the accumulated scalar a cube of valuation zero or three, and all other valuation changes are covered by the preparation tables and the unit blocks. These bounds persist for the simultaneously chosen parameters. Changing $w/V$ by a multiple of $2^{10000}$ changes each normalized value by a number of valuation at least $10000-6880>820$. The valuation of every form is therefore unchanged on the entire residue class.

## 4. Clearing denominators and joining the scaled triples

As in Linear, scale every triple separately by the cube of a rational number $\alpha_i$. At the local point take its valuation to remove the scale accumulated at the start of the corresponding block. In particular a correction block of type $L_k$ with $\nu(k)=-1$ is used with the five normalized valuations $0,1,3,3,4$. The next block begins again at $0,1$. The residual solver and reversed preparation both use the same accumulated valuation. The initial and final outside factors restore the prescribed pairs exactly, as in Linear.

We must check that every coefficient after each cube scaling is integral at 2, not just its value at the chosen representative. This issue is addressed in the separate valuation check below. Subject to it, choose the remaining odd factors to clear all odd denominators and to satisfy the joining conditions. Keep the assigned valuations fixed and choose the odd parts modulo 4 as follows.

At overlaps with equal scale valuations use the argument of Bridge. If the two normalized valuations differ, the lower one is the valuation of the joining label. If they agree at $h\le3$, use the next odd part to achieve $h+1$. There are no overlaps with both valuations four. At an overlap resetting $3,4$ to $0,1$ the two mixed products in (4) of Linear have valuations 1 and 3, giving a joining valuation of 1. There is an overlap with unequal normalized valuations and equal scales at the prepared input, giving a cut at which the two endpoint residue prescriptions can be met separately from left and right.

The remaining choices of scale can be made arbitrarily large in their real absolute values with these 2-adic conditions and odd divisibilities fixed. Thus the same hierarchy and avoidance of finitely many directions in Section 3 of Linear apply.

## 5. Coefficient issue and resolution

Denominators at 2 need not clear **coefficientwise in the original basis** $(w,V)$ merely because all realized values are integral. The correct lattice for a fixed representative $r$ is

```math
(w,V)=(rV+2^{10000}n,V),\qquad n,V\in\mathbb Z .
```

Write forms in the basis $(n,V)$ when checking integrality. The coefficient of $V$ is exactly the value at $(r,1)$ and is integral after the prescribed cube scaling. The coefficient of $n$ has valuation at least $10000-6880-3\cdot272>0$ after scaling. This proves integrality at 2 in the required basis. Clearing the odd denominators and applying the mixed-product argument of Linear to these two coefficients suffices. Products and discriminants therefore specialize to integers at every position of the template. The same holds for the outside pairs.

For the comparison of directions and prime divisibility use the original basis $(w,V)$ with rational coefficients. The change of basis is invertible modulo every odd prime. Once denominators are cleared on the lattice, the only possible denominators in the original basis are powers of 2. Consequently the prime tests of Linear are unchanged. Choose each multiplier $\lambda_p$ additionally congruent to 1 modulo 4. This preserves all joining valuations, including at the outside pairs.

## 6. Counts and completion

The number of transition types, including the new residue parameter, is at most $12\cdot2^{10000}$. The case of varying $B$ in Linear uses at most $2^{10000}$ types within each chronological interval. Each type still allows $R$ choices at each switch. For fixed type the prescribed residues at both switches are fixed, since the next residue is determined by $w'=aw+jV$. The four endpoint direction counts and the bound $4R+1$ remain valid. There are now at most $H=3441$ added labels, rather than a fixed count at every transition. Only an upper bound is used in the probability estimates. In particular

```math
20/R+10/\sqrt R+2(2+2\cdot12\cdot2^{10000}\cdot3441^2)(1+\sqrt R)/R<1/24.
```

The local lemma and assembly go through using these bounds. Two neighboring transitions sharing a switch cause no additional dependence beyond the variables already counted. For finite $V\le3M$ the reflected length is at most $2(5+3441)\cdot3M+1=20676M+1$. The growth estimates and deletions follow as in Linear by increasing the constants, since each switch has four mandatory entries and there are at most $4+3441$ mandatory entries per block. For the density bound allow for the relative density $31/32$ of $S$ by taking $B>2\cdot3445/\epsilon$. In particular omission of the optional multiples of 32 causes no loss of any mandatory label, and gives the statements about $S$.

The checker uses standard Python and a copy of the [bridge routines](bridge.py) from the linked bridge proof.

~~~sh
python local32.py
python pinchecks.py
~~~

The first check verifies the switch choice for all 8,192 possible residue combinations, the stabilizer identities and valuation patterns, the residual solver at the identity, the move count and the numerical local lemma inequality. It also checks 80 complete local correction matrices, including the descending transition, at illustrative parameter values. The second check covers all 1,024 residue and parity choices for the exterior pairs in FourPins, both traversals through $5^8$, all 64 choices of central slope and 32 further local transfer matrices. The general argument relies on the real separation proof in Linear, the valuation preparations of Bridge and the simultaneous-approximation argument above.
