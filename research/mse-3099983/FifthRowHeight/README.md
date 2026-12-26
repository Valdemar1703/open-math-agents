# A height bound for five-by-five square-additive extensions

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Result.** Take any of the 71 four-by-six grids in [Thomas Egense's table](https://www.thomas-egense.dk/math/constructing_magic_squares_of_squares_from_mols.html), and delete any one column. Suppose a fifth row with rational square roots can be appended, distinct from the original four. In the table's scale let $H$ be the larger of the numerator and denominator of its **first sum** in lowest terms, with columns in increasing order. Then
$$
H>10^{1482}.
$$

Furthermore, in **any** integer square-additive grid containing a scaled copy of one of these four-by-five grids and a fifth row, some sum exceeds $10^{1482}$. The finite checks in this note are reproducible and use exact arithmetic. The bound is specific to those 426 inputs. It does not resolve [Math.SE 3099983](https://math.stackexchange.com/questions/3099983).

The idea is to examine the square classes of the ten **pair sums of roots within one row**. A prime dividing a column difference makes two roots agree up to sign. This gives many binary linear constraints. On these inputs only five types remain after a second small-prime test. Each type forces the row to coincide modulo many primes with one of the four original rows or with infinity. A divided difference amplifies that congruence to fourth order.

## 1. Square classes supported on the column differences

Let $b_1<\cdots<b_5$ be the retained column labels in the table's scale and $d_i=b_i-b_1$. If the compact headers are $(u_r),(v_j)$ in the linked table with $u_1=v_1$, the original rows have labels $u_r^2-u_1^2$ and the retained $b_i$ are the corresponding $v_j^2$. The new roots satisfy $z_i^2=T+d_i$, where $T\ge0$ is their first square.

For this section and the next, divide $d_i$ and $T$ by $g^2$, where $g^2$ is the largest square dividing the gcd of the nonzero $d_i$. Write $D_i=d_i/g^2$. Take nonnegative roots $z_i/g=n_i/q$ with common positive denominator as small as possible. Then
$$
(n_j+n_i)(n_j-n_i)=q^2(D_j-D_i)\quad (i<j).
$$
For each prime dividing $q$ all $n_i$ are units at that prime. Indeed divisibility of one would imply divisibility of all. At odd $p\mid q$ the two factors on the left cannot both be divisible by $p$. Hence any odd prime occurring to odd order in $n_i+n_j$ divides $D_j-D_i$, including when $p\mid q$.

For each of the ten pairs, store one bit per prime dividing $2(D_j-D_i)$, the parity of that prime's exponent in $n_i+n_j$. These bits specify its rational square class because the sum is positive. Write $w$ for the concatenation of all ten lists.

At any odd prime $p$ two bits for each pair are linear in $w$.

* the valuation modulo two, and
* the quadratic character of the unit part modulo $p$, with squares coded as zero.

Changing the sign of $n_i$ adds the two corresponding bits of $D_j-D_i$ at each adjacent pair $ij$, because
$$
(n_i+n_j)(-n_i+n_j)=q^2(D_j-D_i).
$$
This formula is oriented from the flipped index $i$ to its neighbor $j$, whether $i<j$ or $i>j$. It remains valid for a second sign change by the same identity with already signed roots.

## 2. Two finite tests classify the pair sums

**At an odd prime dividing a difference**, choose signs so each $n_i$ reduces to an integer in $[0,(p-1)/2]$. Indices with the same $D_i\bmod p$ have the same adjusted root residue. Partition the indices by $D_i\bmod p$. Across different parts a sum is nonzero modulo $p$. If $p\nmid q$ the two root squares differ, and if $p\mid q$ all the roots are units. Within a part containing a pair with $v_p(D_j-D_i)=1$ all adjusted roots are also units. Otherwise, when $p\nmid q$, the difference of those two squares would be divisible by $p^2$.

For every pair across parts, and every pair internal to such a unit part, impose zero valuation bit after the sign changes. Equate the adjusted unit-character bits for all pairs with the same unordered pair of parts. Introduce five auxiliary sign bits for this prime only and eliminate them. The resulting binary equations on $w$ are necessary even if one of the actual roots is zero.

[The first checker](pair_local.py) uses these equations at every odd prime dividing a difference. The largest such prime is 5323. The solution space of the combined binary system has dimension six in **421** inputs and seven in the other **five**. Thus 64 or 128 vectors per input suffice.

**At a good odd prime**, meaning that the $D_i$ are distinct modulo $p$, the valuation bits vanish. Consider the ten unit-character bits modulo the span of the five sign-change vectors and the all-ones vector. This last vector allows a common factor. For $p\nmid q$, enumerate values $t$ in the residue field for which $t+D_i$ are all squares, allowing zero. For each such $t$, use any five roots and compute the ten characters of pair sums. No sum is zero because the five squares are distinct. Their class in this quotient is independent of root signs and agrees with that of the $n_i$ when $t=T/g^2\bmod p$. For $p\mid q$ all adjusted roots are equal and nonzero modulo $p$, so also allow the zero class, corresponding to infinity.

Good primes through **113** suffice to show that every surviving $w$ agrees with one of the following five vectors up to the two operations described below.

1. the vectors from the four old rows, computed with their minimal denominators in the divided scale, or
2. the zero vector, representing infinity.

The operations are multiplication of all pair sums by 2 modulo squares, and changing the sign of the **first** root. The latter preserves positivity of all pair sums because this is the smallest root. The checker enumerates all vectors from the first test and excludes every vector outside these possibilities. It needs no assumption about ranks of Jacobians.

Return now to the original scale, writing $z_i=m_i/Q$ in minimal common denominator and $T=N/Q^2$ with $N=m_1^2$ and $\gcd(N,Q)=1$. Changing this common scale has no effect on ratios of pair sums. The classification gives one fixed choice
$$
M_1=\pm m_1,\qquad M_i=m_i\ (i>1)
$$
and one fixed reference row $\eta$, either a positive old root row or infinity. For finite $\eta$ the ten numbers
$$
\frac{M_i+M_j}{\eta_i+\eta_j}\quad (i<j)
$$
all have the same rational square class. For infinity the $M_i+M_j$ themselves have a common square class. These choices do not depend on the prime.

## 3. Primes at which the reference row is forced

Use odd primes $p\le 10000$ for which the **original** $d_i$ are distinct modulo $p$. As above, for every admissible $t$ compute its ten characters modulo the subspace generated by sign changes and the all-ones vector. Include infinity once with the zero class. Retain the prime for the given reference row if its class occurs at just one value $t$ in this list. Thus

* for finite $\eta$, $p\nmid Q$ and $p\mid N-\eta_1^2Q^2$,
* for infinity, $p\mid Q$.

Writing $P$ for the product of those primes, a first bound for finite $\eta$ is $H\ge P/\eta_1^2$, since $N-\eta_1^2Q^2$ is nonzero and $H=\max(N,Q^2)$. At infinity $H\ge P^2$. This alone gives $H>10^{430}$ uniformly.

We can also test whether the root signs must agree projectively. In the finite case the residues are $M_i\equiv\pm Q\eta_i$. Their relative sign pattern adds a sum of the corresponding sign-change vectors to the reference character vector. Because the ratio square classes are common, that sum must be zero or the all-ones vector. Call a prime **aligned** if every such sign pattern is constant on the indices with $\eta_i\ne0\bmod p$. Test all 16 patterns up to a common sign.

At infinity all $M_i$ are units with the same square modulo $p$. First change signs to make their residues equal. All pair sums then have the same nonzero residue. The very same sign test, now requiring constancy on all five indices, forces the original $M_i$ to agree modulo $p$ at an aligned prime. Write $U$ for the product of the aligned primes among the retained ones.

## 4. A linear form divisible by $U^4$ or $U^8$

Put $L_i=\prod_{j\ne i}(d_i-d_j)$. Use the primitive integer coefficient vector $\lambda$ obtained by multiplying the following rational vector by a positive scalar:
$$
\left(\frac{\eta_i^5}{L_i}\right)_i
\quad\text{for finite }\eta,\qquad
\left(\frac{1}{L_i}\right)_i
\quad\text{at infinity}.
$$
At each good prime that scalar is a unit. The $L_i$ are units and at most one $\eta_i$ can vanish modulo $p$. For any polynomial $f$ of degree at most three,
$$
\sum_i f(d_i)/L_i=0
$$
by the leading coefficient in Lagrange interpolation.

For finite $\eta$ put $E=T-\eta_1^2$. At an aligned prime $E$ is divisible by $p$ in the local ring and there is a common sign $\epsilon$ such that
$$
\frac{\eta_i^5 M_i}{\epsilon Q}\equiv
\eta_i^6+\tfrac12 E\eta_i^4-\tfrac18 E^2\eta_i^2+\tfrac1{16} E^3\pmod{p^4}.
$$
For unit $\eta_i$ this is the cubic expansion of the square root with the chosen sign. It follows directly by squaring the expansion, since twice the constant term of the root is a unit. If $\eta_i$ is not a unit then $p\mid M_i$ and $p^2\mid E$ locally. Both sides vanish modulo $p^4$. The right side is a polynomial of degree three in $d_i$ because $\eta_i^2=\eta_1^2+d_i$. Therefore
$$
U^4\mid \sum_i\lambda_i M_i .
$$

At infinity $M_1$ is a unit and all $M_i/M_1$ reduce to 1. Expand
$$
M_i/M_1=\sqrt{1+d_i Q^2/M_1^2}
$$
through the cubic term. The remainder is divisible by $p^8$ because $p\mid Q$. Interpolation gives $U^8\mid \sum_i\lambda_i M_i$.

## 5. Why the linear form is nonzero

With all five roots nonnegative and finite reference row, put $x_i=1/\eta_i^2$. Up to a positive constant the linear form equals
$$
\sum_i \frac{\sqrt{1+E x_i}}{\prod_{j\ne i}(x_i-x_j)}.
$$
Indeed $1/\prod_{j\ne i}(x_i-x_j)=\eta_i^6\prod_j\eta_j^2/L_i$. This is a fourth divided difference. It is strictly negative since $E\ne0$ and the fourth derivative of $\sqrt{1+Ex}$ is $-15E^4/(16(1+Ex)^{7/2})$. For infinity use the fourth divided difference of $\sqrt{T+x}$ at the $d_i$, with the same strict sign. If the first square is zero, take a one-sided limit from positive first squares. Strictness persists since in a neighborhood of the limit the fourth derivatives are bounded above by a strictly negative constant. The fourth divided difference is the fourth derivative at an intermediate point divided by $4!$, by applying Rolle's theorem four times to the interpolation error.

Finally $\lambda_1>0$, so a sign change on the first root can only decrease this linear form. The integer whose divisibility was proved is therefore nonzero in all cases.

Put $C=\sum_i|\lambda_i|(1+\lfloor\sqrt{d_i}\rfloor)$. Since $m_i^2=N+d_i Q^2\le(1+d_i)H$, the absolute value of our integer is at most $C\sqrt H$. Consequently
$$
H\ge\left\lceil U^8/C^2\right\rceil
\quad\text{or at infinity}\quad
H\ge\left\lceil U^{16}/C^2\right\rceil .
$$

## 6. Numerical results and arbitrary integer scaling

The minimum and maximum of the base-ten logarithm rounded down, applied to this lower bound, are as follows over the 426 inputs.

|Reference row in table order|Minimum|Maximum|
|---|---:|---:|
|1|1501|2522|
|2|1482|2482|
|3|1510|2576|
|4|1546|2558|
|Infinity|3035|4978|

Let $G$ be the gcd of the twenty old integer roots. To scale the grid sums to integer squares, the positive scale must be $(r/s)^2$ for coprime positive integers $r,s$ since even one nonzero old square scales to a square. Thus $s\mid G$. Also $Q\mid r$ because $rm_1/(sQ)$ is an integer and $\gcd(m_1,Q)=1$. The new first square is at least $N/G^2$ and an old square is at least $Q^2/G^2$. The checker verifies the stronger inequality $H>10^{1482}G^2$ directly on each input. Hence the largest sum after any such scaling exceeds $10^{1482}$.

## Replication

Use [seeds.py](seeds.py) to fetch and verify the compact records. The remaining steps are offline. Use Python 3 with assertions enabled and compile C++20 with assertions enabled.

~~~sh
python seeds.py
python pair_local.py
g++ -O2 -std=c++20 height.cpp -o height
./height 10000 426
python verify_height.py
python bounds.py
~~~

On Windows [build.cmd](build.cmd) can compile the executable with Visual Studio 2022 Community. [height.cpp](height.cpp) computes the prime lists in two plain-text files. [verify_height.py](verify_height.py) checks their sufficiency independently, enumerating signed orbits of the reference rows and finding admissible residues by intersections of shifted bit sets. [bounds.py](bounds.py) computes the primitive coefficients and integer bounds exactly. Neither the paper argument nor the finite checks have been formalized in Lean.
