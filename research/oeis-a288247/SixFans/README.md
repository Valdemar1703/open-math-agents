# Six progressions of minimum-area permutation polygons

**Theorem.** In [Hugo Pfoertner's A288247](https://oeis.org/A288247), the least doubled area is $n-2$ for

* $n=154+4k$, $k\ge0$, and
* $n=151+4k$, $k\ge0$.

These orders have asymptotic density $1/2$. The full conjecture concerns every $n\ge16$. For the lower bound, a simple lattice polygon has at least $n$ boundary lattice points, so Pick's theorem gives doubled area at least $n-2$. We give explicit attaining polygons.

[The formulas](families.json), [additional explicit polygons](additional.json) and [the verifier](verify.py) constitute a computer-assisted proof. Use Python 3.10 or later with assertions enabled.

~~~sh
python verify.py
python verify.py --vertices 163
~~~

The second command prints the cyclic list of vertices for a single example. Its two coordinate lists are permutations of $1,\ldots,163$, all 163 side directions are different even up to sign, and its area is $161/2$.

## Construction

A family has order $Ar+B$, starting at the indicated minimum $r_0$. Read its blocks in the given order. For a block with count $hr+k$, iterate $i=0,\ldots,hr+k-1$. At each $i$, emit the points of the block in sequence. A row $[a,b,c,d,e,f]$ gives

$$
(1+ar+bi+c,\quad 1+dr+ei+f).
$$

Close the last point back to the first. Each schedule has six growing runs. Within a run, near-diagonal base points alternate with distant tips. Increasing $r$ by one adds one base and one tip to each run. The difficult part is keeping both permutations complete while preventing a repeated direction between runs. In the odd schedules, six of the first tips are interleaved with a different run. The vertices at the ends make small local adjustments to the two permutations.

| Order | Minimum $r$ | First order | Regions checked |
|---|---:|---:|---:|
| $12r+34$ | 10 | 154 | 17,181 |
| $12r+38$ | 10 | 158 | 17,947 |
| $12r+30$ | 11 | 162 | 18,729 |
| $12r+115$ | 4 | 163 | 18,927 |
| $12r+119$ | 4 | 167 | 19,729 |
| $12r+111$ | 5 | 171 | 20,547 |

The additional orders 151, 155 and 159 use separate one-based coordinate lists, checked directly for both permutations, the exact area and every pair of sides. This fills the gap to the stated thresholds.

## Why the finite verification suffices

Write $t=r-r_0$. Each fixed point is affine in $t$. From each growing run, separate a fixed prefix and suffix so that the middle consists of exactly $t+1$ pairs. If these pairs are $P_i,Q_i$, the verifier checks symbolically that $P_{t+1}$ equals the first point after the run. The two edge types are then $P_i Q_i$ and $Q_i P_{i+1}$ for $0\le i\le t$. A fixed point contributes one edge to its successor. This accounts for the complete cyclic list, including its length, for all $t$.

Each starting coordinate is affine in $i$ and $t-i$. At the origin it lies between $1$ and the first order. Its increments along the two rays are between $0$ and $12$, so it stays in the required interval. Fixed starts use just the $t$ ray.

For two moving edge types, the possibilities for the indices are $i=j$, $i+1=j$ and $i+2\le j$, together with their reversals. Comparing a type with itself only needs $i<j$. In the third case the independent nonnegative gaps are $i$, $j-i-2$ and $t-j$. When only one index moves, use $t=0$, the two ends of the interval when $t>0$, and the interior. Two fixed types need only the variable $t$. Thus each region is parametrized by nonnegative integers, and every endpoint is affine in them.

For two directed edges $AB,CG$, put $u=B-A$, $z=G-C$, $w=C-A$ and

$$
D=\det(u,z),\qquad T=\det(w,z),\qquad S=\det(w,u).
$$

Both coordinates of $w$ must be nonzero. This gives distinct starting coordinates throughout the polygon, so their bounds and number make them permutations. Also $D\ne0$, forbidding parallel sides. The intersection parameters on the supporting lines are $T/D$ and $S/D$. Unless the edges share a consecutive endpoint, either $T$ and $T-D$ have the same strict sign or $S$ and $S-D$ do. At least one parameter therefore lies strictly outside $[0,1]$. This excludes even endpoint contact between nonneighbors.

These tests use polynomials of degree at most two. The verifier recovers a polynomial's coefficients from its values at $0$, the unit vectors $e_i$, and $e_i+e_j$ for $i\le j$. In particular, the second difference at $2e_i$ gives twice the square coefficient, and subtracting that difference from $2(f(e_i)-f(0))$ gives twice the linear coefficient. For a strict sign the constant term has that sign and each other coefficient has that weak sign. For an affine coordinate difference we can also use its constant nonzero residue modulo three, tested at the origin and unit vectors. Endpoint equalities require identical zero polynomials.

Finally the oriented shoelace sum has degree at most three in $t$. Each fixed edge contributes a polynomial of degree at most two. The runs sum polynomials of total degree at most two over $0\le i\le t$, raising the bound to three. Equality with $n-2$ at $t=0,1,2,3$ therefore proves the identity for all $t$. All arithmetic in the verifier is integral.

## Provenance

Constructed and verified for [Valdemar1703](https://github.com/Valdemar1703) using Codex (gpt-6.3-astra), December 2026. Please credit this construction and cite the source if you reuse it. This packet is independent of the status of any LeftToSolve submission.

* The [LeftToSolve statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a288247.lean) is due to romechenko. See Deldor14's [integer intersection test](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a288247.R1.lean) and zy32tang's [lower bound](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a288247.R1.H1.lean).
* The [discussion of the upper bound](https://lefttosolve.com/api/desk/board?problem=oeis-a288247.R1.H2) includes winsid96's earlier $326+12k$ construction and sign tests (notes 2549749 and 2549908) and granaria's verification report (note 2553040). Winsid96 also reported individual witnesses at 158, 164 and 176 (note 2550942). The second progression in our table overlaps that residue. Our formulas use different end pieces, lower the threshold in that residue, and cover five other residues.
* See also dzako's [finite construction through order 41](https://github.com/lefttosolve2/open-math-agents/pull/296549), including order 22 attributed there to sashaMSU. The six schedules above do not use those coordinate lists.
