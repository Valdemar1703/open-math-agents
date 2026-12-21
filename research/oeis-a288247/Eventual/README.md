# Minimum area of permutation polygons for every sufficiently large order

**Theorem.** For every integer $n\ge241$, the minimum doubled area in [Hugo Pfoertner's A288247](https://oeis.org/A288247) equals $n-2$. The same holds for $16\le n\le66$ and the other orders certified below.

A polygon must be simple, the abscissae and ordinates must each be a permutation of $1,\ldots,n$, and no two sides may be parallel. A triangulation of a simple polygon on lattice points has $n-2$ triangles, and each has positive integral doubled area. This gives the lower bound. We construct examples attaining equality.

The proof is computer-assisted, using only exact integers. The conjecture for every $n\ge16$ remains open here. The verifier prints the remaining list. For instance, 67 remains unresolved here, while 72 has a certificate. An uncovered order need not be a counterexample.

## Reproduce the result

Download [verify.py](verify.py), [families.json](families.json) and [additional.json](additional.json) into the same directory. With Python 3.10 or later and assertions enabled, run

~~~sh
python verify.py
python verify.py --vertices 405
~~~

The first command verifies the infinite families, the individual polygons and the range they cover. Allow several minutes. The second prints a cyclic list of vertices for one order. No search or other software is needed. Coordinates returned are one-based.

## Why these orders occur

There are 42 formulas. Six have period 12 and handle $n\equiv2,3\pmod4$. The other 36 have period 72 and handle $n\equiv0,1\pmod4$. Each entry gives the first order in the corresponding arithmetic progression. The 107 separate explicit cyclic lists extend the range below these thresholds.

| Residue modulo 12 | 10 | 2 | 6 | 7 | 11 | 3 |
|---|---:|---:|---:|---:|---:|---:|
| First order | 154 | 158 | 162 | 163 | 167 | 171 |

For the other two residue classes modulo 4 the indices in the next table are taken modulo 72.

| Residue | First order | Residue | First order |
|---:|---:|---:|---:|
| 0 | 432 | 1 | 361 |
| 4 | 292 | 5 | 365 |
| 8 | 296 | 9 | 297 |
| 12 | 372 | 13 | 373 |
| 16 | 376 | 17 | 377 |
| 20 | 452 | 21 | 381 |
| 24 | 384 | 25 | 313 |
| 28 | 316 | 29 | 317 |
| 32 | 248 | 33 | 393 |
| 36 | 324 | 37 | 325 |
| 40 | 472 | 41 | 401 |
| 44 | 476 | 45 | 405 |
| 48 | 408 | 49 | 337 |
| 52 | 412 | 53 | 413 |
| 56 | 344 | 57 | 345 |
| 60 | 348 | 61 | 349 |
| 64 | 352 | 65 | 353 |
| 68 | 428 | 69 | 357 |

For each residue modulo 72 take its earliest covered order. The largest of the preceding orders is $476-72=404$, so the progressions alone suffice for all $n\ge405$. For $241\le n\le404$ the verifier checks directly that every remaining order occurs among the additional cyclic lists and passes every test. This packet leaves **121 orders to resolve**, all between 67 and 240 inclusive.

## Affine construction

Read the two numbers in `order` as $A,B$. The family gives an $Ar+B$-gon for every integer $r$ at least `min_r`. In each block read `count` as $a,b$. For $i=0,\dots,ar+b-1$ in turn, emit each row $[k,j,c,d,e,f]$ of the block as a point

$$
(1+kr+ji+c,\quad 1+dr+ei+f).
$$

Read the blocks in order and close the last point back to the first. The repeating blocks are zigzags. The base points of a run are on one diagonal. Their tips are on a different diagonal and have a larger stride. Different runs place their tips in the gaps left by one another. In the period-72 construction the relative numbers of pairs added to the runs vary, enabling the two coordinate lists to interleave on both ends. The tables specify those choices exactly.

Write $r=R+t$, where $R$ is the minimum parameter and $t\ge0$. If some growing block has fewer than $a$ pairs at its minimum, verify the minimum case directly and increase $R$ by one. In the remaining verification, a block adding $a$ pairs per step starts with $m=aR+b\ge a$ pairs. Let $c=\lfloor(m-a)/2\rfloor$. Split off a prefix of $c$ pairs and a suffix of $m-a-c$ pairs. The middle comprises $t+1$ successive groups of $a$ pairs, with indices

$$
i=c+au+h,\qquad 0\le u\le t,\qquad 0\le h<a.
$$

The prefix has fixed indices. Suffix indices grow by $a$ per step. Thus the endpoints of every fixed edge are affine in $t$, and those of a repeated edge are affine in $t,u$. The verifier checks the affine identity equating the start of the hypothetical group $u=t+1$ with the point after the block. The last edge of every group then has the same formula, including at the boundary. Edges from singletons go to the following group's first point, cyclically. Counting fixed and repeated edges proves the required length.

For a starting coordinate, the two nonnegative parameters are $u,t-u$. Check the initial coordinate lies between $1$ and $AR+B$ and its two increments lie between $0$ and $A$. This proves the coordinate bounds everywhere. Fixed edges need just the increment in $t$.

## Nonintersection and distinct coordinates

Write $i,j$ for the group indices of two edge types that both move. The possibilities are $i=j$, $i+1=j$ and $i+2\le j$, together with their reversals. Comparing a type with itself only needs $i<j$. In the third case the independent nonnegative gaps are $i$, $j-i-2$ and $t-j$. When only one index moves, use $t=0$, the two ends of the interval when $t>0$, and the interior. Two fixed types need only the variable $t$. Thus each region is parametrized by nonnegative integers, and every endpoint is affine in them.

For two directed edges $AB,CG$, put $u=B-A$, $z=G-C$, $w=C-A$ and

$$
D=\det(u,z),\qquad T=\det(w,z),\qquad S=\det(w,u).
$$

Both coordinates of $w$ must be nonzero. This gives distinct starting coordinates throughout the polygon, so their bounds and number make them permutations. Also $D\ne0$, forbidding parallel sides. The intersection parameters on the supporting lines are $T/D$ and $S/D$. Unless the edges share a consecutive endpoint, either $T$ and $T-D$ have the same strict sign or $S$ and $S-D$ do. At least one parameter therefore lies strictly outside $[0,1]$. This excludes even endpoint contact between nonneighbors.

Every determinant and coordinate polynomial used in these comparisons has total degree at most two in the gaps. To see the sign test explicitly, write any such polynomial as

$$
f(v)=f(0)+\sum_i d_i v_i+\sum_i b_{ii}\binom{v_i}{2}
               +\sum_{i<j} b_{ij}v_i v_j.
$$

Here $d_i=f(e_i)-f(0)$ and $b_{ij}=f(e_i+e_j)-f(e_i)-f(e_j)+f(0)$ for $i\le j$. All the displayed basis terms are nonnegative on nonnegative integral gaps. A strict sign of the constant coefficient with the same weak sign for every other coefficient proves the strict sign everywhere. A vanishing polynomial has all of these values zero. For affine coordinate differences, the verifier also allows the gcd of their linear coefficients to fail to divide the constant, which rules out an integral zero.

The shoelace sum has degree at most three in $t$. Each edge contributes a determinant of degree at most two. Summing a monomial of total degree at most two over $0\le u\le t$ raises the degree bound to three. Four exact evaluations at $t=0,1,2,3$ therefore establish equality with $AR+At+B-2$ for the whole family.

For a separately listed polygon the verifier checks both permutations, the signed shoelace sum and the determinant and separation conditions on every unordered pair of sides.

## Sources and credit

This construction and verifier were developed for [Valdemar1703](https://github.com/Valdemar1703) using Codex (gpt-6.3-astra), December 2026. Please cite this packet when using the construction. The [first six families](https://github.com/Valdemar1703/open-math-agents/tree/33acaea0bd0f88f5b3d571b394c55ee601287995/research/oeis-a288247/SixFans) are included for a self-contained verification. This is a mathematical proof packet independent of any LeftToSolve review.

* See the [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a288247.lean) by romechenko, [integer test and data for 16–20](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a288247.R1.lean) by Deldor14 and [lower bound](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a288247.R1.H1.lean) by zy32tang.
* Our small examples use the public data for 16–20 above and the [21–41 lists](https://github.com/lefttosolve2/open-math-agents/blob/96ef710198c94e603898034e43f4de060d66a9e3/proofs/oeis-a288247.R1.H2.R1.H1.lean) by dzako, with order 22 attributed there to sashaMSU. These also supplied starting points for searches. New witnesses include orders 42–66, obtained by attaching determinant-one ears, symmetry and directed cycle covers.
* For 113 and 131 we used the public examples [reported by yae9911](https://dxdy.ru/post1212042.html#p1212042) with credit to Markus Sigg and Hermann Jurksch. See also [the contest records](https://docs.google.com/spreadsheets/d/1Mafl08pzhrSYwNh-O3Bbt3kuDpQlMC-C5wUKLMR14D8/edit) and Hugo Pfoertner's contribution at 131. For 111 and 132 we used pankajarm's edits to those examples, note 2544486. Some cycles have been reversed to make their oriented area positive.
* The [upper-bound discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a288247.R1.H2) includes winsid96's earlier $326+12k$ strip and cone method (2549749, 2549908) and granaria's verification report (2553040). Winsid96 also reported isolated witnesses at 158, 164 and 176 (2550942). We use different end pieces, interleaved tips and new schedules.
