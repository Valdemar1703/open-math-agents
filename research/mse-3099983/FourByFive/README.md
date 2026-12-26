# Infinitely many primitive four-by-five grids of twenty different squares

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Theorem.** There are infinitely many pairs of sets of nonnegative integers of sizes four and five for which all **twenty** sums are distinct positive squares, even up to translation preserving sums, common scaling and reordering.

[Andrew Bremner (2019), *On a problem of Erdös related to common factor differences*](https://doi.org/10.1142/S1793042119500581) already proved infinitude for the closely related factor-difference formulation. His [abstract](https://asu.elsevierpure.com/en/publications/on-a-problem-of-erd%C3%B6s-related-to-common-factor-differences/) states that infinitely many sets of four positive integers $N_j$ have four common factor differences $d_i$. Whenever $N_j=ab$ with $d_i=|a-b|$, one has $d_i^2+4N_j=(a+b)^2$. Thus the row labels $d_i^2$ and the five columns $0,4N_1,\ldots,4N_4$ give four-by-five grids. Conversely, translate the least column of a nonnegative integer grid to zero. Write $a_i^2$ for the resulting row labels and $b_j$ for the four positive columns. From $a_i^2+b_j=c_{ij}^2$ one gets $b_j=(c_{ij}-a_i)(c_{ij}+a_i)$, so the four common differences are $2a_i$.

[Choudhry (2025), §6](https://arxiv.org/pdf/2508.07806) asks for grids of this size and suggests infinitude. Numerical examples include subgrids in [Egense's table](https://www.thomas-egense.dk/math/constructing_magic_squares_of_squares_from_mols.html). Here we give a self-contained recurrence with explicit checks of positivity, twenty distinct sums and inequivalence. We make no priority claim for infinitude or these properties. The **five-by-five** question in the same section and in [Math.SE 3099983](https://math.stackexchange.com/questions/3099983) remains open in this work.

## A four-by-five array with only one square left to find

Put
$$
f=2u^2-2uv-10v^2,\quad g=u^2+5v^2,\quad h=-u^2-20uv+5v^2.
$$
They satisfy $h^2+5f^2=21g^2$. Suppose
$$
w^2=F(u,v)=16u^4+56u^3v-39u^2v^2+76uv^3+516v^4.
$$
Use the following array of **roots**.
$$
\begin{pmatrix}
1575f+630g&1575f-630g&1260f&1300f+80h&3276g-504h\\
945f+1050g&945f-1050g&840g&520f+200h&2184g-756h\\
630f+1575g&630f-1575g&315h&320f+325h&2016g-819h\\
975f+1638g-192h&630w&600f+1008g-312h&400f+1512g-208h&240f+2520g-780h
\end{pmatrix}.
$$
Let $M$ be the array of their squares. The rectangle identities
$$
M_{ij}=M_{i1}+M_{1j}-M_{11}
$$
hold by expansion. In fact the first three rows come from the [three-by-seven construction](https://github.com/Valdemar1703/open-math-agents/blob/b1397072b4935e74852672c5f4f6a7449d68515c/research/mse-3099983/QuadraticGrids/ThreeBySeven.md). The last row has the same column differences, with its second entry in $M$ equal to $630^2 F(u,v)$. Thus the identities are just homogeneous quartic polynomial identities. Checking them at $v=1$ and $u=0,1,2,3,4$ suffices. This gives an example of a variable construction on an elliptic curve, alongside the [obstruction to rational quadratic parametrizations](https://github.com/Valdemar1703/open-math-agents/blob/b1397072b4935e74852672c5f4f6a7449d68515c/research/mse-3099983/QuadraticGrids/FourByFive.md).

Given integral $u,v,w$, divide all twenty roots by their gcd and take the squares again. For the resulting matrix $M'$ put $m=\min_i M'_{i1}$ and take the sets
$$
A=\{M'_{i1}-m\}_i,\qquad B=\{M'_{1j}-M'_{11}+m\}_j .
$$
Each element of $B$ is a square in the minimizing row. Both sets are nonnegative, and if all entries of $M$ are distinct then the sizes are four and five.

## An elementary recurrence

Start from $(x_1,y_1)=(-35/4,7885/8)$ on
$$
y^2=C(x)=x^3+225x^2-12400x+846400.
$$
Given $(x,y)$ take the next pair to be
$$
s=\frac{3x^2+450x-12400}{2y},\qquad
x'=s^2-225-2x,\qquad y'=s(x-x')-y .
$$
This is tangent doubling. Substituting the tangent line in the cubic leaves a monic cubic in the abscissa with a double root $x$. Its remaining root is $x'$ by the quadratic coefficient. Negating the ordinate gives the displayed $y'$.

Let $\nu$ be the exponent of 2 in a nonzero rational number. At step $n\ge1$ we have $\nu(x_n)=-2n,\ \nu(y_n)=-3n$. This holds at the start. In the numerator of $s$ the first term has strictly least valuation, so $\nu(s)=-n-1$. Then $\nu(x')=-2n-2$, and the cubic gives $\nu(y')=-3n-3$. In particular all these operations are defined.

Put
$$
t=\frac{y-7x-920}{8x},\qquad W=x/8-4t^2-7t+11.
$$
Then $W^2=F(t,1)$, by the identity
$$
((8t+7)x+920)^2-C(x)=-64x\big((x/8-4t^2-7t+11)^2-F(t,1)\big).
$$
Write $t=u/v$ in lowest terms with $v>0$ and take $w=v^2 W$. Since $w^2=F(u,v)$ is an integer, $w$ is an integer. Also $\nu(t)=-n-3$, hence $u$ is odd and $\nu(v)=n+3$.

## Distinctness and inequivalence

For a short check that **every** term has twenty different positive squares, reduce the recurrence at the prime 971. The residues are as follows. The last row returns to the second row.

|$x$|$y$|$t$|
|---:|---:|---:|
|234|136|423|
|708|827|193|
|328|728|227|
|947|252|832|
|657|648|569|
|708|144|407|
|328|243|185|
|947|719|956|
|657|323|50|

All denominators are units. For each of these nine $t$ values, form the twenty squared expressions at $u=t,\ v=1$, using $630^2 F(t,1)$ in the remaining cell. The twenty residues and zero are pairwise distinct. This small modular check is reproduced in [infinite.py](infinite.py). Homogeneity and $971\nmid v$ give the claim.

Finally, two differences of row labels before primitive scaling are
$$
\begin{aligned}
M_{41}-M_{11}&=6350400v(u+2v)(2u-3v)(3u+4v),\\
M_{21}-M_{11}&=-705600(u-4v)(u-2v)(2u+5v)(4u+5v).
\end{aligned}
$$
Their valuations are $n+10$ and 9 respectively, using $16\mid v$ and odd $u$. Thus $M_{41}-M_{21}$ has valuation 9 as well. The third row's first square is odd while the others are even, so the three remaining differences have valuation zero. The spread between the greatest and least valuations of the six row gaps is **$n+10$**. It is invariant under translation, common scaling and permutation, so the outputs are pairwise inequivalent. $\square$

## First example

The first term has $(u,v,w)=(-29,16,2420)$. After primitive scaling and sorting the sets are
$$
A=\{0,67405824,287553024,849770649\},
$$
$$
B=\{360000,64384576,143424576,181602576,381186576\}.
$$
The positive roots of the twenty sums are
$$
\begin{pmatrix}
600&8024&11976&13476&19524\\
8232&11480&14520&15780&21180\\
16968&18760&20760&21660&25860\\
29157&30235&31515&32115&35085
\end{pmatrix}.
$$

## Comparison with an earlier numerical example

The example attributed to Bremner in [a July 2026 computational account](https://erdosproblemaday.com/day/885-factor-difference-k5) uses
$$
N=(26128575,291722431,561117375,713526975),\qquad
d=(126,16110,33390,75390).
$$
The positive roots of the resulting grid are
$$
\begin{pmatrix}
126&10224&34160&47376&53424\\
16110&19080&37768&50040&55800\\
33390&34920&47768&57960&63000\\
75390&76080&82768&89040&92400
\end{pmatrix}.
$$
These are already twenty distinct values. This particular example cannot be equivalent to any term above. The first three signed roots of our first row satisfy $2(r_1+r_2)=5r_3$. Thus a row of positive roots must contain three entries $a,b,c$ in different positions with $2(a+b)=5c$ or $2|a-b|=5c$. None of the four rows just displayed has such a triple. Both checks use only the displayed integers.

More generally, on an irreducible algebraic curve carrying a family of grids, one specialization with twenty positive distinct squares rules out identically zero entries and identically equal pairs. Thus all but finitely many rational points where the family is defined avoid these degeneracies. If some ratio of sums varies, then each shape occurs at only finitely many points, since the ratio has finite fibers and only finitely many values on a given shape up to permutations. These criteria explain what one would need to check in another construction. We use only Bremner's published abstract for the general attribution.

## Replication

Run [infinite.py](infinite.py) with Python 3 and assertions enabled. It checks the identities, the finite residue cycle, and five steps of the recurrence, and prints the first example. An optional argument selects how many of the first six examples to print. The sizes grow quickly. The script checks the displayed recurrence using exact arithmetic.

## Standalone Lean proof

[SquareInfinity.lean](SquareInfinity.lean) proves the infinitude result directly with Mathlib. Run `lake env lean SquareInfinity.lean` in a Mathlib checkout for Lean 4.33.1. The theorem `SquareFamilies.infinitely_many` takes any finite catalogue of pairs of labels, even allowing zero and repeated labels in the catalogue. It produces four and five distinct nonnegative labels with twenty different positive square sums. No grid in that catalogue can yield this grid by permuting each side, translating labels while preserving sums, and scaling all sums by the same positive factor. Such a factor is rational by comparison at one nonzero entry.

The Lean proof uses the same identities with a different seed. At affine coordinates $x=X/Z^2,y=Y/Z^3$ it starts with $(X,Y,Z)=(-25651,15008357,22)$. The residues of $(x,y)$ alternate between $(539,67)$ and $(539,-67)$ modulo 641, giving $t=444$ or $540$. This reduces the distinctness test to two cases. Tangent doubling is performed by polynomial formulas on $X,Y,Z$ without rational division. The exponent of two in $Z$ increases by one each time. It suffices to obtain one odd row gap and one nonzero row gap divisible by an arbitrarily high power of two. Cross multiplication shows the second divisibility must survive in every equivalent integer example. This proof uses neither the numerical records nor the finite tests for the first seed.
