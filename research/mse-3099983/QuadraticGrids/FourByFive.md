# Classification of real four-by-five quadratic grids

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Theorem.** A four-by-five square-additive grid of real homogeneous binary quadratic roots with distinct squared forms in each row and column has only two possibilities. All roots are proportional, or the grid is the family in Section 5 below up to an invertible linear change of parameters, a common positive scaling of the squares, permutations, and individual root signs.

In particular **no varying quadratic family, even with real coefficients, can pass through a nonzero grid with rational ratios of all its squares**. This includes all rational numerical examples. A nontrivial rational polynomial parametrization of this size needs roots of degree at least three, after clearing denominators and removing common factors.

This complements [the real five-by-five theorem](Quadratics.md). Lagrange's four-by-four example in [Choudhry, equation (1.1)](https://arxiv.org/pdf/2508.07806) shows the sharpness at this size. Section 6 of that paper asks for five-by-four examples and discusses the possibility of infinitely many of them. Individual examples are known, including [Egense's larger grids](https://www.thomas-egense.dk/math/constructing_magic_squares_of_squares_from_mols.html). The theorem only concerns the quadratic parametrization.

We use the notation and arguments in [Quadratics.md](Quadratics.md) and give the changes here. Some identities with several terms can also be verified by [quadratic_check.py](quadratic_check.py).

## 1. If no pair repeats on three lines

Start with four rows and five columns. The first section of the real proof is unchanged. Suppose no two columns have the same difference of matrices $P$ on three rows and no two rows on three columns. The argument through the path calculation in Section 2 of the real proof still applies. From a fixed base row there are now three other rows. Their sets of $\tau$ differences are still pairwise negatives of one another, hence identical and equal to $\{-h,0,h\}$ with $h>0$. This applies also to the differences between any two rows. For two sequences relative to the same base, there are five different ordered pairs among the six allowed by exclusion of opposite values.

Divide differences by $h$. In each column there is exactly one zero among the three normalized differences, with the other two equal to the same sign. Indeed two zeros or opposite signs are forbidden. If all three were equal and nonzero, using one of these rows as a new base would give two zeros. Some row thus has two zeros among the five columns. On those two columns the other normalized differences must have opposite signs from one column to the other, since the ordered pairs are distinct.

For each of the three rows put $M=J^{-1}(K_{\rm row}-K_{\rm base})/h$, independent of the column. Denote the three matrices by $A,B,C$, with $A$ the row having two zeros. These are traceless and self-adjoint for the symmetric form $J$ of signature $(2,1)$. Each matrix, and each pair difference, has eigenvalues $1,-1,0$ by the cubic calculation. For each matrix $M$ and each $\ell=1,-1,0$, the matrix
$$
J(M+\ell I)
$$
is a positive scalar multiple of a difference of two outer squares in some column. It has rank two and is indefinite. In a $J$-orthogonal eigenbasis the directions for eigenvalues $1,-1$ must therefore have equal signs, both opposite to the zero direction. Indeed take $\ell=1$ and $\ell=-1$ in turn. Thus the zero eigenvector is negative for $J$.

Choose real coordinates in which $A=\operatorname{diag}(1,-1,0)$ and $J=\operatorname{diag}(1,1,-1)$. This changes the $P,K$ by congruence and $A,B,C$ by similarity, preserving the matrix identities. Since $\operatorname{tr}(AB)=1$ by the spectrum of $A-B$, we can write
$$
B=\begin{pmatrix}
(D+1)/2&t&-u\\
t&(D-1)/2&-v\\
u&v&-D
\end{pmatrix},
\qquad D=\operatorname{tr}(A^2B).
$$

The identity $\det(A-B)=0$ gives $\operatorname{tr}(AB^2)=\operatorname{tr}(A^2B)$ by expanding the trace of the cube. Thus $u^2=v^2$. If both vanish, the last coordinate is the negative-norm eigendirection for eigenvalue zero of both matrices. Use the column with normalized differences $(0,1,1)$. Now $P_A-P_{\rm base}=hJA$ forces both vectors into the first two coordinate directions, as its image is their span. Thus $P_B=P_{\rm base}+hJ(B+I)$ has negative last diagonal entry, impossible.

Write $v=s u$ with $s=\pm1$ and $u\ne0$. Then $\operatorname{tr}(B^2)=2$ and $\det B=0$ give
$$
8u^2=3D^2+4t^2-3,\qquad
2st(3D^2+4t^2-3)=D(D^2+12t^2-1).
$$
Set $x=2st-D$. Rewriting the identities yields
$$
D=(x^3-3x)/2,\qquad
t=sx(x^2-1)/4,\qquad
u^2=(x^2-3)(x^2-1)^2/8 .
$$
In particular $x^2>3$. Denote this matrix by $M(x,u,s)$. A reflection in the second coordinate permits $B=M(x,u,1)$. Write $C=M(y,v,\sigma)$, reusing $v$ for its parameter.

Use the two columns with normalized differences $(0,-\eta,-\eta)$ for $\eta=\pm1$. In each, the base vector is nonzero and belongs to the first two coordinate directions, as above. It is also perpendicular in ordinary coordinates to every $\eta$-eigenvector of $B$ and of $C$. Indeed $P_B-P_{\rm base}=hJ(B-\eta I)$ has rank two with image spanned by the two root vectors, and similarly for $C$. Consequently the projections of these eigenvectors to the first two coordinates must be parallel.

For $M(x,u,s)$ the projected $\eta$-eigendirection is
$$
(x+2\eta+1,\ s(x+2\eta-1)).
$$
To see this, subtract $s$ times the second row of $M-\eta I$ from its first row. The projection is nonzero since $u\ne0$. For $\sigma=1$, parallelism forces $x=y$. Then $B,C$ coincide or their two remaining parameters have opposite signs. This gives $\operatorname{tr}(BC)=2$ or $2+8u^2$, contradicting $\operatorname{tr}(BC)=1$. For $\sigma=-1$, parallelism forces
$$
(x+2\eta)(y+2\eta)=1
$$
for both signs. Subtraction gives $x+y=0$, then $x^2=3$, again impossible.

## 2. A repeated pair and the pure case

We may now transpose if necessary to obtain three rows sharing the same difference of the matrices $P$ in columns 1 and 2. The grid has either four rows and five columns, or five rows and four columns. Sections 3 and 4 of the real proof apply without change. In particular the common-factor case allowed at most one additional column.

Section 5 also excludes an entirely pure grid of either size. In the indefinite case the rectangle of nonzero exceptional support leaves at least three rows or at least three columns of linear squares. In the positive definite case orient the grid as five rows and four columns. A matching with fewer than four cells allows three columns containing at most two exceptional positions. At least three rows then avoid those positions. For a matching of size four write $A_i+B_i=s_i I$ on its four diagonal cells. As in that proof we have $\|p_i-p_j\|=s_i+s_j$ for $1\le i<j\le4$. Also $\operatorname{tr}(A_i)-s_i$ has a common value $c_0$, since $\operatorname{tr}(A_i+B_j)=s_i+s_j$ for $i\ne j$. Define $p_5$ by the same trace-free formula and $s_5=\operatorname{tr}(A_5)-c_0$. The ordinary rank-one matrices $A_5+B_i$ have traces $s_5+s_i>0$, so $\|p_5-p_i\|=s_5+s_i$. All pair sums are positive, allowing at most one zero among the five $s_i$. The four-linear-equation contradiction of Section 5 still applies.

## 3. The case $d_1\ne0$

If two additional columns have different exceptional rows, Section 6 of the real proof applies. This covers the case of three additional columns. The only other possibility is two additional columns with the same exceptional row on a five-by-four grid.

Use $a,b$ for the parameters at the two linear entries and $c$ at the exceptional entry. There are two different $s>0$ giving $A=sd_2-c,\ B=sd_1,\ C=sd_0-1/c$ with $A=abC$. Thus $d_2=ab d_0$ and $c^2=ab$. Divide the parameters by $c$ by replacing $f,g$ by $\sqrt c\,f,g/\sqrt c$. In this basis $a,b$ are reciprocal, $c=1$, and $d_2=d_0$. We have
$$
h^2=d_0(f^2+g^2)+2d_1fg,\qquad
d_0+d_1\ne0,\quad d_0-d_1\ne0 .
$$
Write $U=f+g,\ V=f-g$. The four squares on the exceptional row have the form $U^2,V^2,s_1h^2,s_2h^2$ with $s_1\ne s_2$, where $h^2$ is a linear combination of $U^2,V^2$ with both coefficients nonzero.

If any further row is not pure in the original basis, its roots are $\gamma_j^{-1}L+\gamma_j h$ with $L$ a fixed nonzero linear expression in $f,g$ and all $\gamma_j\ne0$. The difference of its last two squares is $(s_1-s_2)h^2$. The forms $L^2,h^2$ are independent because (2) is nonsingular. Thus $\gamma_3^{-2}=\gamma_4^{-2}$, which makes the two squares equal. This contradiction leaves an entirely pure grid, already excluded.

## 4. The diagonal case $d_1=0$

Use Section 7 of the real proof through the normalization $h^2=f^2+g^2$. If there are no mixed columns, the argument there gives at most one additional pure column. Otherwise every added row has $YZ\ne0$ and the normalization is available. There is at most one additional pure column, one mixed column with $F\ne0$, and one with $G\ne0$. At least two of these three possibilities occur.

For an added row write $L=|X|>1$ and $R=\sqrt{L^2-1}=|Y|=|Z|$. Its original two columns each have both diagonal coefficients $2L$. For a mixed column of the $F$ kind let $A,C$ be its diagonal shifts. The $f^2$ coefficient is $(2L-1/L)(1+F/Y)$, so $F/Y>0$ by positivity of $A$. Put $r=1+|F|/R$. Formula (5) in the real proof gives
$$
2L+A=(2L-1/L)r,\qquad
2L+C=L/r+(L-1/L)r.
\tag{6}
$$
In the other kind use $G$ instead of $F$, and exchange $A,C$. These formulas do not require the presence of a pure additional column.

We claim that the original three parameters must be $\{a,1,1/a\}$ with $a>1$.

* If the additional pure column occurs, both its shifts are $-1/L$ by Section 7. Its linear entries therefore have parameters $L$ and $1/L$, with the largest parameter $L$. Its exceptional entry has parameter $b$ with $b-1/L=1/b-1/L$, so $b=1$. Here $a=L$.
* Otherwise there are two mixed columns of opposite kinds, and two added rows. Denote their original three parameters by $a,b,c$ temporarily. Write $A_1,C_1$ for the shifts of the $F$ column and $A_2,C_2$ for the $G$ column. The two added rows have different $L$, since $F/Y,G/Z>0$ fix the signs of both $Y,Z$ and $XYZ>0$ then fixes the sign of $X$. Repetition of $L$ would therefore give identical original squares by (5). By the first part of (6)
$$
\frac{A_1 L+1}{|F|}=\frac{C_2 L+1}{|G|}
$$
at two different $L$. Thus $|F|=|G|$ and $A_1=C_2$. Comparing the coefficients in (4) and its inverted counterpart gives
$$
F^2=\prod_{\{i,j\}}\left(1+\frac1{\lambda_i\lambda_j}\right),
\qquad G^2=\prod_{\{i,j\}}(1+\lambda_i\lambda_j),
$$
where the products are over the three unordered pairs. Consequently $abc=1$. Now $A_1=C_2$ gives $1/a+1/b+1/c=a+b+c$. The monic cubic of the three parameters has 1 as a root, proving the claim.

Set $S=a+2+1/a$. In either case choose a mixed column, exchanging $f,g$ if needed. Equation (4) gives $A=S+1,\ C=1,\ F^2=2S$. Substituting $r=(2L^2+(S+1)L)/(2L^2-1)$ into (6) and using $r=1+|F|/R$ yields
$$
p=-4L^3+L^2 S^2-5L^2-2LS-S^2-S+1=0,
$$
$$
q=((S+1)L+1)^2(L^2-1)-2S(2L^2-1)^2=0.
$$

If the additional pure column occurs, $a=L$. Substitution gives
$$
L^2p=(L+1)(L^2-2L-1)(L^3+L^2+2L+1).
$$
The only root above one is $1+\sqrt2$.

If both columns are mixed and no additional pure column occurs, the two distinct $L$ would have to give the same $S$. But $q-L^2p=0$ implies
$$
S=\frac{2L^3+3L^2+2L+1}{3L^2-2L-2},
$$
since the numerator is positive and $2L^2-1\ne0$. Substitution into $p$ gives
$$
(3L^2-2L-2)^2p=(L-5)(L+1)(2L^2-1)^2(L^2-2L-1).
$$
The two possible values above one are 5 and $1+\sqrt2$, giving different $S$, respectively $16/3$ and $2+2\sqrt2$. Thus the case without an additional pure column is impossible.


## 5. A real four-by-five family

We first give the surviving family. Let
$$
a=1+\sqrt2,\quad b=1/a,\quad R=\sqrt{2a},\qquad
f=u^2-v^2,\quad g=2uv,\quad h=u^2+v^2.
$$
Thus $h^2=f^2+g^2$, $a-b=2$ and $a^2=2a+1$. Take the four row labels
$$
A_\lambda=\lambda f^2+\lambda^{-1}g^2\quad(\lambda=a,1,b),
\qquad A_*=2a(h^2+fg)+2R(f+g)h,
$$
and five column labels
$$
2fg,\quad -2fg,\quad -b h^2,\quad
a^2 f^2+g^2+4\sqrt a\,fh,\quad f^2+a^2g^2+4\sqrt a\,gh.
$$
For each of the first three rows the first two roots are $\sqrt\lambda f\pm g/\sqrt\lambda$. In the third column they are $\sqrt2 f,\sqrt{1-b}\,h,\sqrt2 g$ in row order. For the last two columns put $z=\sqrt{1+1/\lambda}$ and $w=\sqrt{1+\lambda}$. The roots are
$$
\frac{2\sqrt a}{z} f+zh,\qquad \frac{2\sqrt a}{w}g+wh.
$$
In the last row use
$$
\sqrt{a+1}(f+g)+\sqrt{a-1}\,h,\quad
\sqrt{a-1}(f+g)+\sqrt{a+1}\,h,\quad
\sqrt a(f+g)+\sqrt2\,h,\quad
af+g+Rh,\quad f+ag+Rh.
$$
Squaring verifies all twenty entries. The labels are distinct on each side by comparison in the basis $f^2,fg,g^2,fh,gh$, and the roots span all three quadratic directions. This family cannot yield a rational numerical grid by any positive rescaling at a nonzero real parameter pair. Indeed the three squares in its third column include $2f^2,2g^2$ with sum $2h^2$, while the other one is $(1-b)h^2$ with an irrational ratio to that sum.

## 6. Uniqueness up to the stated equivalences

In the remaining case we have an additional pure column, $L=a=1+\sqrt2$ and $R=\sqrt{2a}$. The normalized forms $f,g,h$ with $h^2=f^2+g^2$ and coprime $f,g$ can be written as in Section 5 after a real linear parameter change. Indeed $h$ has no real projective zero, so choose it positive. Then $(h+f)/2,(h-f)/2$ are coprime nonnegative quadratics with product $(g/2)^2$. They are squares of independent linear forms, which can be used as $u,v$ with signs chosen to give $g=2uv$.

With four rows and five columns both mixed columns occur. Their cross coefficients $F,G$ have absolute value $2\sqrt a$. Take their signs positive by changing the signs of $f,g$, interchanging the first two columns if needed. The signs in (6) force $Y=Z=R$, hence $X=a$. Equation (5) now gives exactly the fourth row of Section 5. All other squares are determined by (1) and the displayed column shifts.

With five rows and four columns, interchange $f,g$ if necessary so the mixed column is the $F$ kind and choose signs as above. The two added rows have $Y=R$, $Z=\pm R$, $X=\pm a$ with matching signs. Both possibilities must occur or the rows would coincide. Their row labels are
$$
2a h^2\pm2a fg+2R f h\pm2R gh.
$$
This is the transpose of the same family. To check it, in Section 5 substitute
$$
f_{\rm old}=(f+g)/\sqrt2,\qquad g_{\rm old}=(f-g)/\sqrt2,\qquad h_{\rm old}=h.
$$
Subtract $\sqrt2\,h^2$ from the old row labels and add it to the old column labels, preserving all sums. The old row labels become the four column shifts $2fg,-bh^2,-2fg,a^2 f^2+g^2+4\sqrt a\,fh$ in order. The old column labels give the three original rows and the two displayed added rows, up to permutation. The substituted forms still parametrize the same conic and so again arise by a real linear change of parameters. This proves the classification, and the irrational ratio in Section 5 proves the assertion about rational specializations. $\square$


## 7. Other sizes and more parameters

A nonproportional real four-by-six grid of this degree is impossible. Otherwise its first five columns are nonproportional by the exclusion of three proportional roots. Use the classification and the orientation of Section 5. On the first three rows the two initial columns have (1), and the other three already include the unique additional pure column and one of each mixed kind. The fourth row then forbids the opposite sign in either mixed kind by Section 7 of [Quadratics.md](Quadratics.md). There is no place for a sixth column.

The degree-at-most-two obstructions also hold for polynomial roots in more parameters, over the same base field. Restrict to a generic affine line and homogenize. A line through two points of nonproportional evaluation vectors preserves nonproportionality, and the points can be chosen away from the finite collection of proper zero loci of label differences. For larger sizes the conclusions apply by taking subgrids. Together with [ThreeBySeven.md](ThreeBySeven.md) this gives the following largest column counts for nonproportional families of quadratic roots.

|Number of rows|Rational coefficients|Real coefficients|
|---|---:|---:|
|3|7|7|
|4|4|5|
|5|3|4|
|6 or 7|3|3|

The constructions for the lower bounds are Lagrange's four-by-four grid, the real four-by-five family and the integer three-by-seven family, with transposition or deletion as needed.
