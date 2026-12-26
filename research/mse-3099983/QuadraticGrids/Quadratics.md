# Quadratic parametrizations stop before five by five

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Theorem.** Let $q_{ij}$, $1\le i,j\le5$, be real homogeneous binary quadratic forms. Suppose
$$
q_{ij}^2=a_i+b_j
$$
with distinct $a_i$ and distinct $b_j$ (equivalently, each row and each column has five different squared forms, and all additive rectangle identities hold). Then all 25 forms $q_{ij}$ are constant multiples of one form.

This excludes any varying shape of five-by-five square-additive grid parametrized by polynomial roots of degree at most two, by homogenizing. The same applies with a common denominator cleared first. The analogous four-by-four assertion is false, as shown by Lagrange's example in [Choudhry (2025), equation (1.1)](https://arxiv.org/pdf/2508.07806). The theorem does not exclude an individual numerical solution to [Math.SE 3099983](https://math.stackexchange.com/questions/3099983) or parametrizations of higher degree. The proof below uses no numerical search.

## 1. Two preliminary observations

Assume a counterexample. No three roots in one row or column can be multiples of the same form $H\ne0$, even allowing a zero multiple. Indeed, divide these three columns by $H$ and work with rational functions of one variable. In every row we obtain three squares $X+c_1,X+c_2,X+c_3$ for distinct constants $c_j$. This forces $X$ constant. To see it, if $X$ were nonconstant and $Y$ the product of the three roots, the nonzero rational differential $dX/Y$ would have no poles on the complex projective line. At a pole of $X$ of order $m$, or at a zero of one of the $X+c_j$ of order $m$, its order is $m/2-1\ge0$, as $m$ is even. Elsewhere it is regular. A rational differential without finite poles is a polynomial times $dt$, so if nonzero it has a pole at infinity. This proves constancy and makes the three entire columns multiples of $H$. Applying the argument in the other direction gives the contradiction.

We shall also use the following elementary fact. Let $f,g$ be independent forms of the same degree. Then $f^2,fg,g^2$ are independent, since $f/g$ is nonconstant. If the first two columns of a three-row subgrid have roots
$$
c_r f+c_r^{-1}g,\qquad c_r f-c_r^{-1}g,\qquad r=1,2,3,
\tag{1}
$$
put $\lambda_r=c_r^2$. The three $\lambda_r$ are positive and distinct. There is no further column with all three roots in the plane $\langle f,g\rangle$. Its squares would be
$$
(\lambda_r+A)f^2+2Bfg+(\lambda_r^{-1}+C)g^2 .
$$
Thus $(\lambda_r+A)(\lambda_r^{-1}+C)=B^2$ at three distinct values. Multiplication by $\lambda_r$ gives a quadratic identity, forcing $A=C=0$ and $B=\pm1$, an old column.

In particular no three-by-three subgrid can have every root in the same two-dimensional space of forms. The common difference of the first two squares in each row is a product of two linear expressions in $f,g$. If they are proportional, both original columns have three proportional roots, already excluded. Otherwise choose a new basis so the difference is $4fg$. Factoring in the two formal variables $f,g$ gives (1), allowing sign changes of the roots.

## 2. A repeated pair of columns is forced

Write $v$ for the coefficient column of a binary quadratic in the basis $(u^2,uv,v^2)$. The map from symmetric three-by-three matrices to quartics by evaluation on that basis has kernel $\mathbb R J$, with $J$ the nonsingular symmetric matrix for the relation $(uv)^2-u^2v^2$. The square of the quadratic comes from $P(v)=vv^\top$. Define
$$
\tau(v)=\tfrac13\operatorname{tr}(J^{-1}P(v)),\qquad
K(v)=P(v)-\tau(v)J.
$$

Write $\tau_{ij},K_{ij},P_{ij}$ for these objects on $q_{ij}$. The rectangle identities hold exactly for the $K_{ij}$, since subtracting the trace part kills the kernel. For fixed rows $i,k$ the matrix $K=K_{ij}-K_{kj}$ is independent of $j$, and
$$
P_{ij}-P_{kj}=K+(\tau_{ij}-\tau_{kj})J
$$
has rank at most two. Thus the five differences $\tau_{ij}-\tau_{kj}$ take at most three values. They are roots of the cubic $\det(K+tJ)$, whose quadratic coefficient vanishes by $\operatorname{tr}(J^{-1}K)=0$. If there are three values they sum to zero. The same holds with rows and columns exchanged.

We claim that, after transposing if necessary, some pair of columns has the **same difference of the matrices $P$ on three rows**. Suppose otherwise. On either side, the five differences of $\tau$ belonging to any pair must then have multiplicities $2,2,1$. Choose a base row and two others. Call their two sequences of differences from the base row $A$ and $B$. Each of $A,B,A-B$ has three distinct values of sum zero, with those multiplicities. All five ordered pairs $(A_j,B_j)$ are distinct, since a repetition would give the forbidden three rows on the corresponding two columns.

View those five ordered pairs as edges of a bipartite graph on the three values of $A$ and the three of $B$. Both degree lists are $2,2,1$, so there is either a path of length five or a four-cycle and a separate edge. On a four-cycle the four differences have at least three values. To have only three, two opposite edges must have equal difference, say $m$. The three values are then $m,m+t,m-t$ and their sum forces $m=0$. Thus the two values on each side of the cycle have equal sum. The two unused values coincide by the zero-sum property, giving a third zero difference, impossible.

In path order write
$$
A=(a,b,b,c,c),\qquad B=(d,d,e,e,f).
$$
The sum of all five entries in a sequence is the negative of its singleton value. Hence the singleton of $A-B$ is $a-f$. Adjacent differences cannot be equal. The singleton cannot be in position 1 or 5 since that would give $d=f$ or $c=a$. If in position 2, positions $1,4$ and $3,5$ must be paired. Then
$$
d-e=a-c,\quad e-f=b-c,\quad d-f=b-a,
$$
which give $a=c$. Position 4 is the same after reversing the path and exchanging its two sides. With singleton in position 3, pairing $1,5$ and $2,4$ gives $d-f=a-c$, $d-e=b-c$, $e-f=b-a$, forcing $a=b$. Therefore the pairs are $1,4$ and $2,5$. Their equalities and the two zero sums give
$$
(d,e,f)=(-c,-a,-b).
$$
Consequently the two value sets are negatives of each other and **no column has $B_j=-A_j$**.

Holding the base row fixed, each of the four other value sets must be the negative of each of the other three. All are therefore the same set $\{-h,0,h\}$ with $h>0$. In each column at most one of the four differences is zero, and opposite signs cannot both occur. At least three of those rows have equal $\tau$ there. Using one as the new base gives two zeros in the same column, a contradiction. This proves the claim.

## 3. Normal form for the three rows

Choose the repeated difference on rows 1 through 3 and columns 1 and 2. It cannot have rank one. In that case the two root vectors in each row would be dependent and all six would belong to its image line, contrary to Section 1. The difference is nonzero and of rank two. Its image is therefore the same plane of quadratic forms in each of the three rows. Factoring in that plane as in Section 1 again gives (1).

Suppose first that $f,g$ share a linear factor $\ell$, so $f=\ell F$, $g=\ell G$ for independent linear forms $F,G$. For any additional column its three roots $z_r$ have squares equal modulo $\ell^2$. They cannot all be divisible by $\ell$ by Section 1. None is divisible by $\ell$, and after sign changes they are equal modulo $\ell^2$, by factoring their square differences. Thus each $z_r-z_s$ is a nonzero constant times $\ell^2$. Since
$$
z_r^2-z_s^2=\ell^2\big((\lambda_r-\lambda_s)F^2+
(\lambda_r^{-1}-\lambda_s^{-1})G^2\big),
$$
every $z_r+z_s$, and hence every $z_r$, lies in $\langle F^2,G^2\rangle$. So does $\ell^2$, forcing $\ell$ proportional to $F$ or $G$. Interchanging them and rescaling if needed, take $f=F^2,g=FG$. The roots have the form $\alpha_r F^2+\beta G^2$ for a common $\beta\ne0$. Matching differences gives $\alpha_r^2=\lambda_r+A$ and $2\alpha_r\beta=\lambda_r^{-1}+C$. The three $\lambda_r$ are roots of
$$
4\beta^2 X^3+(4\beta^2 A-C^2)X^2-2CX-1.
$$
The fixed constant term and three roots determine this cubic, hence $\beta^2,A,C$ and the entire column of squares. There is room for at most one additional column. This rules out a common factor.

Complete $f,g$ to a basis of the quadratic forms. The coefficient of the square of the third basis element in the kernel relation is nonzero. Indeed, its vanishing says that the functional annihilating $f,g$ is isotropic for $J$. In the initial coordinates a nonzero such functional satisfies $x_2^2=x_1x_3$ and is proportional to evaluation at a real projective point, a common zero of $f,g$. Completing the square gives a third basis form $h$ with
$$
h^2=D(f,g)=d_2 f^2+2d_1 fg+d_0 g^2,\qquad d_1^2-d_2d_0\ne0.
\tag{2}
$$
Nonsingularity follows from that of $J$. Now $f^2,fg,g^2,fh,gh$ form a basis for quartics.

## 4. The possible additional columns

On the three rows of (1), write the square in any column as
$$
(\lambda_r+A)f^2+2Bfg+(\lambda_r^{-1}+C)g^2+2Ffh+2Ggh.
\tag{3}
$$
The five capital letters depend on the column only. In the first two columns $B=\pm1$ and the other letters are zero. For a root $\alpha f+\beta g+\gamma h$ the last two coefficients require $\alpha\gamma=F,\ \beta\gamma=G$.

Call a column **pure** on these rows when $F=G=0$, so each root is in $\langle f,g\rangle$ or is a multiple of $h$. Each additional pure column must have at least one nonzero multiple of $h$ by Section 1.

In a **mixed** column, $H=\gamma^2$ is positive and takes three distinct values on the three rows, since equal $H$ would give equal squares. The $fg$ coefficient gives
$$
d_1 H^2-BH+FG=0.
$$
Therefore $d_1=B=FG=0$. Suppose $F\ne0$, so $G=0$. Its counterpart with $G\ne0$ exchanges $f,g$ and inverts the $\lambda_r$. Here $d_2d_0\ne0$. Put $t=d_2/d_0$ and write $a,b,c$ for the three $\lambda_r$. Eliminating $H$ from
$$
\lambda_r+A=F^2/H+d_2 H,\qquad \lambda_r^{-1}+C=d_0 H
$$
shows that $a,b,c$ solve
$$
C X^3+(1+AC-tC^2-d_0 F^2)X^2+(A-2tC)X-t=0 .
\tag{4}
$$
The nonzero constant term and the three roots determine this polynomial. In particular
$$
C=t/(abc),\qquad A=2tC+C(ab+bc+ca).
$$
Thus there are at most two mixed columns of this kind, differing only by the sign of $F$. When $t>0$ the shift $A$ is positive. The analogous statements hold for the other kind, with $G$ and $C$ in place of $F$ and $A$ respectively.

## 5. The case of only pure roots is impossible

Suppose for now that **every** cell of the grid has a root in $\langle f,g\rangle$ or proportional to $h$. Associate to each square its symmetric two-by-two matrix in $f,g$, using (2). The matrices are additive in rows and columns because $f^2,fg,g^2$ are independent. Each is the square of a real linear expression in $f,g$, or $sD$ for $s\ge0$, where $D$ also denotes the corresponding nonsingular matrix. Call the latter cells exceptional, including zeros. There cannot be three exceptional cells in any row or column by Section 1.

If $D$ is indefinite, take any two nonzero exceptional cells in different rows and columns. The opposite two cells in that rectangle sum to a positive multiple of $D$. They cannot both be ordinary squares by positive semidefiniteness. If one is exceptional, the other is a scalar multiple of $D$ and must also be exceptional, since an ordinary nonzero square has rank one. It follows that the rows and columns supporting nonzero exceptional cells form an entire rectangle of exceptional cells. It has at most two rows and two columns. Outside those rows we have three rows of linear squares, allowing zeros, impossible by Section 1.

Otherwise $D$ is positive definite, since $h^2$ cannot be negative definite in the independent forms $f,g$. Change basis to make $D$ the identity matrix $I$. If two exceptional cells share a row, their difference is a nonzero scalar multiple of $I$. A difference of two rank-one positive semidefinite matrices cannot be definite. A difference of a nonzero rank-one matrix and a multiple of $I$ cannot be scalar. Hence the two entire columns would be exceptional. The same applies after transposition. Thus the exceptional cells form a matching. If there are fewer than five, take three rows including an unmatched row, then three columns avoiding the at most two matched positions. This gives a forbidden three-by-three subgrid of linear squares.

Permute the columns so the five exceptional cells are on the diagonal, with entries $s_i I$. Write the matrices as $A_i+B_j$. The two off-diagonal matrices at $ij,ji$ sum to $(s_i+s_j)I$ and are nonzero rank-one positive semidefinite. Thus $s_i+s_j>0$, and each has trace $s_i+s_j$ by diagonalizing one of them. Write
$$
A_i-\tfrac12\operatorname{tr}(A_i)I=
\begin{pmatrix}x_i&y_i\\y_i&-x_i\end{pmatrix},
\qquad p_i=2(x_i,y_i).
$$
Since $A_i+B_j=A_i-A_j+s_j I$ has determinant zero, we get $\|p_i-p_j\|=s_i+s_j$ for $i\ne j$. Take a nonzero real vector $w$ solving the four linear equations $\sum w_i=\sum s_i w_i=0,\ \sum w_i p_i=0$. Then
$$
0=\sum_{i,j}w_i w_j\|p_i-p_j\|^2
  =-4\sum_i s_i^2w_i^2 .
$$
At most one $s_i$ can be zero, so $\sum w_i=0$ forces $w=0$, a contradiction.

## 6. Reduction to the diagonal relation

Suppose $d_1\ne0$. All columns are pure on the three chosen rows by Section 4. In any additional column the nonzero multiple $\gamma h$ forces $B=d_1\gamma^2\ne0$. Exactly one of the three roots can be such a multiple, since its square is determined by $B$. Let its parameter be $c$, the other two being $a,b$. The two linear squares require
$$
B^2=(a+A)(1/a+C)=(b+A)(1/b+C),
$$
so $A=abC$ and $C\ne0$ since otherwise the column is old. For a fixed exceptional row, put $s=\gamma^2$. Then
$$
A=sd_2-c,\quad B=sd_1,\quad C=sd_0-1/c.
$$
The first equality for $B^2$ is quadratic in $s$ with nonzero leading coefficient $d_1^2-d_2d_0$. There are at most two such columns for this choice of exceptional row. Thus among three additional columns at least two have different exceptional rows, hence different ratios $A/C$. Together with the original difference $4fg$, the column differences span the full three-dimensional space $\langle f^2,fg,g^2\rangle$.

In any further row the coefficients $\alpha\gamma,\beta\gamma$ are constant across all columns. If at least one is nonzero, the roots are of the form $\gamma^{-1}L+\gamma h$ for a fixed linear expression $L$ in $f,g$. Their square differences lie in the two-dimensional span of $L^2,h^2$, contradicting the preceding dimension. Thus all cells would be pure, contrary to Section 5.

We are left with $d_1=0$.

## 7. The remaining two rows

For a fixed added row the off-diagonal products $(\alpha\beta,\alpha\gamma,\beta\gamma)$ of its three root coefficients in any column have the form
$$
(X+B,Y+F,Z+G).
$$
Indeed when $d_1=0$ these products are exactly the three cross coefficients divided by two, and the column shifts are given by (3). For any three real coefficients, either at most one of the three products is nonzero, or all are nonzero and their product is positive. In the latter case the squared coefficients are recovered from the products $(x,y,z)$ by
$$
(\alpha^2,\beta^2,\gamma^2)=(xy/z,xz/y,yz/x).
\tag{5}
$$

The first two columns have products $(X\pm1,Y,Z)$, so either $Y=Z=0$ or $YZ\ne0$. If $Y=Z=0$ and there is a mixed column, its products force $X=0$, as exactly one of $F,G$ is nonzero there. Then the first two roots of the added row are in $\langle f,g\rangle$ with products $\pm1$. Their equal diagonal coefficients give another row of (1) with a new positive parameter. The mixed column would make that parameter a fourth root of (4), or of the corresponding cubic after inversion. This is impossible.

For a row with $YZ\ne0$, both $X\pm1$ have the sign of $YZ$ and $X^2>1$. Applying (5) to these two columns, the differences of the squared coefficients are
$$
2\left(Y/Z,\ Z/Y,\ -YZ/(X^2-1)\right).
$$
They must be proportional to $(d_2,d_0,-1)$, since the column difference is $4fg$. This forces $d_2,d_0>0$.

If every additional column were pure on the three original rows and both added rows had $Y=Z=0$, the whole grid would be pure, already excluded. Consequently at least one added row has $YZ\ne0$ and $d_2,d_0>0$. Replace $f,g$ by $\sqrt{d_2}f,\sqrt{d_0}g$ and multiply every grid root by $(d_2d_0)^{1/4}$. This preserves (1) with rescaled parameters and gives
$$
h^2=f^2+g^2.
$$
We use all coefficients below in this normalization.

There is at most **one** additional pure column. In it a nonzero multiple of $h$ occurs on one of the original three rows. There cannot be two, since the square difference between two of these rows has opposite signs on $f^2,g^2$. Now $B=0$, and of the other two roots one must be proportional to $f$, the other to $g$, since the parameters are distinct. Neither can be zero, as that would force both diagonal coefficients zero there, each of which can vanish on at most one row. The shift $A$ is minus the parameter at the $g$ root and $C$ is minus the reciprocal parameter at the $f$ root. Positivity on the $h$ row forces its parameter strictly between those two, with the largest parameter at the $f$ root. This determines the column.

Nor can there be two mixed columns with $F\ne0$. By Section 4 they would have opposite $F$ and identical remaining coefficients. Use an added row with $YZ\ne0$. The products are $(X,Y\pm F,Z)$ and necessarily all nonzero. The differences in the first and third squared coefficients in (5) are $2FX/Z$ and $2FZ/X$, of the same sign. But the diagonal differences must be proportional to $(1,1,-1)$. Likewise there cannot be two columns with $G\ne0$.

We therefore have exactly one pure additional column and one of each mixed kind. Both added rows must have $YZ\ne0$. For each of them we have
$$
Y^2=Z^2=X^2-1,\qquad XYZ>0.
$$
By (5) the first two columns have equal diagonal coefficients $2|X|$ on both $f^2$ and $g^2$ after substitution of $h^2=f^2+g^2$. In the additional pure column both become $2|X|-1/|X|$. Thus its known shift determines $|X|$, and hence $|Y|,|Z|$, identically on both added rows.

In the mixed column with $F\ne0$, the $f^2$ coefficient after substitution is
$$
X(Y+F)/Z+(Y+F)Z/X .
$$
This is $1+F/Y$ times its value in the additional pure column. The mixed shift $A$ is positive by (4), whereas the additional pure shift $A$ is negative. Hence $F/Y>0$. The other mixed column likewise forces $G/Z>0$. The signs of $Y,Z$, then of $X$, are fixed. The two added rows now have identical squares in the first column by (5), contrary to distinctness. This proves the theorem. $\square$
