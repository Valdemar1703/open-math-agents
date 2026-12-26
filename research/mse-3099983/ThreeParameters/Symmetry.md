# A symmetric four-by-four core and opposite extensions

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

This gives an explicit family of four-by-four square-additive grids with three candidate rows and three candidate columns. Adjoining one of each to obtain **five by five** reduces to three rational square tests and inequalities. The construction also gives two four-by-six examples. We have no five-by-five solution or necessity claim.

Here square-additive means that the entries are sums of a row label and a column label. We allow rational labels of either sign with rational square roots of all the entries. To obtain nonnegative integers, multiply the labels by a common square to clear denominators and translate the least row to zero, adding its previous value to each column. The columns are then squares. Divide all the roots by their gcd if primitive scaling is desired.

## Three rows with seven columns

Choose rational $u,v,L,X,Y$ satisfying
$$
L^2=1-uv,\qquad X^2=1+u^2,\qquad Y^2=1+v^2,\qquad uvL(u+v)\ne0.
$$
Write
$$
m=\frac{u+v}{L^2},\qquad A=\frac{XY}{L^2},\qquad C=\frac{Y}{L},\qquad D=\frac{X}{L}.
$$
Then $A^2=1+m^2,\ C^2=1+mv,\ D^2=1+mu$ and $CD=A$.
Take a rational point
$$
m h^2=v f^2+u g^2.
$$
For example, with $r=v/m$ one may set
$$
f=z^2-2Lz+r,\qquad g=z^2-r,\qquad h=-Lz^2+2rz-Lr.
$$
Use row labels $f^2,g^2,h^2$. The column labels are zero and
$$
P_\pm=\frac{f^2+g^2\pm2Afg}{m^2},\qquad
Q_\pm=\frac{f^2+h^2\pm2Xfh}{u^2},\qquad
W_\pm=\frac{g^2+h^2\pm2Ygh}{v^2}.
$$
Here are the signed square roots, with one column for each sign in the last three positions.
$$
\begin{pmatrix}
 f & (Af\pm g)/m & (Xf\pm h)/u & (Lg\pm Ch)/v\\
 g & (f\pm Ag)/m & (Lf\pm Dh)/u & (Yg\pm h)/v\\
 h & (Cf\pm Dg)/m & (f\pm Xh)/u & (g\pm Yh)/v
\end{pmatrix}.
$$
Squaring gives the assertion using the conic equation. For instance $m^2 h^2+f^2+g^2=C^2 f^2+D^2g^2$. This extends the construction behind [ThreeBySeven.md](https://github.com/Valdemar1703/open-math-agents/blob/b1397072b4935e74852672c5f4f6a7449d68515c/research/mse-3099983/QuadraticGrids/ThreeBySeven.md).

## Fourth row and transpose

Put
$$
a=\frac{Xf}{umL},\qquad b=-\frac{Yg}{vmL},\qquad c=\frac{Lh}{uv},\qquad J=a+b+c.
$$
Use $J^2$ for the fourth row. Its roots on $0,P_+,Q_+,W_-$ are
$$
J,\qquad L(a+b)+c/L,\qquad C(a+c)+b/C,\qquad D(b+c)+a/D.
$$
Indeed, the second root squared minus $J^2$ is
$$
-uv(a+b)^2+uv\,c^2/L^2
=\frac{m^2h^2-(vXf-uYg)^2/L^2}{uvm^2}=P_+.
$$
The next two differences are $mv((a+c)^2-b^2/C^2)$ and $mu((b+c)^2-a^2/D^2)$, equal to $Q_+$ and $W_-$ after substituting $mh^2=vf^2+ug^2$.

Now set $(f',g',h')$ equal to the negative of the last root, then the third and second roots in that display. Explicitly
$$
\begin{pmatrix}f'\\g'\\h'\end{pmatrix}
=\frac{1}{uvm}
\begin{pmatrix}
-v&uA&-mX\\
vA&-u&mY\\
vX&-uY&m
\end{pmatrix}
\begin{pmatrix}f\\g\\h\end{pmatrix}.
$$
This linear map is an involution. It preserves $vf^2+ug^2-mh^2$, and $J'=-J$. To check the first two claims, let $M$ be the displayed matrix before division by $uvm$ and put $H=\operatorname{diag}(v,u,-m)$. Then $HM$ is symmetric and $M^2=(uvm)^2 I$, by the parameter identities. For the third claim multiply the row vector $(vX,-uY,mL^2)$ by $M$, obtaining $-uvm$ times the same vector.

In particular the primed triple is again on the conic. Its first three row labels are $J^2+W_-,J^2+Q_+,J^2+P_+$. Applying the involution twice gives
$$
W'_-=f^2-J^2,\qquad Q'_+=g^2-J^2,\qquad P'_+=h^2-J^2.
$$
Thus the primed four-by-four core is the transpose up to translation and permutations.

## Three tests for a five-by-five example

Choose
$$
e\in\{P_-,Q_-,W_+\},\qquad
d\in\{J^2+P'_-,J^2+Q'_-,J^2+W'_+\}.
$$
Use the row and column labels
$$
\{f^2,g^2,h^2,J^2,d\},\qquad \{0,P_+,Q_+,W_-,e\}.
$$
Require five different values in each set. By the first table, the first three sums in column $e$ are squares. By the primed table, $d+P_+,d+Q_+,d+W_-$ are squares as well. Thus the grid works if and only if
$$
\boxed{J^2+e,\quad d,\quad d+e\text{ are rational squares}.}
$$
This criterion applies within the indicated family. Alternatively, checking two or three of $J^2+P_-,J^2+Q_-,J^2+W_+$ allows extension to six or seven columns, subject to distinct labels.

## Two examples with six columns

An especially simple subfamily has $S^2=5L^2-1$. Put $B=4L^2-1$ and $k=2L^2-1$, and take
$$
u=\frac{2L^3-kS}{B},\quad v=\frac{2L^3+kS}{B},\quad
X=\frac{L(2LS-k)}{B},\quad Y=\frac{L(2LS+k)}{B}.
$$
Use only parameters with the required nonvanishing. Substitution verifies the parameter identities and gives $m=4L/B$. This choice gives a coincidence at $z=\infty$. The leading triple $(1,1,-L)$ has $J=-1$, so three row labels coincide there. We seek other, nondegenerate, parameter values.

In each of the following examples use the columns $0,P_+,Q_+,W_-,P_-,Q_-$. The arrays display the positive integer roots after primitive scaling and sorting.
For $(L,S,z)=(5/2,11/2,-3453/3230)$ they are
$$
\begin{pmatrix}
3571245&7107795&9027885&18097515&57845355&65042517\\
9109080&10988280&12317640&19943460&58449180&65580108\\
15207320&16402120&17320840&23367260&59704220&66701108\\
50055480&50431320&50737560&53106660&76412580&81995892
\end{pmatrix}.
$$
For $(L,S,z)=(17/22,31/22,-721/1210)$ they are
$$
\begin{pmatrix}
443751&5724257&9861663&10834593&15954279&81874023\\
4522056&7281428&10839948&11732028&16576824&81997608\\
14334264&15428588&17393292&17962812&21443256&83118168\\
23036904&23733292&25055028&25453692&28018584&85052088
\end{pmatrix}.
$$
All 24 roots in each grid are distinct. These examples differ from each other and from the 71 shapes in [Egense's table](https://www.thomas-egense.dk/math/constructing_magic_squares_of_squares_from_mols.html) after normalization. We make no general priority claim. Neither example supplies the seventh column or any of the three indicated fifth rows at its displayed parameters. Run [symmetry.py](symmetry.py) for exact arithmetic checks of both constructions. This is a paper calculation, with no Lean certification.

## Explicit extensions of Lagrange's four-by-four array

Let $a_i,b_j$ be the two quadruples of Jean Lagrange printed in [Choudhry, equation (1.1)](https://arxiv.org/pdf/2508.07806), with $p,q$ in place of the two arguments there. In particular $b_1=0$. Define
$$
U=3p^2+15pq+17q^2,\quad V=6p^2+22pq+21q^2,\quad T=24p^2+78pq+59q^2.
$$
Three candidate additional columns are
$$
b_5=720UV,\quad b_6=b_4+\frac{14976}{25}VT,\quad
b_7=b_2+\frac{33280}{441}UT.
$$
All their sums with $a_1,a_3,a_4$ are automatically squares. Thus each one needs only its sum with $a_2$ tested, as well as distinct labels.

To verify this directly in our family, set
$$
(u,v,L,X,Y)=(63/16,-5/12,13/8,65/16,13/12),
\qquad (f,g,h)=(-2520U,840V,315T).
$$
The conic equation holds, and the four row labels in our core are $105^2(a_i+b_3)$ in index order $(3,4,1,2)$. The column labels $0,P_+,Q_+,W_-,P_-,Q_-,W_+$ are $105^2(b_j-b_3)$ in index order $(3,1,2,4,5,7,6)$. These are homogeneous quartic identities. Equivalently, the three basic quadratic forms of [ThreeBySeven.md](https://github.com/Valdemar1703/open-math-agents/blob/b1397072b4935e74852672c5f4f6a7449d68515c/research/mse-3099983/QuadraticGrids/ThreeBySeven.md) evaluated at $(p+q,-p-2q)$ are $-2U,V,T$.

In particular
$$
a_2+b_5=36\big((p^2+13pq+16q^2)^2+20UV\big).
$$
The quartic in parentheses is the one used for the infinite four-by-five construction, after the displayed change of variables. At $(p,q)=(-236,265)$ the sums of both $b_5$ and $b_6$ with $a_2$ are squares, giving exactly the first four-by-six array above. The sum $a_2+b_7$ is not a square.
