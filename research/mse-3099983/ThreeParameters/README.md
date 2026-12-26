# A three-dimensional family of four-by-five grids of distinct squares

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Theorem.** Write the twenty sums of a four-by-five square-additive grid in a fixed row and column order, and divide them by the first sum. Among the resulting normalized arrays from nonnegative integer labels with twenty different positive square sums there is a subset whose Zariski closure has dimension **three**.

In particular the dimension persists after forgetting the order of the rows and columns. Translation preserving the sums and common scaling have already been removed. The proof gives three recoverable parameters $u,v,z$ and shows that no nonzero polynomial in them vanishes at all our successful rational choices.

[Andrew Bremner (2019)](https://doi.org/10.1142/S1793042119500581) proved infinitude for four common factor differences of four integers. This gives four-by-five square-additive grids by $d^2+4ab=(a+b)^2$ when $d=|a-b|$. See also [Choudhry (2025), §§5–6](https://arxiv.org/pdf/2508.07806) on parametric grids and the question of larger sizes. We prove a dimension lower bound for four by five. We do not settle the five-by-five question.

## 1. Parameters and the remaining square

Use the construction proved in [Symmetry.md](Symmetry.md). The rational slopes satisfy
$$
L^2=1-uv,\qquad X^2=1+u^2,\qquad Y^2=1+v^2,\qquad uvL(u+v)\ne0.
$$
Write
$$
m=\frac{u+v}{L^2},\quad A=\frac{XY}{L^2},\quad C=\frac{Y}{L},\quad D=\frac{X}{L},\quad r=\frac vm.
$$
For a parameter $z$ take
$$
f=z^2-2Lz+r,\qquad g=z^2-r,\qquad h=-Lz^2+2rz-Lr,\qquad
J=\frac{Xf}{umL}-\frac{Yg}{vmL}+\frac{Lh}{uv}.
$$
The rows are $f^2,g^2,h^2,J^2$ and the columns in order are
$$
0,\quad P_+=\frac{f^2+g^2+2Afg}{m^2},\quad
Q_+=\frac{f^2+h^2+2Xfh}{u^2},\quad
W_-=\frac{g^2+h^2-2Ygh}{v^2},\quad
P_-=\frac{f^2+g^2-2Afg}{m^2}.
$$
The first nineteen sums in row order are squares. The last condition is that $R(z)$ be a square, where
$$
R(z)=J(z)^2+P_-(z).
$$
A successful rational specialization gives an integer grid by scaling all labels by a square clearing denominators, subtracting the minimum row from every row and adding it to every column. The columns then equal entries in the minimizing row and are nonnegative. None of these operations changes the normalized array.

## 2. Tangent recurrence and dense rational slopes

On a cubic $y^2=x^3+p x^2+q x+r_0$ use
$$
s=\frac{3x^2+2px+q}{2y},\qquad x'=s^2-p-2x,\qquad y'=s(x-x')-y.
$$
When $y\ne0$, substitution of the tangent line in the cubic leaves the double root $x$ and third root $x'$. Reflection gives the displayed point. Let $\nu$ denote the exponent of 2. If the coefficients are 2-integral and $\nu(x)<0$, then
$$
\nu(y)=3\nu(x)/2,\qquad \nu(s)=\nu(x)/2-1,\qquad \nu(x')=\nu(x)-2.
$$
Indeed $x^3$ and $3x^2$ respectively have strictly least valuation in the cubic and the tangent numerator. Then $s^2$ has strictly least valuation in $x'$.

Take $u=2t/(1-t^2)$ and $X=(1+t^2)/(1-t^2)$ for positive even integers $t$. These give infinitely many $u$, each with $k=\nu(u)\ge2$. On
$$
y^2=x^3+4x^2-4u^2x
$$
start at $(u^2,u^3)$. The first tangent slope $(3u^2+4)/(2u)$ has valuation $1-k$, so the next abscissa has valuation $2-2k<0$. Subsequent valuations decrease by two. At each such point set
$$
v=u/x-x/(4u),\qquad Y=u/x+x/(4u),\qquad L=y/(2x).
$$
These satisfy both remaining square identities. The valuation $\nu(v)=\nu(x)-k-2$ gives infinitely many $v$ for each of the infinitely many $u$. This proves Zariski density in the $(u,v)$ plane, by the univariate root bound applied twice.

For clarity, work over
$$
K=\mathbb Q(u,v)(L,X,Y)
$$
with $u,v$ now independent variables. The three radicands are distinct irreducible polynomials in $\mathbb Q[u,v]$, hence independent modulo squares of rational functions. The extension has degree eight with all sign changes. Indeed if an element of a field becomes a square after adjoining $\sqrt a$, comparing the cross term of $(b+c\sqrt a)^2$ shows that it or its quotient by $a$ was a square in the original field. Iterating proves the degree assertion.

Consequently any finite list of nonzero expressions in $K$ can be kept defined and nonzero at rational slopes. Clear denominators and multiply the required nonzero factors over the eight conjugates. This gives a nonzero polynomial in $u,v$, and the rational choices just constructed avoid its zero set on a dense subset.

## 3. Infinitely many last parameters over the slope field

We now construct infinitely many different $z\in K$ for which $R(z)$ is a square in $K$. Two starting points arise when $P_-=0$. Put
$$
F_\pm=A\pm m,\qquad H_\pm=(CF_\pm-D)/m,\qquad
z_\pm=\frac{H_\pm-L}{F_\pm-1}.
$$
Since $A^2-m^2=1$, the triples $(F_\pm,1,H_\pm)$ lie on $mh^2=vf^2+ug^2$ and satisfy $P_-=0$. For instance the identity
$$
(CF-D)^2=mvF^2+mu+F^2+1-2AF
$$
gives the conic equation. The parametrization in Section 1 recovers precisely these triples up to a common factor, since the inverse parameter is $(h-Lg)/(f-g)$. Hence $R(z_\pm)=J(z_\pm)^2$.

Put $T=1/(z-z_+)$ and write
$$
T^4 R(z_++1/T)=a^2T^4+bT^3+cT^2+dT+e,\qquad a=J(z_+).
$$
For an ordinate $w$ whose square is this polynomial, set
$$
\beta=\frac{b}{2a},\qquad
\gamma=\frac{c-\beta^2}{2a},\qquad
\delta=d-2\beta\gamma,
$$
$$
x=2a(w+aT^2+\beta T+\gamma),\qquad
y=2axT+\beta x+a\delta.
$$
Completing the square gives
$$
y^2=x^3+(\beta^2-4a\gamma)x^2+
\big(2a\beta\delta+4a^2(\gamma^2-e)\big)x+a^2\delta^2.
$$
For $ax\ne0$ these formulas invert by first recovering $T=(y-\beta x-a\delta)/(2ax)$, then $w$. Start on this cubic with the point coming from
$$
T=1/(z_--z_+),\qquad w=-T^2 J(z_-)
$$
and apply the tangent recurrence of Section 2.

To see that the recurrence is defined indefinitely in $K$ and has distinct abscissae, **one specialization** suffices. Use the Lagrange slopes
$$
(u,v,L,X,Y)=(63/16,-5/12,13/8,65/16,13/12).
$$
Direct substitution gives $z_+=-1,\ z_-=5$ and
$$
(a,b,c,d,e)=
(63/16,-7371/128,19521/256,-4911/112,1969/196).
$$
In the rescaled coordinates $\bar x=(16/3)^2x,\ \bar y=(16/3)^3y$ the cubic and starting point are
$$
\bar y^2=\bar x^3+225\bar x^2-12400\bar x+920^2,\qquad
(\bar x_0,\bar y_0)=(-81,1672).
$$
The change of scale commutes with the tangent rule. Its first slope here has odd numerator before division by $2\cdot1672$, hence valuation $-4$. The next abscissa has valuation $-8$ and every following step lowers this by two. All denominators in the recurrence are thus nonzero at this specialization, and all abscissae are distinct there. These conclusions hold over $K$ as well.

For any fixed $T$ there are at most two ordinates $w$ and hence at most two abscissae $x$. We therefore get infinitely many distinct nonzero $T$, giving distinct $z=z_++1/T$ with $R(z)=(w/T^2)^2$ over $K$.

## 4. Distinct entries and dimension

No sum vanishes identically and no two sums are identically equal. At the Lagrange slopes and $z=-3/31$ the primitive positive roots after sorting are
$$
\begin{pmatrix}
600&8024&11976&13476&19524\\
8232&11480&14520&15780&21180\\
16968&18760&20760&21660&25860\\
29157&30235&31515&32115&35085
\end{pmatrix}.
$$
Let $\Delta$ be the product of the sums and all their pairwise differences. This is a nonzero polynomial in $K[z]$. For any nonzero $G\in K[z]$, all but finitely many of the distinct $z$ from Section 3 avoid $\Delta G=0$. Choose one, and then use Section 2 to specialize its coefficients and the square root of $R$ at rational slopes, keeping all denominators and $\Delta G$ nonzero. This proves density of the successful parameters on the three-dimensional parameter space. It also ensures twenty positive distinct integer squares after clearing denominators.

Finally the parameters are recoverable up to finite choices from the normalized array. Choose signed roots as in [Symmetry.md](Symmetry.md). Denote the roots in column $Q_+$ on rows $f,h$ by $f_Q,h_Q$ and those in column $W_-$ on rows $g,h$ by $g_W,h_W$. Then
$$
u=\frac{f h_Q+h f_Q}{Q_+},\qquad
v=\frac{g h_W-h g_W}{W_-},\qquad
z=\frac{h-Lg}{f-g}.
$$
Here $Q_+$ and $W_-$ are column differences from the zero column. All three expressions are unchanged by a common scaling of roots and the corresponding square scaling of column differences. Thus adjoining finitely many square roots to the field generated by the normalized sums recovers $u,v$, then $L,X,Y$, and finally $z$. The field of the normalized sums has transcendence degree three. Equivalently, the image closure has dimension three. A finite set of row and column permutations does not affect the dimension. $\square$

[Density checks](density.py) use the Python standard library and [symmetry.py](symmetry.py). They verify the displayed specialization, recurrence identities at sample parameters, recovery formulas and another numerical example. The proof of density is the algebraic argument above.

## Reproduction

Run `python -B symmetry.py` and `python -B density.py` with assertions enabled to reproduce the concrete grids. The optional [symbolic check](identities.py) uses SymPy (tested with 1.13.1). Run `python -B identities.py` to verify the conic, signed roots of the six nonzero columns, transpose involution and quartic transformation as polynomial identities. The [earlier standalone Lean proof](https://github.com/Valdemar1703/open-math-agents/tree/7f835e93df1d0c80669951a7881f72d8db0a35d6/research/mse-3099983/FourByFive/) gives infinitude of the four-by-five shapes. The dimension argument in this note is on paper.
