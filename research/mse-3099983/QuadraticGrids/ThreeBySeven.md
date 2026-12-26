# Seven columns are possible and sharp for three rows of quadratic roots

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Theorem.** A square-additive grid of real homogeneous binary quadratic roots with three rows, distinct squared forms in each row and column, and at least eight columns has all its roots proportional. Seven columns are attainable with nonproportional **integer** quadratic forms.

This concerns the degree of the roots in a varying family. Three-by-$n$ numerical grids exist for arbitrary $n$, as in [Dujella and Elsholtz, Theorem 1.1](https://dujella.github.io/pdf/dujella-elsholtz01k.pdf). See also [Choudhry (2025), §§3–5](https://arxiv.org/pdf/2508.07806) for parametric constructions in nearby sizes. The proof of the bound uses the elementary lemmas in [Quadratics.md](Quadratics.md).

## Construction

Set
$$
f=2u^2-2uv-10v^2,\qquad
g=u^2+5v^2,\qquad
h=-u^2-20uv+5v^2.
$$
Then $h^2+5f^2=21g^2$. The following array displays the **roots**. Each $\pm$ stands for two columns, plus first and minus second.
$$
\begin{pmatrix}
1575f\pm630g &1260f&1300f\pm80h&3276g\pm504h\\
945f\pm1050g &840g&520f\pm200h&2184g\pm756h\\
630f\pm1575g &315h&320f\pm325h&2016g\pm819h
\end{pmatrix}.
$$
Squaring and substituting $h^2=21g^2-5f^2$ shows that in **every** column the difference of the first and second squares is $1587600f^2-705600g^2$, and the difference of the third and second squares is $-496125f^2+1378125g^2$. These expressions are distinct and nonzero. The seven squares of the second row are distinct, for instance by the numerical specialization below. Take those seven squares as column labels and the two displayed differences and zero as row labels. On specialization translate the least row to zero and add its old value to every column, so the sets are nonnegative.

The coefficients arose from (1)–(4) of [Quadratics.md](Quadratics.md), using the basis $3f,10g/3,h$, parameters $25/9,1,4/9$ and a final root multiplier of 315. The first two columns are (1). The third has the $h$ root on the last row. The next two use the two mixed shifts involving $fh$, and the last two those involving $gh$.

At $(u,v)=(7,1)$, dividing out the gcd of the integer roots and sorting gives the root matrix
$$
\begin{pmatrix}
840&6615&10584&22680&37640&63315&128520\\
18060&19215&20916&28980&41740&65835&129780\\
40740&41265&42084&46620&55460&75285&134820
\end{pmatrix}.
$$
The reduced row labels are $0,325458000,1659042000$, and the columns are the squares of the first row. The ratio of the first two squared forms in the construction is nonconstant. Consequently there are infinitely many distinct shapes even modulo translation of labels preserving sums, common scaling of squares and row or column permutations. Only finitely many projective parameter values can make any two labels on a side coincide. [grid37.py](grid37.py) verifies the polynomial identities and numerical example with standard Python.

## Upper bound

Assume a counterexample with at least eight columns. The proportional-root exclusion in Section 1 of [Quadratics.md](Quadratics.md) still works because there are three rows. Use its notation $P,K,\tau$.

Relative to the first row, the two sequences of $\tau$ differences for the other rows each have at most three values. The difference between the two sequences also has at most three values. If all ordered pairs in the columns were distinct, both sequences would need three values. The full Cartesian product of two sets of three real numbers gives at least five distinct differences, by increasing the first entry twice and decreasing the second twice. Omitting at most one pair would leave at least four differences. Thus two columns have the same ordered pair, giving a repeated pair of matrices as in Section 3 of the real proof.

Apply Sections 3 and 4 there, with the original two columns in (1). The common-factor case has at most one further column. Otherwise use the basis $f,g,h$ of that proof, with $h^2=d_2 f^2+2d_1 fg+d_0 g^2$. Write $\lambda_1,\lambda_2,\lambda_3$ for the distinct positive parameters of (1). Each additional column is either mixed, with at most two of each of the two kinds, or pure, with at least one nonzero multiple of $h$.

**If $d_1\ne0$**, there are no mixed columns. For each additional column exactly one of the three roots is a nonzero multiple of $h$, since its square determines the nonzero shift $B$ of (3). Write $c$ for the parameter of that row and $a,b$ for the other two. As in Section 6 of the real proof, $A=abC$ and
$$
A=sd_2-c,\qquad B=sd_1,\qquad C=sd_0-1/c
$$
with $s>0$. At most two columns use a given $c$ by the quadratic equation there. If two do so, the affine identity $A=abC$ must hold for both $s$, forcing $c^2=ab$. Only the middle of the three parameters can satisfy this. Hence there are at most four additional columns.

**If $d_1=0$**, put $t=d_2/d_0\ne0$. In each additional pure column $B=0$. Each root is a multiple of $f,g$ or $h$. At most two roots can be nonzero multiples of $h$, since three such roots are excluded by Section 1.

When there is exactly one nonzero $h$ multiple, the other two roots must lie one on the $f$ axis and one on the $g$ axis. Indeed a vanishing coefficient $\lambda_r+A$ or $1/\lambda_r+C$ can occur on at most one row respectively, which also rules out a zero root here. Denote the parameters at the $f,g,h$ roots by $a,b,c$. Then $a>b$, $A=-b,\ C=-1/a$, and
$$
t=\frac{a c(c-b)}{a-c}.
$$
There is at most one such column. To see this, order the three parameters as $l<m<n$. If $c=m$ then $t>0$. If $c=l$ then $t<0$ and $|t|=nl(m-l)/(n-l)<lm$. If $c=n$ then $t<0$ and $|t|=mn(n-l)/(n-m)>mn$. These alternatives are disjoint, and the ordering $a>b$ then fixes both shifts.

If there are two nonzero $h$ multiples at parameters $a,b$, subtract their two squares in the basis $f^2,g^2$. This gives $t=-ab$, fixing that pair uniquely. The remaining root is on the $f$ or $g$ axis, possibly zero. The equation $A-tC=-a+t/a$ from the $h$ row, together with $C=-1/c$ or $A=-c$ at the remaining row, gives at most two columns. Moreover $t=-ab$ excludes all mixed columns. For the $F$ kind equation (4) gives $C=t/(abc)=-1/c$, so $d_0 H=1/c+C=0$ at the remaining row, impossible for a mixed root. For the other kind interchange $f,g$ and invert the parameters.

Thus either there are at most three additional pure columns and no mixed columns, or at most one additional pure column and at most four mixed columns. In all cases there are at most seven columns in total. $\square$
