# An interval around fair bias for four masks

Let $n\ge4$ and let $Y=\sum_i w_i X_i$ be as in [the fair-bias theorem](four-center.md), with arbitrary real weights, not all zero, and at most four masks per total. Put

```math
x=\sqrt n\,\operatorname{atanh}(2p-1),\qquad r=1/n,\qquad
 J(x)=-p(1-p) H''(p)/n .
```

The two primes on H refer to p. This note proves $J(x)>0$ whenever

```math
|x|\le\min\left(\frac6{25},\sqrt{\frac{2(1/3-r)}{11}}\right).
```

In particular, at every $n\ge4$ the interval contains $|x|\le0.12$. The proof uses the sign of $J(0)$ from the earlier result. The estimate

```math
J''(0)+(8-6r)J(0)\ge 2/3-2r                                           \tag{1}
```

and its quantitative continuation below only require a partition of the masks into classes of size at most four, invariant under simultaneous complementation. Here the primes on J refer to x.

## 1. Conditional entropy and its derivatives

Give every mask the fair measure $2^{-n}$, and write $z=(2k-n)/\sqrt n$ when the selected count is k. Each fiber is uniform under this reference measure. Write $\overline f$ for the conditional average there, E for the outer fair average and M for the fiber size. Define

```math
A=\overline{e^{xz}},\quad \ell=\log(M A)-xz,\quad
 L(x)=E\,\overline{e^{xz}\ell},\quad Z(x)=E A=\cosh^n(x/\sqrt n).
```

Then $F=L/Z$ is the conditional entropy of the masks given the output at bias p. In particular $H(p)=nH_{\rm Ber}(p)-F(x)$. Both L and F are even. Set $b=\sqrt n\tanh(x/\sqrt n),\ h=1-rb^2,\ c=1-r$. By differentiating $p=(1+\tanh(x/\sqrt n))/2$ one gets

```math
J=1+\cosh^2(x/\sqrt n)\,F''+\sqrt r\,\sinh(2x/\sqrt n)\,F',
\qquad
 N:=hZJ=hZ+L''-2cbL'+(cb^2-1)L.                                       \tag{2}
```

Indeed $Z'/Z=b,\ b'=h$.

For derivatives at an arbitrary x, take the normalized weights $e^{xz}/(M A)$ in one fiber and use $m_j$ for the corresponding moments of z. Write $u=m_1,\ v=m_2-u^2,\ \kappa=m_3-3u m_2+2u^3$, and $m_4^\circ$ for the fourth centered moment. The fiber's derivative of order j in L is $\overline{e^{xz} z^j\ell}+A R_j$, where

```math
R_2=-v,\qquad
 R_4=-2m_4-u^4-m_4^\circ+3m_2^2,
```

```math
R_6=-5m_6+6u m_5+15v m_4+10\kappa^2-15m_2^3+30u^4m_2-16u^6 .       \tag{3}
```

For example, write $Q(t)=\sum_{j\ge0}m_jt^j/j!$, with $m_0=1$. These identities follow by taking $R_j=j![t^j](Q\log Q)-j m_j$ in the expansion of $A\log(M A)-xA'$ around x.

## 2. The fourth-order inequality

All moments in this section use $x=0$. We have $E m_2=1,\ E m_4=3-2r$. Write $L_j=L^{(j)}(0)$. From (2),

```math
J(0)=1+L_2-L_0,\qquad
 J''(0)=L_4-6L_2+(3+2r)L_0+6r(L_2-L_0).
```

Put $d=\log(4/M)$. Substituting (3) and $\ell=\log M$, the left side of (1) is the expectation of

```math
3m_2^2-u^4-m_4^\circ+2u^2-\tfrac43(m_2-1)-2r
       -d\,(m_4+2m_2-5+2r).                                          \tag{4}
```

We used $E(m_2-1)=0$ and $E(m_4+2m_2-5+2r)=0$.

Put $a=u^2$, so $m_2=a+v$. For $M=4$, $m_4^\circ\le7v^2/3$. To see this, write the four centered values as $s+t+w,\ s-t-w,\ -s+t-w,\ -s-t+w$. Then $v=s^2+t^2+w^2$ and $m_4^\circ=3v^2-2(s^4+t^4+w^4)$. Expression (4) is at least

```math
2a^2+6av+\tfrac23 a+\tfrac23(v-1)^2+\tfrac23-2r .
```

For $M=3$ one has $m_4^\circ=3v^2/2$ by expanding three centered values and $\kappa^2\le v(m_4^\circ-v^2)=v^3/2$ by Cauchy–Schwarz. Expand $m_4=a^2+6av+4u\kappa+m_4^\circ$ and use $4|u\kappa|\le2av+v^2$. With $0.287<d<0.288,\ r\le1/4$, (4) is bounded below by $0.78 v^2-1.91v+2.12>2/3$, after dropping nonnegative terms.

For $M=2$, $m_4^\circ=v^2,\ \kappa=0,\ 0.693<d<0.694$. Expression (4) is at least $1.30(a^2+v^2)-0.722a-2.722v+3.95>2/3$. For $M=1$, $v=0,\ d=\log4$, and the bound $0.613 a^2-2.107a+7.06>2/3$ suffices. This proves (1).

## 3. A sixth derivative bound

For **any** finite distribution of a real variable z, the polynomial (3) satisfies
$R_6\ge-(13/2)m_6$. The zero second-moment case is immediate, so scale to $m_2=1$ and put $a=u^2\in[0,1]$. The square $E[(z^3+3u(z^2-1))^2]\ge0$, with expectation now in this one distribution, gives

```math
R_6+\tfrac{13}2m_6
 \ge 3a+18a^2-16a^3+6u\kappa+10\kappa^2
       -(24a-15)(m_4-1)+\tfrac12 m_6 .
```

For $a\le5/8$ use $m_4\ge1$ and $6u\kappa+10\kappa^2\ge-0.9a$. For $5/8\le a\le1$ put $k=24a-15$. By Cauchy–Schwarz,
$(m_4-u m_3)^2\le(1-a)m_6$. Thus
$\tfrac12m_6-k(m_4-u m_3)\ge-k^2(1-a)/2$, including $a=1$. Substitute $u m_3=u\kappa+3a-2a^2$ and complete the square in $\kappa$. The lower bound becomes

```math
3a+18a^2-16a^3-k(3a-2a^2-1)-\tfrac12 k^2(1-a)-a(6-k)^2/40 .
```

This is positive. For $a=(5+8t)/(8+8t)$, multiplication by $320(1+t)^3$ gives $1420+5232t+183t^2+1528t^3$. The remaining endpoint follows by continuity.

Since $\ell\ge0$, this proves $L^{(6)}(x)\ge-(13/2) E[e^{xz}z^6]$, where the expectation uses all fair masks. Coefficient by coefficient, $\cosh^n(x/\sqrt n)\le e^{x^2/2}$ by $(2k)!\ge2^k k!$. Differentiating six times preserves the coefficient bound. Consequently for $|x|\le6/25$,

```math
E[e^{xz}z^6]\le e^{x^2/2}(15+45x^2+15x^4+x^6)<18.2.
```

## 4. Continuing away from the midpoint

Assume $0<x\le6/25$. Write the Taylor expansion of L through degree five with integral remainder, using the same expansion differentiated once and twice for the terms of (2). The joint coefficient in the integral against $L^{(6)}(s)$, with $t=x-s$, is

```math
\frac{t^3}6\left[1-\frac{cbt}{2}+\frac{(cb^2-1)t^2}{20}\right].
```

The bracket is between zero and one, because $0\le b\le x$. Therefore the whole remainder is bounded below by $-(13/2)18.2\,x^4/24$.

For the polynomial terms use $hZ=\cosh^{n-2}(x/\sqrt n)\ge1+(1-2r)x^2/2$. Put

```math
B=1-\tfrac23 cbx+\tfrac1{12}(cb^2-1)x^2,\qquad
 G=(1-2r)/2-(1/2+2c)L_2+cL_0 .
```

The resulting lower bound before the integral remainder is exactly

```math
J(0)+x^2\left[B\,N''(0)/2+(1-B)G\right]
 +\Delta L_2-c(x^2-b^2)L_0,\qquad
 \Delta=c\left[2x(x-b)+b^2x^2/2\right].
```

In fact $N''(0)=L_4+2G$. Since $0\le x-b\le r x^3/3$, one has $\Delta\le c(1/2+2r/3)x^4\le0.52x^4$ and

```math
0.56x^2\le1-B\le0.75x^2 .
```

Also $L_2=J(0)-1+L_0,\ 0\le L_0\le\log4<1.4$, so $G\ge0.5-2.5J(0)$. The last two terms in the lower bound together are at least $-\Delta$, since $\Delta-c(x^2-b^2)=c[(x-b)^2+b^2x^2/2]\ge0$ and $J(0)>0$.

Finally (1) implies $N''(0)/2\ge1/3-r-(3.5-2r)J(0)$ by (2). Combining all terms gives

```math
N(x)\ge(1-3.5x^2)J(0)+(1/3-r)x^2-\tfrac{11}2 x^4 .
```

Indeed $(13/2)18.2/24+0.52+0.75/3-0.56/2<11/2$. This is strictly positive in the claimed interval. The other half follows from complementation.
