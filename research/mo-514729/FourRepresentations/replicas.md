# Common-bias weighted sums with at most three masks per total

This is a computer-assisted mathematical proof. Its finite part uses integer arithmetic in [certificate.py](certificate.py). It has not been formalized in Lean. An earlier project result for at most two masks is [mo-514729.R5.H1, PR 359217](https://github.com/lefttosolve2/open-math-agents/pull/359217), following [PR 226103](https://github.com/lefttosolve2/open-math-agents/pull/226103).

**Theorem.** Suppose $w_1,\dots,w_n>0$ are real numbers, $n\ge1$, and every real number has at most three representations as a sum of a subset of the indexed weights. Then the Shannon entropy of
$Y=\sum_i w_i X_i$, for independent $X_i\sim\mathrm{Ber}(p)$, has strictly negative second derivative on $0<p<1$. In particular it is concave on the closed interval. The total need not determine the size of the selected subset.

## 1. Removing the free common bits

Use natural logarithms. Write $q=1-p,\ h=pq,\ g=q-p$. At each occupied total, index its distinct masks by $i$, with sizes $k_i$, conditional probabilities $\pi_i$, and

```math
\ell_i=-\log\pi_i,\qquad T_i=k_i-np,\qquad
 \eta_i=T_i^2-gT_i-nh,\qquad H_\pi=\sum_i\pi_i\ell_i .
```

An outer expectation always uses the actual law of the total. Let $d_{ij}$ denote Hamming distance, $\Delta_{ij}=k_i-k_j$, $D_{ij}=(T_i+T_j)/2$. Then

```math
J=-h^2 H(Y)''=nh+\mathbb E\left[\sum_i\pi_i\eta_i\ell_i
                   -\sum_{i<j}\pi_i\pi_j\Delta_{ij}^2\right].                 \tag{1}
```

Indeed $H(Y)=nH_{\rm Ber}(p)-\mathbb E H_\pi$. Each mask probability $P_i$ satisfies $hP_i'=P_i T_i,\ h^2P_i''=P_i\eta_i$. Also
$h\ell_i'=-T_i+\sum_j\pi_jT_j$ has conditional mean zero. Differentiating twice gives (1), and $\mathbb E\sum_i\pi_i\eta_i=0$.

For every symmetric degree-one homogeneous function $b(x,y)$ on positive arguments, set $b_{ij}=b(\pi_i,\pi_j)$. The following identity applies to any number of masks and arbitrary real labels.

```math
\mathbb E\sum_{i<j} b_{ij}
 \left[D_{ij}^2-gD_{ij}-h(n-d_{ij})-
                   \frac{g^2}{4}d_{ij}(d_{ij}-2)\right]=0.                    \tag{2}
```

To see this, orient each unordered pair by a fixed rule depending only on the signed mask difference. Fix that difference and sum over all settings of the other $n-d$ bits, which agree between the masks. Either every such setting gives a collision or none does. Multiplication by the output probability changes $b_{ij}$ into $b(P_i,P_j)$, leaving the usual product Bernoulli factors on the agreeing bits by homogeneity. Consequently $D_{ij}$ under these factors is $dg/2+K-(n-d)p$ for $K\sim\mathrm{Bin}(n-d,p)$. Its first two moments give (2). The same argument permits weights depending also on the fixed difference.

Use

```math
a=1-\log2,\quad b_{ij}=\frac{8\pi_i\pi_j}{3(\pi_i+\pi_j)},\quad
 B=\sum_{i<j}b_{ij},\quad
 r_i=\ell_i+a-\frac43\sum_{j\ne i}\frac{\pi_j}{\pi_i+\pi_j},\qquad
 A=\sum_i\pi_i r_i=H_\pi+a-B .
```

On a fiber of size at most three, every $r_i$ is at least $\log(3/2)-1/3>0.07$. Indeed, padding the other probabilities by zeros to two entries and using concavity bounds their sum of ratios by $2(1-\pi_i)/(1+\pi_i)$. The resulting scalar lower bound
$a-\log t-8(1-t)/(3(1+t))$ is minimized at $t=1/3$, as seen by differentiation.

Add $a\mathbb E\sum\pi_i\eta_i=0$ to (1), then subtract (2). Completing squares with $D=\sum_i\pi_i r_i T_i/A$ gives $J=\mathbb E J_{\rm loc}$, where

```math
J_{\rm loc}=nh(1-A)-h\sum b_{ij}d_{ij}
 +A(D^2-gD)+\frac{g^2}4\sum b_{ij}d_{ij}(d_{ij}-2)
 +\sum_{i<j}\left[\frac{b_{ij}}4+\pi_i\pi_j
                  \left(\frac{r_i r_j}A-1\right)\right]\Delta_{ij}^2 .          \tag{3}
```

Here and below sums over pairs are unordered. In particular
$(\eta_i+\eta_j)/2=D_{ij}^2+\Delta_{ij}^2/4-gD_{ij}-nh$.

## 2. A local sufficient test

By complementary reflection and continuity it suffices to show $J_{\rm loc}\ge0$ for $0<p<1/2$. There is a strictly positive lower bound at the singleton representing zero, also in the limit $p\uparrow1/2$. Define

```math
\delta=\log(q/p),\quad R=\frac{ng^2}{4h},\quad
 X=\frac1n\sum b_{ij}d_{ij},\quad
 Q=\sum_{i<j}\left[\frac{b_{ij}}4+\pi_i\pi_j
                   \left(\frac{r_i r_j}A-1\right)\right](\ell_i-\ell_j)^2 .
```

The last sum in (3) is $Q/\delta^2$. Assume $Q\ge0$ throughout the following tests. Since $g/(2h)=\sinh\delta\ge\delta$, one has $Q/(nh\delta^2)\ge Q/R$.

On any singleton, $D=k-np$ obeys $D^2-gD\ge-nh$. Only $0<D<g$ needs checking, in which case $k\ge1$, $g-D\le(n-2)p$ and $D<q$. Thus $J_{\rm loc}\ge nh(1-2a)>0$.

Positive weights imply that masks in a nonsingleton are incomparable and all nonempty. Hence $d_{ij}\ge2+|\Delta_{ij}|$, $D\ge1-np$ and $D^2-gD\ge-(n-2)h$ by the same argument. If all $k_i$ coincide, put $d_*=\max d_{ij}\le2k_i$. Now $D\ge g-(n-d_*)p$ since $d_*\ge2$, so $D^2-gD\ge-(n-d_*)h$. This gives

```math
J_{\rm loc}/(nh)\ge1-2A-X+(A/B)X.
```

On a uniform pair $A=1/3,\ B=2/3,\ X\le B$, giving a nonnegative bound. On a uniform triple $A=\log(3/2)-1/3,\ B=4/3$, and $X\le8/9$ since each bit separates at most two pairs. The lower bound is at least $1/9-4A/3>0$.

It remains to consider unequal sizes. For a triple write $m=\min b_{ij}$, and for a pair set $m=0$. Then $X\le B-m$ by $\sum d_{ij}\le2n$ on triples. At most one edge has distance two, since such an edge connects equal sizes. Let $e$ be its $b_{ij}$ if present, or zero. When present it requires a triple and $n\ge4$. Indeed for $n\le3$, two incomparable nonempty subsets of different sizes must be a singleton and its two-element complement on three bits, admitting no third incomparable subset. Define

```math
B'=B-e>0,\quad M=\max(m,e/2),\quad W=B-M,\quad L=W-e/2,\qquad
 F=\log2-H_\pi+M=1-A-W.
```

We have $X\le W$ because $X\le B'+2e/n$. The first sufficient test is

```math
1-2A-B'\ge0,\qquad 1-\tfrac32 A-B'-e/2\ge0.                               \tag{4}
```

Indeed $J_{\rm loc}/(nh)\ge1-2A-B'+(2/n)(A-e)$, using the elementary bound on $D^2-gD$. If $e=0$ the first inequality suffices. Otherwise use both endpoints of $0\le2/n\le1/2$.

The second sufficient test is

```math
A\le3B',\qquad F+\min(1,c)L\ge0,\qquad
 c=\frac{2\sqrt{(3B'-A)Q}}{3B'}.                                                \tag{5}
```

For $d\ge3$ and $0\le z\le3$, one has $d(d-2)-z\ge(3-z)d^2/9$, with equality at $d=3$. Use $D^2-gD\ge-g^2/4$, take $z=A/B'$ and apply Cauchy–Schwarz on the edges with $d\ge3$. Putting $X'=X-2e/n$ gives

```math
\frac{J_{\rm loc}}{nh}
 \ge 1-A-X+\frac{R(3B'-A)}{9(B')^2}(X')^2+\frac{Q}{R}
 \ge1-A-X+cX'\ge F+\min(1,c)L .
```

The last inequality uses $X\le W$ and $X-X'\le e/2$.

## 3. Pairs and the two boundary strips for triples

In a binary law, $a-\log t\ge2(1-t)$ by the tangent at $1/2$, so $r_i\ge(2/3)\pi_j$. Therefore $A/(r_1r_2)=\pi_1/r_2+\pi_2/r_1\le3$. This gives $Q\ge0$.

We record a useful estimate when a probability $t$ is small. This includes the binary case $t=0$ by omitting the zero entry. Suppose the remaining probabilities are $(1-t)s,(1-t)(1-s)$, $0<s\le1/2$, and $0\le t\le1/4096$. Then

```math
H_\pi\le H_{\rm Ber}(s)+0.005,\quad B\ge b(s)=(1-1/4096)(8/3)s(1-s).
```

Here $H_{\rm Ber}(t)\le t(1-\log t)<0.005$. For $s\le0.07$,

```math
1-2A-B=2\log2-1-2H_\pi+B>0,
```

because $-2H_{\rm Ber}(s)+b(s)$ decreases up to $0.07$,
$H_{\rm Ber}(0.07)<0.254,\ b(0.07)>0.173,\ \log2>0.69$.
This gives (4) even for positive $e$. For $s\ge0.07$ we have $A\le(5/2)B$. Indeed $(7/2)b(s)-H_{\rm Ber}(s)$ is increasing there by

```math
\log\frac{1-s}{s}=\int_s^{1-s}\frac{dx}{x}
       \le\frac{1-2s}{2s(1-s)}
```

using convexity of $1/x$. At $s=0.07$ the difference exceeds $a+0.005$. This completes the binary case since $e=0$ and $F\ge0$ there.

Order a triple as $\pi_1\le\pi_2\le\pi_3$ and set $u=\pi_1/\pi_2,\ v=\pi_2/\pi_3$, so $\pi=(uv,v,1)/Z$, $Z=1+v+uv$.

* If $v\le1/128$, write $z=\pi_1+\pi_2\le1/64$. Then $H_\pi\le z(1+\log(2/z))<0.092$ and $A\le0.402$. Both $r_1,r_2\ge\log128+a-8/3>2.4$, while $r_3\ge a-4z/3>0.27$. All pair coefficients in $Q$ are positive. Also $1-2A-B\ge1-2(a+H_\pi)>0$, giving (4).
* Suppose $u\le1/4096,\ v\ge1/128$. Write $t=\pi_1$, $s=v/(1+v)$, $P=-\log u>8,\ V=-\log v<5$. Then $1+\ell_1=1+P+V+\log Z\le2P$, $r_1\ge P+\log2+a-8/3>6$. Write $w_i=\pi_i r_i$. We have $w_1\le2tP<0.005$ since $t\le u$, and $w_2+w_3\ge0.07(1-t)$, whence $(w_2+w_3)/A>0.9$.

To verify $Q\ge2tP^2$ in the second strip, use the unnormalized variance of values $\ell_i$ with weights $w_i$, namely $\min_x\sum_i w_i(\ell_i-x)^2$. It equals the sum of the $r_i r_j/A$ terms in $Q$. Splitting off index 1 gives the variance on 2 and 3 plus

```math
\frac{w_1(w_2+w_3)}{A}
   \left(\ell_1-\frac{w_2\ell_2+w_3\ell_3}{w_2+w_3}\right)^2
 \ge 5.4 tP^2 .
```

For $j=2,3$ the weights $w_j$ are at least $(1-t)$ times the binary weights for $(s,1-s)$, minus $4t/3$ each. This follows directly by dropping the positive contribution from $-\log(1-t)$. At the minimizing $x$ on indices 2 and 3, the two squared distances sum to at most $V^2$. Thus their variance is at least $(1-t)$ times the binary variance minus $4tV^2/3$, since a common shift of the logarithms is immaterial. The $b_{23}/4$ coefficient scales by $1-t$ and the negative $-\pi_2\pi_3$ by $(1-t)^2$. The binary estimate therefore yields

```math
Q\ge t\left[5.4P^2-\tfrac43 V^2-(P+V)^2\right]\ge2tP^2 .
```

When $s\le0.07$, (4) applies as above. If $e>0$ in this strip, $s=1/2,\ e=(2/3)(1-t),\ B'\le16t/3<0.002,\ A\le1.005-e<0.34$, so (4) again applies. Otherwise $s\ge0.07,\ e=0,\ A\le(5/2)B,\ B>0.17$, and $F\ge-H_{\rm Ber}(t)\ge-2tP$. Then
$L=B-m\ge B/2>0.085$, and

```math
cL\ge(\sqrt B/3)\sqrt t\,P>2tP .
```

Thus (5) holds in the entire second strip.

## 4. Finite part

On $1/4096\le u\le1,\ 1/128\le v\le1$, [certificate.py](certificate.py) proves $Q\ge0$ and at least one of (4), (5). The three choices are no distance-two edge, a distance-two edge between the two smaller probabilities ($u=1$), and such an edge between the two larger probabilities ($v=1$). Equal sizes throughout were treated separately. The check covers continuous boxes, independent of $n$ and of the values of the weights.

The script stores bounds as integers in units $2^{-56}$. Each logarithm uses power-of-two normalization into $[1,2]$ and the first 20 terms in the series $2\operatorname{arctanh}((x-1)/(x+1))$. Each term is rounded down by less than one unit. The omitted tail is at most $2\cdot3^{-41}/(41(1-1/9))$, less than one unit. Hence adding 21 units suffices. All other bounds use exact integer floor or ceiling.

For the entropy upper bound, increasing either ratio increases the smallest probability and decreases the largest, increasing entropy by majorization. For each fixed box the code bounds every $r_i$ below by $r_i^-$. Replacing all $r_i$ by these smaller values in $Q$ is valid by monotonicity of the minimum of $\sum_i\pi_i r_i(\ell_i-x)^2$. With these fixed lower values, $\sum_i\pi_i r_i^-$ is fractional linear in each separate ratio and has its maximum at a corner. The coefficient for $i,j$ may now be bounded below using

```math
\pi_i\pi_j\left[\frac{\pi_k-1/3}{1-\pi_k}
                   +\frac{r_i^-r_j^-}{\sum\pi_i r_i^-}\right],
```

where $k$ is the remaining index. When the bracket lower bound is negative the product uses upper bounds for the probabilities and squared log gap. This avoids any sign assumption on the individual terms.

The script checks (4) after multiplication of its second inequality by 2. For (5) it tests $3B'-A\ge0$, then either $F\ge0$ or both
$F+L\ge0,\ 4(3B'-A) Q L^2\ge9(B')^2 F^2$. When $F$ has a negative lower bound, squaring that bound tests the worst required negative part. Also $m=b_{12}$ and $L=\min(B',b_{13}+b_{23}-e/2)$. A box with inconclusive bounds is bisected along one ratio, and a failure to certify a sufficiently small box raises an exception. Running `python -B certificate.py` certified 58 boxes on $u=1$, 10 on $v=1$ and 1,338 on the full rectangle.

This proves (3) nonnegative everywhere needed, with a strict positive contribution from the singleton zero for every $0<p\le1/2$, including the continuous limit at $1/2$. Reflection and endpoint continuity finish the theorem.
