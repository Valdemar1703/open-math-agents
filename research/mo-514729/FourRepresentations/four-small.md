# Up to four labels, with signed weights

This note supplies an independent small-list check to close the low-dimensional end of the four-mask theorem. A relevant earlier result is [koganei's four-bit Lean argument](https://github.com/koganei/open-math-agents/tree/721d190f47b5d90c0616dc8cae076aff385ce805/research/mo-514729-entropy) for the original positive-weight setting. The check here permits arbitrary nonzero real labels of either sign and assumes at most four masks per total. It uses no files from that proof.

## Enumerating the possible classes of masks

For $1\le n\le4$, let $w\ne0$ be the vector of weights. Let V be the real span of all vectors $v\in\{-1,0,1\}^n$ with $v\cdot w=0$. Its dimension is at most $n-1$. Two masks collide precisely when their difference belongs to V. Some basis of V is among subsets of size at most $n-1$ from this finite list of ternary vectors, choosing the sign with first nonzero coordinate positive.

[small.py](small.py) enumerates all such bases by integer row elimination. For each new basis row b reduced against the earlier ones, choose a nonzero pivot $b_i$ and apply $x\mapsto b_i x-x_i b$ to eliminate coordinate i. This is a linear map with kernel the span of b. Composing the maps has kernel the span of all original basis rows by induction. Hence identical transformed masks are precisely the fibers of the candidate span. A unit vector in the kernel would mean a zero weight and is excluded, as are fibers with more than four masks. Only the multiset of selected counts in each nonsingleton and the multiplicities of these multisets affect the entropy correction below.

## Exact interval calculation

Complementation reduces the interval to $0<p\le1/2$. Put $z=p/(1-p)$. For one candidate fiber with counts $k_i$, let $m=\min_i k_i,\ a(z)=\sum_i z^{k_i-m}$, and $\ell_i=\log a(z)-(k_i-m)\log z$. From [the conditional entropy derivative](replicas.md), $-(1+z)^n p(1-p) H''(p)$ is

```math
n(1+z)^n+\sum_{\rm fibers}
 \left[
 \sum_i \left(k_i(k_i-1)z^{k_i-1}
      -2 k_i(n-k_i)z^{k_i}
      +(n-k_i)(n-k_i-1)z^{k_i+1}\right)\ell_i
 -
 \frac{(1+z)^2}{a(z)}\sum_{i<j}(k_i-k_j)^2 z^{k_i+k_j-m-1}
 \right].
```

Terms with zero coefficient are omitted. For the last sum any nonzero term has exponent at least one, since a singleton mask cannot collide with the empty mask. Single-mask fibers contribute nothing.

For $0\le l\le z\le u\le1$ use the monotonicity of the polynomial a and the separate factors in the formula to bound every positive term below and every subtracted term above. The only apparent endpoint singularity occurs in $z^j(-\log z)$ for $l=0$. The interval containing zero has $u\le1/4$, where this expression increases for $j\ge1$. For the needed lower bounds on $-\log z$ use $-\log u$. All endpoints use the dyadic integer bounds of [certificate.py](certificate.py), described in the three-mask proof.

Running `python -B small.py` certified strict positivity over the entire interval with the following counts.

| Labels | Candidate patterns | Distinct nonsingleton shapes | Terminal intervals |
|---:|---:|---:|---:|
| 1 | 1 | 0 | 4 |
| 2 | 3 | 2 | 9 |
| 3 | 10 | 10 | 24 |
| 4 | 69 | 38 | 46 |

The enumeration can contain redundant spans, which do not affect sufficiency.
