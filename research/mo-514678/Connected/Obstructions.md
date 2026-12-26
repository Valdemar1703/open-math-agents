# Two limits on repairing isolated failed turns

The notation for legal words and the construction of the switches are in [ExactSwitch.md](ExactSwitch.md). Neither limit rules out an ordering of the whole set.

## Fixed-length exact bridges

Let $0<\delta\le1$ be fixed. For each pair $x,y$ of different labels in $[1,N]$, consider a collection of paths

$$x,z_1,\ldots,z_r,y,\qquad 1\le r\le k,$$

with no repeated labels and with all $r$ internal turns legal. Require the sets of helpers $\{z_1,\ldots,z_r\}$ to be disjoint **within the collection for this pair**. No compatibility at the two ends is required.

**Theorem.** If there are at least $\delta N$ such paths for every ordered pair in a set of $\Omega(N)$ endpoints, then

$$
k\ \ge\ \frac{\log N-O(1)}{\log\log N+O(1)}.
$$

Constants can depend on $\delta$ and the endpoint density. This applies when the helpers are also restricted, for example to the positive nonmultiples of 32. The result also holds if the large collections are required on any positive fraction of the ordered pairs, with constants depending on that fraction.

### Branching after removing a sparse set of labels

Take a large fixed integer $B$. Exclude labels below $N/B$, labels divisible by $g^2$ for some integer $g>B$, and labels having more than $B(1+\log N)$ positive divisors. There are at most $3N/B$ excluded labels because

$$
\sum_{g>B}\left\lfloor N/g^2\right\rfloor\le N/B,
\qquad \sum_{a=1}^N \tau(a)=\sum_{d=1}^N\lfloor N/d\rfloor\le N(1+\log N).
$$

For any two positive labels $a,b$, with $a$ outside this exclusion, there are at most $6B^3(1+\log N)$ choices of $c\le N$ completing a legal triple.

Indeed, a square $b^2\pm4ac$ gives a nonzero rational root of $aX^2+bX\mp c=0$. In lowest terms write the absolute value of this root as $p/q$ with $p,q>0$. Thus

$$
c=\left|\frac{p^2a}{q^2}\pm\frac{pb}q\right|.
$$

If $p/q>2B$, then $(p/q)a>2b$ and the displayed expression exceeds $N$. Also $q\mid a$ by clearing denominators and $\gcd(p,q)=1$. Modulo $q$, we have

$$
p(a/q)\equiv\pm b \pmod q.
$$

For each sign the number of residue classes of $p$ is at most $g=\gcd(q,a/q)$. Here $g^2\mid a$, so $g\le B$. The interval $1\le p\le2Bq$ therefore gives at most $2B^2$ possibilities per sign per divisor of $a$. The stated bound follows.

### Counting paths

Write $D=6B^3(1+\log N)$. A path avoiding the excluded labels has at most $N^2$ choices for its first two labels and at most $D$ for each successor. Thus fewer than $2N^2D^k$ paths of all the indicated lengths avoid the exclusion.

Suppose at least $\gamma N^2$ ordered pairs each have a collection of at least $\delta N$ paths. Choose $B$ so $6/B<\gamma/2$ and $3/B<\delta/2$. At least $\gamma N^2/2$ such pairs avoid the excluded labels at both ends. In each collection at most $3N/B$ paths can have an excluded helper, by disjointness. At least $\gamma\delta N^3/4$ paths survive. Comparison gives $D^k>\gamma\delta N/8$, proving the theorem.

In particular the linear supply of bounded-length bridges used in @a458312's LeftToSolve notes 3121305 and 3121312 cannot survive the added requirement that the meeting point of the two arms also have a legal turn. Those notes allow a failure there. The lower bound does not apply to a method selecting particular compatible endpoint pairs.

### A quantitative version for fixed lengths

For fixed $k$ one can instead remove labels below $N^{1-\epsilon}$, labels divisible by $g^2$ with $g>N^\epsilon$, and use the elementary divisor bound $\tau(a)\ll_\epsilon a^\epsilon$. This removes $O(N^{1-\epsilon})$ labels and gives branching $O_\epsilon(N^{3\epsilon})$. For a fixed nonexcluded first label, averaging the surviving paths over the final label gives a pair admitting at most $O_k(N^{1-\epsilon})$ disjoint helper sets, where $\epsilon=1/(3k+1)$. The same estimate holds for the average maximum collection size over all pairs. Indeed the contributions from excluded endpoints and from excluded helpers are each $O(N^{3-\epsilon})$ to the sum over all pairs, and the total remaining contribution is $O_k(N^{2+3k\epsilon})$.

The divisor bound follows by factoring $a$. For each prime $\ell\ge2^{1/\epsilon}$ the inequality $r+1\le2^r\le\ell^{r\epsilon}$ applies to every exponent $r\ge0$. The finitely many smaller primes contribute at most the constant product of $\sup_{r\ge0}(r+1)/\ell^{r\epsilon}$.

## Affine switches with a single optional label

Consider five nonzero rational linear forms $a,b,w,d,e$ in two variables, with $b,w$ linearly independent. Suppose the five triples in $(a,b,w,d,e)$ and $(a,b,d,e)$ all have a discriminant of one sign equal to the square of a rational linear form. The signs may differ among the five tests. We allow absolute values on specialization to integers.

**Theorem.** If all five specialized values are integers and $w$ is nonzero and cube-free, then $\max(|a|,|e|)\ge3|w|$. The inequality is strict if the two outer magnitudes are distinct. Thus a single such affine switch cannot absorb a cube-free magnitude greater than or equal to $N/3$ within $[1,N]$.

### Classification

If $X,Y$ are independent and $Y^2\pm4XZ=L^2$, then $X$ divides $L-Y$ or $L+Y$. Replace $L$ by $-L$ if necessary and write $L-Y=2tX$. Then $Z=\pm(t^2X+tY)$. Conversely this form gives a square. Thus for $Z=\alpha X+\beta Y$, legality is equivalent to $|\alpha|=\beta^2$. The nonzero forms considered here have $t\ne0$.

Change the signs of $a,d,e$ independently, in the order $d,a,e$, to obtain

$$
d=D^2b+D w,\qquad a=P^2w+P b,\qquad e=Q^2w+Q d
$$

for nonzero rationals $D,P,Q$. For the two turns after deleting $w$, use

$$
a=(P^2/D)d+(P-P^2D)b,\qquad
e=-Q^2D b+(Q+Q^2/D)d.
$$

The resulting conditions are

$$
|D|(1-PD)^2=1,\qquad |D|=(1+Q/D)^2.
$$

Consequently $|D|=s^2$ for $s=u/v>0$ in lowest terms, and

$$
P=(1\pm1/s)/D,\qquad Q=D(\pm s-1).
$$

Their reduced denominators are exactly $u^3$ and $v^3$ respectively, by coprimality. If $P=p/q$ in lowest terms, the integer identity $q^2 a=p^2w+pqb$ forces $q\mid w$. Similarly the denominator of $Q$ divides $w$. Thus $(uv)^3\mid w$.

For a nonzero cube-free $w$ we have $u=v=1$. Then $D=\pm1$, $P=2/D$, $Q=-2D$ and $a+e=6w$ in the chosen orientations. This proves the claimed bound. The low switch of [ExactSwitch.md](ExactSwitch.md) realizes this case. The four extra low switches in the high construction allow the bound to be bypassed by changing more than a single entry of the main word.
