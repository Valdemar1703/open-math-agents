# Finite cores for exact colorings

See the [overview and credits](README.md) and [the final numerical argument](Layers.md). Denote the required pair of color counts by $c,m$ with $1\le m\le c$. All graphs here are complete. A restriction includes all edges on the selected vertices.

## 1. Positive cases and a finite model

The whole graph gives $m=c$. Infinite Ramsey gives $m=1$. For $m=2$, choose a finite set $A$ containing the endpoints of one edge of each color. Outside $A$ take an infinite monochromatic clique and thin it, once for each vertex of $A$, until all edges from that vertex to the clique have a common color. Call the color inside the clique the background. If one vertex of $A$ links to the clique in a different color, add that vertex. Otherwise add the two ends of an edge in $A$ with color different from the background. In both cases exactly two colors occur.

Now assume $3\le m<c$. Set $U=c-1,\ V=m-1$. We will give a finite set of vertices, a color on each edge, and one link color per vertex. A blank represents the background. All other colors are called positive. For a subset $S$ count the distinct positive colors on its links and edges, counting any given color only once. Write this number as $F(S)$. Our objective is

$$
F(\text{whole core})=U,\qquad F(S)\ne V\quad\text{for all } S.
$$

Put this core inside a countably infinite complete graph. Use each link color on all edges from that vertex to the infinite complement and use the background throughout the complement. Every infinite set contains infinitely many vertices in the complement, so it displays exactly $1+F(S)$ colors, where $S$ is its intersection with the core. This proves the required negative case.

If two cores use disjoint positive palettes, blank cross edges make their counts add. A core with distinct positive colors on every link and every edge gives $T(r)=r(r+1)/2$ on any $r$ vertices.

## 2. First exclusions

Proceed by strong induction on $U$, simultaneously for every $2\le V<U$.

For $V=2$ or $3$, put $d=V-2$ and $B=U-d\ge3$. On $\mathbb Z/B\mathbb Z$, use $x+y$ as the edge color of $xy$. All $B$ edge colors occur. For a prescribed sum at most two choices of $x$ would give $x=y$. Any three vertices see three distinct edge colors on their triangle, so the number of internal colors can never be two. Use blank links for $d=0$ and one common fresh link color for $d=1$. This gives the desired core, including for the empty restriction.

Suppose $V\ge4$. Write, uniquely,

$$
U=\binom n2+u=T(n)-p,\quad V=\binom k2+v=T(k)-q,\qquad
1\le u\le n,\quad 1\le v\le k .
$$

Thus $p=n-u,\ q=k-v,\ k\ge3$. We have $n\ge k$.

Give all $\binom n2$ edges distinct positive colors and use exactly $u$ other positive colors on the links. A selection of $r$ vertices has count $\binom r2$ plus the number of link colors represented. For $r<k$ this is at most $\binom k2$, and for $r>k$ it is at least $\binom{k+1}2+1$. At $r=k$ the number of link colors is between $k-p$ and $u$, since deleting $n-k$ vertices can remove at most $n-k$ colors. So this works for $p<q$ or $u<v$.

Henceforth $p\ge q$ and $u\ge v$.

## 3. A chain handling $q=0,1$

Here $n>k$, since $n=k$ and $p\ge q$ would contradict $U>V$. Use one common fresh link color if $q=0$, and blank links if $q=1$. Thus the number of internal edge colors to avoid on nonempty sets is $T(k)-1$. We need $T(n)-d$ internal colors in total, where $d=p+1-q$ lies between $1$ and $n+1-k$.

* For $d\ge2$ set $N=n+1,\ D=d$.
* For $d=1$ set $N=n+2,\ D=N$.

Either way $\binom N2-D=T(n)-d$, and either $2\le D\le N-3$ or $D=N\ge6$.

Use the vertices $0,\ldots,N-1$ and $D$ rows of two edges each. Start with distinct edge colors. In each row identify its two colors. All the edges used in the rows will be distinct, so a restriction loses one color for every complete row.

For every full pair of row indices $2i,2i+1<D$ use the four successive vertices $a,b,c',d'$ starting at $2i$ modulo $N$. Put $ac',bd'$ in the first row and $ad',bc'$ in the second. If $D$ is odd, the final unpaired row $D-1$ uses $ab,c'd'$ on **the same four vertices as the preceding two rows**, starting at $D-3$.

There is no repetition of a directed edge. The forward lengths are one, two or three. Edges of length two start at the successive paired row indices. Edges of length three start at even indices, and ordinary length-one edges at odd indices. The extra length-one edges start at $D-3,D-1$, both even. In the short case there is no wrap. When $D=N$, a reversed duplication would require $N=6$ and two length-three edges, impossible since the two starts would have opposite parities.

On a set of $r$ vertices let $e$ be the number of complete rows. It cannot be one, since a complete row includes the four vertices needed by both paired rows there. Each complete row contains its index and the successor of that index modulo $N$, including for the unpaired row. So $e\le r$, and if $e=r>0$ the set is closed under successors and is the whole cycle.

At $r\le k$ there are too few internal colors to hit $T(k)-1$. At $r=k+1$ equality needs one loss, and at $r\ge k+2$ it needs at least $r$ losses. This last assertion is equality at $k+2$ and then the required loss increases by $r$ at each step from $r$ to $r+1$. Only the entire cycle could therefore give equality, and its total is too large.

For example, $k=3,\ n=4,\ p=q$ gives $N=D=6$. The three groups start at $0,2,4$. The whole core sees nine internal colors, while five is excluded.

## 4. Recursion and doubled vertices

Assume $q\ge2$ for the rest of the proof. Thus $V=T(k)-q<T(k)$.

We use the following construction twice. Make two vertices, called 0 and 1, at each of $n-1$ positions. Start with one private positive color for each unordered pair of positions including a repeated position. Thus the links within a position and the edge between its two vertices all use its diagonal color. The edges between two positions have their shared color.

At $a$ specified positions blank out the diagonal color everywhere. On $b$ specified pairs of **different** positions, change the edge between their 1-vertices to a private second color. For a selection occupying $r$ positions, let $a',b'$ count the blank positions occupied and the specified pairs with both positions occupied. Then

$$
T(r)-a'\le F(S)\le T(r)-a'+b',\qquad
F(\text{whole core})=\binom n2-a+b.
$$

Each occupied unblanked pair of positions contributes at least one color, including each unblanked diagonal. On the full set each specified pair contributes both colors.

**If $u=v$**, then $n>k$. Number the positions from zero. Blank positions $1,\ldots,q-1$ and specify all pairs $(i,i-1)$ for $1\le i<k$. The net gain is $(k-1)-(q-1)=v$ as required.

In this case $b'\le a'+v$, by counting occupied blank indices $i$ and the remaining $v$ indices $q\le i<k$. For $r\le k-2$ the upper bound is at most $T(k-2)+v<V$, and for $r\ge k$ the lower bound is at least $T(k)-(q-1)>V$. For $r=k-1$ reaching $V$ requires $b'=a'+v$. Every pair with index $q,\ldots,k-1$ must then be present, and every occupied blank position must have its predecessor present too. This forces positions $0$ through $k-1$, a contradiction.

**If $u>v=1$**, use $n-1$ ordinary vertices with all distinct positive link and edge colors. Add a special vertex with a fresh positive link. Give its edges to the ordinary vertices exactly $u-1$ fresh positive colors. The full count is $\binom n2+u$. On $r$ ordinary vertices the count starts at $T(r)$. If present, the special vertex adds at most $r+1$ and, for $r>0$, at least two. At $r\le k-2$ the count is at most $T(k-1)$, at $r=k-1$ the increase cannot be one, and at $r\ge k$ even the initial count exceeds $V$.

**If $2\le v<u<v+k-1$**, combine the all-distinct core on $n-1$ vertices with the inductive solution for $(u,v)$, available since $u<U$. With $r$ vertices from the first core, $r\ge k$ already gives too many colors and $r\le k-2$ gives at most $T(k-2)+u<T(k-1)+v$. At $r=k-1$ the second core would have to contribute the forbidden $v$.

We may now assume $2\le v,\ u\ge v+k-1$.

## 5. A second separation bound

Put $d=\lfloor(k-2)/(q-1)\rfloor$ and let $t$ be the remainder. Suppose

$$
n< k+(p-q)d.
$$

Use the doubled construction again, with no blanks. Arrange the $n-1$ positions in rows from left to right with $p-1$ columns. Specify successive pairs down each column. The first row is full, so there are $(n-1)-(p-1)=u$ specified pairs. The desired total follows.

If $r$ occupied positions use $w$ columns then $b'\le r-w$. For $r\le k-2$ even $T(r)+r$ is below $V$. At $r\ge k$ the lower bound $T(r)$ is too large. For $r=k-1$ reaching $V$ needs $b'\ge v$, hence $w\le q-1$. But the assumed strict inequality gives

$$
n-1\le (p-1)d+t,
$$

so $w$ columns contain at most $wd+t\le(q-1)d+t=k-2$ positions. This contradiction proves the assertion. Consequently we may also assume $k+(p-q)d\le n$.

## 6. The far range

Assume $112(k+2)\le n+1$. The sparse-family argument here is due to [@treybeathard-jpg](https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean). We include the estimates to make the proof readable on its own.

Choose $d_0\in\{0,1\}$ with $q+d_0$ odd. Choose $N$ among $n+1,n+2,n+3$ such that $\binom N2+d_0-U=2b$ is even. This is possible since the two successive increments have opposite parity. The difference is nonnegative and $2b\le3N$ by $2\le u\le n$.

Write $a=k+2\ge6$ and $z=\lceil a/2\rceil$. We need $b$ four-sets on $N\ge112a$ points, any two sharing at most one point, and fewer than $z$ of them in every $a$-set. Sample $2N$ distinct four-sets uniformly. Write $M=\binom N4$. For a fixed $a$-set and $z$ selected sample positions the chance of containment is at most $(\binom a4/M)^z\le(a/N)^{4z}$ by sampling without replacement. Hence the probability of an overloaded set is at most

$$
\binom Na\binom{2N}{z}(a/N)^{4z}
\le (\mathrm e x)^a(4\mathrm e x)^z x^{-4z}
\le (4\mathrm e^3/x)^z <1/2,
\qquad x=N/a\ge112 .
$$

Here $\binom Aj\le(\mathrm e A/j)^j$ follows from the binomial theorem at $j/A$, and $\mathrm e<11/4$ suffices for the last inequality.

For each sampled four-set there are at most $6\binom{N-2}2$ choices sharing a pair of vertices. The expected number of unordered colliding pairs is at most

$$
\binom{2N}2\frac{6\binom{N-2}2}{M-1}
<144\frac{N}{N-1}\frac{M}{M-1}<150<N/4
$$

since $N\ge672$. With probability greater than $1/2$ fewer than $N/2$ collisions occur. Thus some sample meets both requirements after deleting one member of each colliding pair and trimming to $b$ sets.

Give all links the same fresh positive color if $d_0=1$, and blank links otherwise. Start with distinct edge colors. In each four-set take two of its three perfect matchings and identify the colors within each matching separately. No edge is modified twice. Thus a nonempty selection of $r$ vertices containing $f$ entire four-sets has count $\binom r2+d_0-2f$, with total $U$ on the whole core.

For $r\le k$ this is at most $\binom k2+1<V$. At $r=k+1$ equality would require $2f=q+d_0$, impossible by parity. At $r=k+2$ the loss $2f$ is at most $k+1$, so the count is at least $T(k)+d_0>V$. Larger sets inherit this strict inequality by inclusion.

## 7. A single critical size

The remaining parameters satisfy

$$
q,v\ge2,\quad p\ge q,\quad u\ge v+k-1,\quad
k+(p-q)\left\lfloor\frac{k-2}{q-1}\right\rfloor\le n,\qquad
N=n+1<112(k+2).
$$

Put $s=k+1$. We will give $N$ vertices a surjective labeling by $1\le w<v$ labels and choose $p+w$ rows of two edges, all $2(p+w)$ edges distinct. The required properties for a selection of $r$ vertices displaying $h$ labels and containing both edges of $e$ rows are

$$
e\le r,\qquad r=s\ \Longrightarrow\ e<q+h .
$$

Indeed, use the labels for link colors, start with different fresh colors on the edges, and identify the colors within each row. This gives $\binom r2+h-e$, with the correct full count $\binom N2-p=U$. For $r\le k$ this is at most $\binom k2+w<V$. At $r=k+1$ it exceeds $T(k)-q=V$ by the second requirement. At $r=k+2$ it is at least $\binom{k+2}2+1-(k+2)=T(k)>V$, and larger sets inherit the bound.

### 7.1. Periodic labels

Suppose $(v+1)^2<12s$. Take $w=v-1$. Give vertices $0,\ldots,n$ their residues modulo $w$. For $i=0,\ldots,p+w-1$ pair the outer edge $\{i,i+3\}$ with the inner edge $\{i+1,i+2\}$. The last endpoint fits since $u=n-p\ge v+k-1\ge v+1$. The two lengths distinguish the edges and each starting point determines its row. A complete row uses four consecutive selected vertices, so $e\le r$.

Now take $r=s$. If $h=w$ the last three vertices cannot begin full windows, so $e\le s-3<q+h$. Otherwise no $h+1$ consecutive vertices can be present, because they would display at least $h+1$ labels. If $h\le2$ no row completes. For $h\ge3$ let $W_j$ be the set of starts of selected intervals of length $j+1$. We have $\lvert W_0\rvert=s$ and $W_h=\emptyset$. The losses $\lvert W_j\setminus W_{j+1}\rvert$ are nonincreasing, since shifting a lost start right by one gives a lost start at the preceding step. The first three losses sum to at least $3s/h$. Thus

$$
3s\le h(s-e),\qquad (h+s-e)^2\ge12s>(v+1)^2.
$$

Since $s=v+q+1$, this implies $e<q+h$.

### 7.2. Random layers

In the complementary case $12s\le(v+1)^2$. As $s\ge v+3$ this forces $v\ge13$. Put $H_0=v-1=s-q-2$ and $b=p-q$. The remaining inequalities give

$$
s\ge16,\quad H_0\ge12,\quad 2s+b\le N+2,\quad
s+b\left(1+\left\lfloor H_0/(q-1)\right\rfloor\right)\le N\le112(s+1).
$$

These are precisely the inputs of the [random layers lemma](Layers.md), since $k-2=H_0+q-1$. It gives $w=H\le H_0$ and all the required rows. This finishes the induction, proving the negative case for all $3\le m<c$. Together with Section 1 this gives the asserted equivalence.
