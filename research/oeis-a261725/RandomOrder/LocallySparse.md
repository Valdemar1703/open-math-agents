# Locally sparse obstacles in the decimal greedy walk

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Theorem.** Fix a constant $C\ge 1$ and a function $K(d)=o(d)$. In the grid of $d$ decimal digits remove a set $P$ of at most $d^C$ vertices, keeping zero. Assume that **each remaining vertex has at most $K(d)$ neighbors in $P$**. Start at zero and keep going to the smallest unvisited remaining neighbor until stuck. Uniformly for these sets, the number of visits is at least
$$
 \exp(.26022\,d)
$$
for all sufficiently large $d$. A neighbor changes a single digit by one, without a carry.

In particular it suffices to remove $o(d)$ points of each **total** digit sum. The two conditions of [ArbitraryStarts.md](ArbitraryStarts.md) have been reduced to one, and the factor of $\log d$ in [MoreMarks.md](MoreMarks.md) disappears. For the deduction, if the bound per sum is $L$, there are at most $(9d+1)L$ removed points and at most $2L$ removed neighbors of any vertex. A union of $o(d)$ descending chains, omitting zero, is an example.

The proof below supplies the missing estimate on obstacle costs in the earlier weighted argument. The main device is a bound on the number of visits with large digit sum after a fixed digit cut. A long descent is forced to have earlier neighbors in the grid, with an exception for the sources of actual falls. Counting crossings of each level controls those exceptions.

## 1. Cutting the digits

Use the notation of [ArbitraryStarts.md](ArbitraryStarts.md). In the set $V$ of visited vertices put the terminal in the rise class with an artificial move in position $d$. For a cut $j$, the high digits are those at positions $j$ and above. Their sum is $\sigma_j$. Write $H_j,D_j$ for sources of rises and falls in high positions, $N_j=|H_j|$, and $m_j=\max_{H_j}\sigma_j$. We use natural logs unless a base is displayed.

Each downcrossing from level $r$ must be preceded by an upcrossing from level $r-1$. Thus, using subscripts after a comma for restrictions on $\sigma_j$,
$$
 |D_{j,\ge r}|\le |H_{j,\ge r-1}|\quad(r\ge1),
 \qquad |D_j|\le N_j. \tag{1}
$$
In particular at most $1+2N_j$ distinct high tuples occur. The first occurrence of a nonzero tuple must come via a high move. For $r\ge1$ at most $2|H_{j,\ge r-1}|$ distinct high tuples of sum at least $r$ occur, since entry by a fall requires a source at level at least $r+1$.

We shall use the fact that a set of $b>0$ grid vertices induces at most $b\log_2 b$ edges. Split at a digit threshold that gives two nonempty parts. The crossing edges form a matching. If the smaller part has size $a$, then
$b\log_2 b-a\log_2 a-(b-a)\log_2(b-a)\ge a$
by $b/a\ge2$. This gives the claim by induction.

Fix an integer $r_0\ge0$. Keep only the low tuples occurring among $H_{j,\ge r_0}$ and take **all** visited vertices with one of those low tuples. Let $B_r$ be the number of them of high sum at least $r$, for $r\ge r_0$. Then
$$
 B_{r_0}\le3 N_j^2,\qquad
 B_{r_0}\le2|H_{j,\ge r_0-1}|^2\quad(r_0\ge1). \tag{2}
$$
The second bound uses the preceding count of high tuples. For $r>r_0$ the number of retained sources of high falls of sum at least $r$ is at most $B_{r-1}/2$. Indeed (1) bounds their number by the size of the disjoint set $H_{j,\ge r-1}$, all of which was retained.

Every other retained vertex counted by $B_r$ has at least $r/9$ high decrements. Each must have occurred earlier or be in $P$, since it was cheaper than the chosen move. A visited decrement keeps the low tuple and is counted in $B_{r-1}$. These edges are all distinct, being oriented downwards. Set $L=\log_2(\max(2,B_{r_0}))$. The edge count gives the two useful forms
$$
 \begin{aligned}
 (r/9-K)(B_r-B_{r-1}/2)&\le L B_{r-1} && (r>9K),\\
 (r/9)(B_r-B_{r-1}/2)&\le L B_{r-1}+2d|P| && (r>r_0).
 \end{aligned} \tag{3}
$$
Here and below the first line also requires $r>r_0$. In the second line we used the total number of edges incident with removed vertices.

## 2. First growth estimates

Fix $0<\delta<1$. We claim that $N_j$ grows at least exponentially in $d$, uniformly at cuts $j\le(1-\delta)d$. Suppose on a sequence of scans and cuts that $\log N_j=o(d)$.

Then $m_j=o(d)$. Indeed take $r_0=0$ in (2)–(3). If $m_j\ge\eta d$ for fixed $\eta>0$, the first line of (3) gives $B_r\le(2/3)B_{r-1}$ throughout $m_j/2<r\le m_j$ for large $d$. This contradicts $B_{m_j}\ge1$ and $\log B_0=o(d)$.

Set $p=2C+12$. We can first find $k\ge j+\delta d/2$ with $N_k\ge d^p$. To see this, choose a fixed integer $b>2p$, and take $b$ successive intervals of length $\lfloor\delta d/(3b)\rfloor$ backwards from $d$. In each interval $[u,v)$, every $x\in H_v$ permits at least $v-u-m_j$ increments there. All were visited earlier or removed. A visited increment belongs to $D_u$, since the step back to $x$ was then available. Hence at least $(v-u-m_j-K)N_v$ distinct edges lie in $H_u\cup D_u$, a set of size at most $2N_u$. While $N_u<d^p$, the edge bound implies
$$
 (v-u-m_j-K)N_v\le 2N_u\log_2(2N_u),\qquad N_u\ge\sqrt d\,N_v
$$
for large $d$. Since $N_d=1$ in this source-count notation, this proves the claim. In the rest of the proof $k$ can be any current cut at or above $j$ with $N_k\ge d^p$.

The second line of (3), again with $r_0=0$, gives for **any** cut $s$ and $N=N_s\ge d^p$
$$
 |\{x\in H_s:\sigma_s(x)\ge M\}|\le 1+20d|P|
 \quad\text{at}\quad M=\lceil 1000\log N\rceil. \tag{4}
$$
In fact $\log_2(3N^2)\le6\log N$ for large $N$. For $r>M/2$, the coefficient $1/2+9L/r$ in the recursion for $B_r$ is at most $2/3$. The additive error is at most $6d|P|$ for large $d$. Starting from at most $3N^2$ and taking at least $M/2$ such steps gives (4), since $3N^2(2/3)^{M/2}\le1$.

## 3. Doubling the logarithm in a short interval

Take
$$
 t=\exp(10^{-4}),\qquad s=k-\lceil30000\log N_k\rceil .
$$
Whenever $s\ge j$ we claim $N_s\ge N_k^2$ for all large $d$. Suppose instead $N_s<N_k^2$. Use (4) at $s$ and call a vertex in $H_s$ bad when $\sigma_s\ge M$, good otherwise. With $F=1+20d|P|$ there are at most $F$ bad sources and
$$
 t^M\le2N_k^{1/5}.
$$

Apply the elementary allocation rule in Section 1 of [MoreMarks.md](MoreMarks.md), with the following truncation. For $s\le a\le k$ put
$w_a(x)=t^{a-s+\sigma_a(x)}$.
First telescope the **truncated** function $t^{\min(\sigma_a,M)}$ along the scan. After rescaling we have
$$
 \sum_{y\in D_a,\ \sigma_a(y)\le M} w_a(y)/t
 \le \sum_{x\in H_a,\ \sigma_a(x)<M} w_a(x).
 \tag{5}
$$
Sum over $a$. The contributions of bad sources to the right are at most
$F t^{k-s+M}t/(t-1)$ by the geometric series. On the left retain only sources $y\in D_s$ with $\sigma_s(y)\le M$, so that all terms up to their last scale $b(y)=\min(i(y),k)$ are present. Here $i$ denotes the position of a move.

For clarity, the allocation uses $v_s=0$ and $v_{a+1}=1/t$ for digit zero at $a$, or $0$ for any other digit. A retained fall assigns $(v_a+\mathbf 1_{y_a>0})w_a(y)/t$ at every scale from $s$ through $b(y)$, inclusive. The total is within its budget by telescoping. For every good source $x$ and $s\le a<b(x)$ with $x_a<9$, the earlier increment neighbor $y=x+10^a$ has $\sigma_s(y)\le M$ and falls at a position at least $a$, unless this neighbor is removed. Thus a present neighbor pays $(1+v_a)w_a(x)$, since the state depends only on digits below $a$. No payment is reused.

With $A(v)=1/(t-1)-v$, the potential inequality of [MoreMarks.md](MoreMarks.md) bounds the collection at $x$ below by
$$
 \sum_{a=s}^{b(x)} w_a(x)-A(0)w_s(x)
 +(\min A-1)w_{b(x)}(x)
$$
before losses to removed neighbors. This follows by summing
$1+t^{1-x_a}A(v_{a+1})\le A(v_a)+(1+v_a)\mathbf 1_{x_a<9}$
times $w_a(x)$ for $a<b(x)$. At a fixed scale at most $|P|$ payments are missing. Their total loss over all scales is at most $2 |P| t^{k-s+M}t/(t-1)$.

Cancel the good-source budgets in (5), using $\min A-1>0$. Keep the endpoint payments for good sources in $H_k$ alone. This yields
$$
 (\min A-1)t^{k-s}(N_k-F)
 \le A(0)t^M N_s+(F+2|P|)t^{k-s+M}t/(t-1).
$$
Since $N_k\ge d^{2C+12}$, we have $(F+2|P|)t^M=o(N_k)$ uniformly. Absorbing the last term gives
$$
 t^{k-s}=O_t(t^M N_s/N_k)=O_t(N_k^{6/5}),
$$
contradicting $t^{k-s}\ge N_k^3$. This proves the claim.

Continue stepping backwards from the initial $k$ of Section 2. At every completed step the log count at least doubles, and the log count never exceeds $\log N_j$. The sum of the lengths of those steps, including the first proposed step that would go below $j$, is therefore $O(\log N_j)=o(d)$. This contradicts the initial distance of at least $\delta d/2$. Consequently for each fixed $\delta>0$ there is $c_\delta>0$ such that
$$
 \log N_j\ge c_\delta d \quad (j\le(1-\delta)d)
 \tag{6}
$$
uniformly for sufficiently large $d$.

## 4. Controlling the largest weight

Return to $T=1.243$, and put $Z_j=\sum_{x\in H_j}T^{\sigma_j(x)}$. We show that
$$
 Z_j/T^{m_j}>d^{C+1}\qquad (j\le(1-\delta)d) \tag{7}
$$
for sufficiently large $d$. Otherwise on a subsequence we have $Z_j\le d^{C+1} T^{m_j}$, and $Z_j\ge N_j$ forces $m=m_j$ to be at least a positive constant times $d$ by (6).

Put $b=\lfloor m/1000\rfloor$ and $r_0=m-b$. Choose the low tuples as in Section 1 **only from sources at height at least $r_0$**. We have $B_m\ge1$ and
$$
 B_{r_0}\le 2(Z_j/T^{r_0-1})^2\le2d^{2C+2} T^{2b+2}.
$$
Hence $L=\log_2(\max(2,B_{r_0}))\le m/500$ for large $d$, using $T<2$ and $\log d=o(m)$ with the strict inequality $\log_2 T<1$. Throughout $r_0<r\le m$ we have $r/9-K\ge m/10$ for large $d$. The first line of (3) gives $B_r\le (3/5)B_{r-1}$. Iterating yields
$$
 1\le 2 d^{2C+2}T^2 (3T^2/5)^b ,
$$
which is impossible since $3T^2<5$ and $b$ grows at least linearly in $d$. This proves (7).

## 5. Conclusion

In Section 2 of [ArbitraryStarts.md](ArbitraryStarts.md), $S_j$ is the total $T^{\sigma_j}$ weight of sources in $H_{j+1}$ whose increment at $j$ was removed. At a fixed position there are at most $|P|$ such sources. Thus (7) gives $S_j/Z_j\le 1/d$ up to $(1-\delta)d$, and the remaining ratios are at most one. Taking $\delta$ arbitrarily small proves
$$
 \sum_{j=0}^{d-1} S_j/Z_j=o(d).
$$
Section 3 of that paper now applies without change. In Section 4 the expected sum of the extra injection errors before constant factors is bounded by $K=o(d)$, since the random order tests each position once and any visited vertex has at most $K$ removed neighbors. The same entropy induction and exact certificate in [RandomOrder.md](RandomOrder.md) give the asserted rate.

This is an asymptotic paper proof. The result concerns the number of visited vertices. It does not imply coverage of any specified vertex of [A261725](https://oeis.org/A261725).
