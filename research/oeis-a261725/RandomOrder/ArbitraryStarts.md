# Arbitrary starts and sparse initial marks

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Theorem.** In $[0,10^d)$ start at any vertex and repeatedly move to the least unused neighbor obtainable by changing one decimal digit by one. Stop when no such move remains. Uniformly over starting vertices the number of visits is at least
$$
 \exp(.26022\,d)
$$
for all sufficiently large $d$. In fact the visits from zero onwards already satisfy this bound.

This extends the rate in [RandomOrder.md](RandomOrder.md) for [OEIS A261725](https://oeis.org/A261725). It does not settle the permutation conjecture. The proof uses the same arithmetic data without new numerical certificates.

## 1. A more general setting

Write $e_j=10^j$, let $x_j$ denote decimal digit $j$ and put $\sigma_j(x)=\sum_{k=j}^{d-1}x_k$. Suppose a subset $P$ of the box is marked before a scan starts at zero, with $0\notin P$. No marked vertex may be visited. Let $K=K(d)\ge1$ satisfy $K=o(\sqrt d)$. Assume both conditions below.

* For each $m$ at most $K$ points of $P$ have $\sigma_0=m$.
* For every $j,m$ at most $K$ points $y$ of $P$ have $y_j>0$ and $\sigma_j(y)=m$.

We prove the same rate uniformly for all such $P$ with a given bound $K(d)$.

Indeed an unmarked scan from any starting vertex first descends to zero by repeatedly decreasing its highest nonzero digit. At every such step the smallest neighbor is new because the digit sum decreases. Mark the vertices strictly before zero. The first condition holds with $K=1$. At any point of this initial chain with $y_j>0$, all preceding moves and the move from $y$ are at positions at least $j$. Thus the high sum $\sigma_j$ takes distinct values on these points too. This proves the second condition. The general setting also permits unions of $o(\sqrt d)$ such chains with zero excluded.

In what follows $V$ consists only of visits from zero onwards. Count the terminal as making a rise in position $d$. For $0\le j\le d$ let $H_j,D_j$ consist of the sources in $V$ of rises and falls respectively at positions at least $j$. Set
$$
 T=1.243,\quad\lambda=1.563,\qquad
 Z_j=\sum_{x\in H_j} T^{\sigma_j(x)},\qquad
 m_j=\max_{x\in H_j}\sigma_j(x).
$$
Every $H_j$ contains the terminal and $Z_d=1$. As the scan starts at zero, telescoping gives
$$
 \sum_{y\in D_j}T^{\sigma_j(y)}\le T Z_j,\qquad |D_j|\le |H_j|.
 \tag{1}
$$
The second inequality follows by counting the increases and decreases of $\sigma_j$ itself.

## 2. Initial marks cost a vanishing fraction on most scales

For $0\le j<d$ define
$$
 E_j=\{x\in H_{j+1}:x_j<9,\ x+e_j\in P\},\qquad
 S_j=\sum_{x\in E_j}T^{\sigma_j(x)}.
$$
We claim
$$
 \sum_{j=0}^{d-1} S_j/Z_j=o(d).
 \tag{2}
$$
Trivially $S_j\le Z_j$. Also, by the second condition on the marks, each high sum occurs at most $K$ times in $E_j$. Thus
$$
 S_j\le\frac{T}{T-1} K T^{m_j}.
 \tag{3}
$$

For a high sum $m_j$ much greater than $K$, take a maximizing source $x\in H_j$. It has at least $m_j/9$ positive high digits. Their decrements were all visited earlier or marked. At most $K$ are marked, by the first condition on $P$. The other decrements give at least $m_j/9-K$ distinct tuples of digits in positions $j$ and above, each of high sum $m_j-1$. When $m_j\ge2$ these tuples are nonzero. The first appearance of each during the scan must be via a move in $H_j$ or $D_j$ from a vertex with high sum at least $m_j-2$. These origins are distinct. By (1),
$$
 (1+T)Z_j\ge(m_j/9-K)T^{m_j-2}.
 \tag{4}
$$

For smaller $m_j$ use a second estimate. For $j\le u<v\le d$,
$$
 (v-u-m_j-K)|H_v|\le(m_j+1)|H_u|.
 \tag{5}
$$
In fact every point $x\in H_v$ permits at least $v-u-m_j$ increments in $[u,v)$, since $x\in H_j$. All these neighbors were visited earlier or marked. At most $K$ are marked by their common full digit sum. Each remaining neighbor $y=x+e_k$ fell at a position at least $k$, since $x$ was then available. Thus $y\in D_u$. A given $y$ can account for at most $m_j+1$ pairs $(x,k)$, since $y_k>0$ and $\sigma_j(y)=\sigma_j(x)+1\le m_j+1$. Apply (1) at $u$.

We check (2) first on $0\le j\le(1-\delta)d$ for any fixed $0<\delta<1$. Set
$$
 b=\sqrt{K\sqrt d}.
$$
Then $K=o(b)$ and $b=o(\sqrt d)$. If $m_j\ge b$, (3) and (4) give $S_j/Z_j=O(K/b)=o(1)$ uniformly there. If $m_j<b$, use (5) repeatedly on consecutive intervals of length $l=\lceil 3b+K+2\rceil$ starting at $j$. Every full interval gives $|H_u|\ge2|H_v|$. The terminal ensures the last set is nonempty. Hence
$$
 Z_j\ge |H_j|\ge 2^{\lfloor (d-j)/l\rfloor}.
$$
By (3) this also gives $S_j/Z_j=o(1)$ uniformly, since $d/b$ grows faster than $b+\log K$. The remaining at most $\delta d+1$ ratios are bounded by one. Letting $\delta$ decrease to zero proves (2).

## 3. Truncating the allocation at any scale

We use Sections 2–3 of [Nine.md](Nine.md), with one detail concerning the last digit. For any $0\le s<k\le d$, put $w_j(x)=\lambda^{j-s} T^{\sigma_j(x)}$ on $s\le j\le k$. Use only the scales $s,\ldots,k$ in the telescoping estimate (1) of that paper. A high move at position $i\ge s$ now has last scale $b=\min(i,k)$.

In the allocation computation read digits $x_s,\ldots,x_{k-1}$ as usual, then use a **fictitious digit one** at position $k$ for every vertex. The weights $w_j$ still use the actual vertices. The relation $w_{j+1}/w_j=\lambda/T^{x_j}$ holds at every position $j<k$ needed in the proof. At a descent ending at a scale $b<k$ the digit at $b$ is positive, as before. At a descent capped at $k$, the fictitious digit ensures $1+P_1(p_k)\ge0$ for the last allocation in the notation of [Nine.md](Nine.md). Also the same following digit is used at $x$ and $x+e_{k-1}$. This makes the allocation proof valid up to the cap, including the case $k=d$.

The only missing collections are those at $j<b$ with $x\in E_j$. At each such position use the ordinary potential inequality and subtract its putative collection. This costs at most $C w_j(x)$ for a fixed constant $C$, since the finitely many linear payment functions are bounded on the state simplex. Among nonmissing collections there is still at most one exceptional position at which the earlier fall led directly to $x$.

Consequently the lower bound on the amount collected at $x\in H_s$ is
$$
 \sum_{j=s}^{b} w_j(x)-3w_s(x)+.001\,w_b(x)
   - C\sum_{s\le j<b:\ x\in E_j} w_j(x).
$$
Sum over sources and apply the truncated telescoping bound. Retain the positive endpoint contribution from $H_k$ alone. The result is
$$
 .001\,\lambda^{k-s} Z_k
 \ \le\ 3 Z_s+C\sum_{j=s}^{k-1}\lambda^{j-s}S_j.
 \tag{6}
$$

For fixed $s$ put $A_j=\lambda^{j-s}Z_j$ and $c_j=1000 C S_j/Z_j$. We have
$$
 A_k\le 3000 A_s+\sum_{j=s}^{k-1}c_j A_j
 \ \le\ 3000 A_s\prod_{j=s}^{k-1}(1+c_j),
$$
where the second inequality follows by induction and expansion of successive product differences. The product is at most $\exp(o(d))$ by (2). Taking $k=d$ gives
$$
 \log Z_s\ge(d-s)\log\lambda-o(d).
 \tag{7}
$$
All estimates are uniform in the indicated marks and cut.

## 4. Random reveal order with some missing neighbors

Take $s=\lfloor .112d\rfloor$ and $W(t)=\sum_{x\in V}t^{\sigma_s(x)}$. The bound (7) starts the entropy induction of [RandomOrder.md](RandomOrder.md) since $W(T)\ge Z_s$. The flow inequality for each $1<t\le T$ holds by the same telescoping from zero.

Only the neighbor injections of that paper require a correction. For each vertex $x$, at most $K$ of its possible increments and at most $K$ of its possible decrements are marked, by the first condition on $P$. In the random reveal order let $e_k'$ be the conditional probability before step $k$ that at least one of the two possible neighbors at position $J_k$ is marked. Then
$$
 \sum_k\mathbb E e_k'\le2K.
$$
This follows by conditioning back on the actual word and counting each position once. In each digit injection discard the marked neighbors. The resulting inequalities (7) and (8) of [RandomOrder.md](RandomOrder.md) have at most an additional $2e_k'$ error at step $k$. Their average additional error tends to zero in probability by the displayed estimate and $K=o(d)$.

All remaining steps, including the selection of good paths and the 120 scalar entropy comparisons, apply unchanged. They give
$$
 \liminf_{d\to\infty}\frac{\log |V|}{d}\ \ge L_0>.26022
$$
uniformly in the allowed marks. This proves the theorem.
