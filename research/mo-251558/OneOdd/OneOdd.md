# One odd component in the revised ST conjecture

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Theorem.** Let $P=(0,1,\ldots,n)$, $n\ge3$, be a path. Add finitely many independent vertices called hubs, joined only to vertices of $P$. Suppose each hub adjacent to both $x-1$ and $x+1$ for some $x$ has at least one further neighbor. Delete the edges of $P$ and count the components that avoid both endpoints and contain an odd number of path vertices. If the count is **at most one**, then the original graph contains a strictly longer path from $0$ to $n$.

In particular this proves the corresponding case of [MathOverflow 251558](https://mathoverflow.net/questions/251558) and of [Du and Zhan, Conjecture 4](https://arxiv.org/pdf/2612.21926). The assertion for zero odd components is already known. The new argument here concerns one. For a contiguous part of a larger path one can use only its contacts and discard any hubs, provided the hypotheses hold for that smaller instance. The longer path then splices back into the original path.

**Idea.** With one possible omission, parity gives a detour that can only break even by replacing a single vertex $x$ by a hub. Turn this particular hub into a required vertex by toggling its third edge. The possible omission moves to its third contact. A closed chain of such replacements can be rewired for a strict gain. This also keeps extra spokes of high-degree hubs out of the way.

This is a paper proof. The general case with several odd components remains open here.

## 1. Two parity facts

Let $B$ be the graph with just the hub edges. There is a subgraph $B_0$ in which all hubs have even degree and all internal path vertices have odd degree except for a single chosen path vertex in the odd component, if present. The endpoints have unrestricted parity. Indeed, prescribe parities of even total on each connected component, using an endpoint to balance the total when available. Pair the vertices prescribed odd in each component and take the symmetric difference of paths joining the pairs.

We use the following version of Thomason's rotation argument. In a finite undirected simple graph $H$ with specified endpoints $s,t$, let $W$ be a set of required vertices. Assume $W$ contains a vertex other than $s,t$ and that every vertex except $s,t$ has odd degree exactly when required. Then the number of simple $s$–$t$ paths containing $W$ is even.

To see this, membership of $t$ in $W$ can be adjusted to hold exactly when its degree is even, without changing the count. Count moves on simple paths starting at $s$ and containing $W$. At the free end $v$ one may append a new neighbor, delete $v$ if optional, or rotate at any earlier neighbor other than the preceding vertex. The rotation keeps the prefix through that neighbor, then goes to $v$ and traces the old suffix backwards to the successor of the pivot. Appending and deleting are inverse, and rotation at the same pivot reverses the move. No move is fixed. The number of moves at each path is $\deg_H(v)-\mathbf 1_{v\in W}$. Its parity is odd exactly when $v=t$. This proves the claim.

See [@oceancheol's checked proof for the zero-component case](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-251558.R1.H1.lean) for both parity ingredients, and [the later subpath criterion](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-251558.R1.H2.R1.H2.R1.H2.R1.lean) for the use of optional positions. Related parity arguments appear in [Wu and Zhang](https://arxiv.org/pdf/2502.10657) and [Li and Liu](https://arxiv.org/pdf/2406.07942).

## 2. Counting the available positions

Assume for contradiction that there is no longer path. A hub cannot have consecutive neighbors, since it could be inserted between them.

Let $X$ be a set of pairwise nonconsecutive internal positions. A path $Q$ between the endpoints that visits all path vertices outside $X$ omits a subset $Y\subseteq X$. If it uses $b$ hubs, its length is $n-|Y|+b$, so $b\le |Y|$. Exactly $2b$ of its edges are hub edges. It uses $n-|Y|-b$ original path edges, at most $n-2|Y|$ since all positions of $Y$ are isolated on $P$. Thus
$$
b=|Y|,\qquad
Q\text{ uses every original path edge not incident to }Y .
$$
At each retained position, the number of hub edges in $Q$ is exactly the number of missing neighbors on $P$. Equivalently, the multiset of path endpoints of its hub edges is the multiset union of the pairs $\{y-1,y+1\}$ over $y\in Y$.

If there is no odd component, take $H=P\cup B_0$ and require all internal positions. The parity lemma gives another path. The count above with $X$ empty leaves only $P$, a contradiction.

## 3. Reconnecting a cycle of cuts

We record a useful observation about a path. Make $k\ge2$ disjoint cuts at pairwise nonconsecutive centers. At each ordinary center $x$ the cut removes either the edge $x-1,x$ or $x,x+1$. The cut has two ends, the center $x$ and its chosen neighbor. One distinguished cut may be fixed. It can also be made by deleting its center and using its two neighbors as ends. Any deletion must leave the other cuts intact. The cuts split the path into $k+1$ segments, allowing singleton segments with two end incidences.

Suppose there is a cyclic ordering of the cuts and a different hub for each link to the next cut. At an ordinary cut the incoming link can use the center and the outgoing link can use **either** neighbor. Thus the assignment of the two links to the left and right segments is freely reversible. At the one fixed cut we just need a feasible assignment to its two ends.

Then there is a single path between the original endpoints using all links and segments. To prove this, temporarily add a formal edge between the original endpoints. Any assignment gives a union of cycles, counting end incidences separately. If the two links at a free cut are in different cycles, reversing the assignment merges the two cycles. Although the cut edge moves, the center is simply transferred between the adjacent segments. Their order and external incidences are unchanged. If no such reversal remains, all links are in one cycle since consecutive links in the prescribed cyclic ordering agree in component at every cut except possibly one. Every segment is incident with a link, so this is the only cycle. Remove the formal edge. We have gained $k$ hubs and lost at most one vertex.

The same argument permits one fixed cut along an edge just outside a list of free centers, whenever that edge meets none of the centers and cannot be the edge of a free cut. Shared neighbors are harmless because the two incidences of a singleton segment are distinguished.

## 4. A chain cannot turn back

Call a hub a replacement at $x$ if it sees both $x-1$ and $x+1$. Consider a sequence of distinct pairwise nonconsecutive internal positions $x_1,\ldots,x_k$ with distinct replacements $h_i$ at $x_i$ for $i<k$. Suppose $h_i$ also sees $x_{i+1}$.

* No $h_i$ sees either neighbor of any later center $x_j$. For $j=i+1$ this follows from the prohibition on consecutive contacts. For $j>i+1$, a contact at $x_j\pm1$ gives a cycle of cuts at $x_{i+1},\ldots,x_j$. Use the links $h_{i+1},\ldots,h_{j-1}$ in that order. At $x_j$ cut the edge to the extra contact, then use $h_i$ from that contact back to $x_{i+1}$. Section 3 gives a longer path.
* If $h_k$ is any replacement at $x_k$, it consequently differs from all earlier replacements. No contact $w$ of $h_k$ other than $x_k-1,x_k+1$ can equal or be consecutive to an earlier $x_j$. For $w=x_j$ use the cycle $x_j,\ldots,x_k$ with links $h_j,\ldots,h_k$. For $w=x_j\pm1$ delete $x_j$ at the distinguished cut. Use $h_k$ to arrive at $w$ and $h_j$ to leave from the opposite neighbor of $x_j$. Again Section 3 gives a strict gain.

In particular the centers in any such chain have mutual distances at least three. Distance two would give the earlier replacement a contact at a neighbor of a later center. Also a replacement at any center has no contact at either neighbor of any other center, by the two conclusions applied to prefixes.

## 5. Forcing the chain

Let $x_1$ be the exceptional internal position of Section 1. In $P\cup B_0$ require every internal path vertex except $x_1$. Since $n\ge3$, at least one internal vertex is required. The parity lemma gives a path other than $P$. By Section 2 it replaces $x_1$ by a hub $h_1$.

Suppose replacements $h_1,\ldots,h_k$ at $x_1,\ldots,x_k$ have been obtained, connected as in Section 4. The edges from $h_i$ to the two neighbors of $x_i$ are present in our current graph. Our graph at this point is $P\cup B_0$ with the edges $h_i x_{i+1}$ toggled for $i<k$. Choose a contact $w$ of $h_k$ other than its two replacement contacts. Such a contact exists by hypothesis. By Section 4 and the prohibition on consecutive contacts, $w$ is distinct from and nonconsecutive to every center.

Toggle the edge $h_k w$, adding it if absent and deleting it if present. Require all $k$ hubs and all internal path positions other than the centers and $w$. The parities are exactly right. Indeed the toggle makes $h_k$ odd, and if $w$ is internal makes it even. We have a path satisfying the requirements, obtained by simultaneously replacing all $x_i$ by $h_i$. The toggles did not remove the two replacement edges at any center. Hence by parity there must be a different path $Q$ satisfying the same requirements.

Section 2 applies with the centers and, if internal, $w$ as the only possible omissions. Every required hub $h_i$ has to use precisely its two replacement contacts. Section 4 excludes the neighbors of all the other centers. For $h_k$ the two neighbors of $w$ are excluded because $h_k$ sees $w$ in the original graph. If $w$ is internal, apply the first part of Section 4 with the extended list ending at $w$ to exclude these contacts also for earlier hubs. If $w$ is an endpoint, it cannot be omitted and its neighbors are irrelevant.

Thus all $x_i$ must be missing from $Q$. For internal $w$ the extended list has mutual distances at least three by Section 4. Each required hub therefore uses positions that can only be freed by omitting its own center. If these were the only omissions, Section 2 would force exactly the simultaneous replacement path already found. Consequently $w$ is internal and missing too. There is precisely one further hub, which must use the two neighbors of $w$. Set $x_{k+1}=w$ and take this hub as $h_{k+1}$. This proves the induction step.

There cannot be arbitrarily many distinct internal positions. This contradiction proves the theorem. $\square$

## Consequence for prescribed edges

Suppose a longest cycle through an edge $e$ in a 3-connected finite simple graph is induced. A triangle cannot be such a cycle. An outside component has all three triangle vertices as contacts, so one can lengthen an edge other than $e$. Delete $e$ and contract each component outside the cycle to a hub, suppressing parallel edges. Every hub has at least three contacts by 3-connectivity. A longer path between the ends of $e$ in this model lifts to the original graph by joining the two contacts through each used component. This is the contraction in [Du and Zhan, Theorem 3](https://arxiv.org/pdf/2612.21926).

The theorem now forces at least **two** components in the incidence graph of cycle vertices and outside components that meet an odd number of cycle vertices and avoid both ends of $e$. In particular such a cycle has at least eight vertices, and at least three components outside it. Here the incidence graph contains no cycle edges.
