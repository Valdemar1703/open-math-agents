# Arbitrarily many independent deletions with fixed signs

Valdemar1703 with Codex, 26 December 2026.

Let $S$ be the set of positive nonmultiples of 32. The signed test on a consecutive triple $x,y,z$ is that $y^2-4xz$ be a square in $\mathbb Z$. All the results in this note use the signed test itself. No sign has to be changed after a deletion.

**Infinite theorem.** There is a two-sided ordering of $\mathbb Z$ satisfying the signed test in which a set of signed labels of density one can be deleted independently. In precise terms, a single ordering $(a_i)_{i\in\mathbb Z}$ and a single set $D\subseteq\mathbb Z$ work for every subset $D'\subseteq D$, even an infinite one. Removing the entries in $D'$ leaves a two-sided legal word. The number of mandatory labels in $[-X,X]$ is $O(\sqrt X)$ and $|a_i|=O((1+|i|)^{14})$.

The same construction gives a one-sided ordering of $S$ satisfying the unsigned condition with a set of optional labels of relative density one. The polynomial bound is a simple explicit one. A stronger growth estimate using a separate probabilistic construction is outside this proof.

**Finite theorem.** Let $M\ge78$, $E=\{8,4,25,78\}$, and $T$ any subset of $\{1,\ldots,M\}\setminus E$. There is a signed legal word with distinct magnitudes, beginning $8,4$ and ending $25,78$, whose labels of magnitude at most $M$ are exactly $E\cup T$, all positive. Each element of $T$ can independently be deleted. All other magnitudes belong to $S$, exceed $M$ and are at most $2^{546}M^7$. At most $85|T|+85$ entries are mandatory.

In particular, choosing $T=(S\cap[1,M])\setminus E$ and taking absolute values gives a single legal unsigned word from which every subset of these low labels can be selected. The additional large labels are essential to this construction. It does not resolve the bounded-interval requirement of [R1.H1.R2.H2](https://lefttosolve.com/p/mo-514678.R1.H1.R2.H2).

## Two ingredients

First, the [bridge theorem](Bridge.md) allows prescribed **signed** pairs with four distinct nonzero magnitudes in $S$. We can retain the signs of the constructed word and avoid a prescribed finite set of magnitudes. Indeed the preparation steps use signed coordinates, the four-block identities are signed, and the final two factors restore the input signs exactly. The square tests, all bounds and disjointness use only the assumptions on the magnitudes. In [bridge.py](bridge.py) this version is available with the option **signed=True**. The option **avoid_through** additionally forbids new magnitudes in an initial interval, without forbidding the endpoints.

Second, for positive $w$ and $u>3w$ take the switch

```math
2u-4w,\quad u,\quad [w],\quad w-u,\quad -2w-2u .
```

Here the brackets indicate the optional entry. This signs the four-helper switch in [ExactSwitch.md](https://github.com/Valdemar1703/open-math-agents/blob/3e504558e5b56e2016924069fa139ef03baee752/research/mo-514678/Connected/ExactSwitch.md). The three signed discriminants with $w$ present have square roots up to sign $u-4w,2u-w,u+3w$. With $w$ absent, the two roots are $3u-4w,3u+w$. The first two and last two entries remain unchanged.

The four helper magnitudes are $2u-4w,u,u-w,2u+2w$. At most six residue classes of $u$ modulo 32 violate membership of one of these in $S$. At most six choices give an equality between two helpers. Each forbidden positive magnitude excludes at most four choices since the magnitudes are increasing affine functions of $u$. All exceed $w$.

## Infinite word

Start the positive half of the index set with $8,4$. At stage $n\ge1$ let $w$ be the least unused positive magnitude, and let $m$ be the number of earlier entries. Choose

```math
3w+n^2 < u \le 3w+n^2+32(m+1).
```

At least $26(m+1)$ choices pass the residue tests, more than the $4m+6$ possible further losses. The four fresh helpers therefore exist and have magnitudes greater than $n^2$. Connect the last two entries already written to the first two of the switch using the signed bridge. Forbid all earlier magnitudes, all switch magnitudes and all magnitudes through $n^2$, except of course for the prescribed bridge endpoints. Append the resulting word and the switch with their common pairs overlapped. Include $w$ at this stage.

At most 81 bridge helpers, four switch helpers and one optional label are added, so $m=O(n)$ and $w=O(n)$. The terminal pair of each stage consists of the last two switch helpers, of magnitude $O(n^2)$. The bridge has endpoints of magnitude $O(n^2)$ and $O(n^2)$ forbidden magnitudes. The bound in [Bridge.md](Bridge.md) gives $O(n^{14})$ for all new entries.

Every positive magnitude is eventually present because at each step the smallest missing one is included. Each stage adds at most 85 mandatory entries, all of magnitude exceeding $n^2$. At most $2+85\lfloor\sqrt X\rfloor$ mandatory entries have magnitude at most $X$. The number of stages through any index is at most linear in that index. This proves the claimed growth estimate for the half-word.

Now reflect the resulting signed sequence $a_1,a_2,\ldots$ through zero to form

```math
\ldots,-a_2,-a_1,0,a_1,a_2,\ldots.
```

This is a permutation of $\mathbb Z$. The central three tests hold directly. All other tests are preserved by negation and reversal. The optional entries in the first half constructed and their negatives in the reflection form $D$. Each switch can be used in either form with the same signs at its boundaries, so arbitrary deletions from $D$ preserve legality. Each half still contains infinitely many mandatory entries. The bound for $[-X,X]$ follows by doubling the half-word bound and adding 1.

To give the one-sided version on $S$, choose at each step the least missing member of $S$ and take absolute values at the end. The same proof works since the missing member is still $O(n)$.

The threshold $n^2$ can be replaced by any increasing unbounded sequence $H_n$ of integers. This makes the mandatory counting function at most $2+85|\{n:H_n<X\}|$ on one side and permits arbitrarily sparse mandatory sets, at the cost of the corresponding growth bound.

## Finite word

Suppose first $k=|T|>0$. Choose a switch for each $w\in T$ with $3M<u\le3M+32k$, avoiding all earlier helpers. This is possible since $26k>16(k-1)+6$. Each helper has magnitude strictly between $M$ and $72M+1$.

Starting at $8,4$, connect to the first switch, then from each switch to the next, finally connecting to $25,78$. At each bridge forbid all magnitudes at most $M$, all switch helpers and all earlier bridge helpers, apart from the two required pairs. There are at most $M+4k+81k\le86M$ forbidden magnitudes. The bridge bound is at most

```math
2^{500}(72M)^4(87M)^3 \le 2^{546}M^7.
```

The mandatory count is at most $4+4k+81(k+1)=85k+85$. If $k=0$ simply connect the two endpoint pairs directly with the corresponding exclusions. The signed switch identities justify independent deletions.

## Reproduction

[universal.py](universal.py) and [bridge.py](bridge.py) suffice.

~~~sh
python universal.py --finite 80 --only-S
python universal.py --steps 80
python universal.py --steps 80 --only-S
~~~

The first produces and checks a word of length 4,965 with 74 independent low labels. The second checks a two-sided signed prefix of length 10,541 with 160 optional signed labels. The third checks a one-sided prefix for $S$ with 80 optional labels. Add **--print-word** to print the actual entries and optional set. The examples verify every turn before deletion, every local switch after deletion, the word with all optional labels removed, and several asymmetric deletion patterns.
