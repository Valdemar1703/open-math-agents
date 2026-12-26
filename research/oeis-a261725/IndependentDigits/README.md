# Independent digit tests on repeated rises of A261725

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

[RepeatedRises.lean](RepeatedRises.lean) is a standalone Mathlib proof about the [greedy decimal walk](https://oeis.org/A261725). It includes [the exponential scan bound](https://github.com/Valdemar1703/open-math-agents/tree/039a5b74848b5c8f646663af8caa562693ef1d69/research/oeis-a261725/ScanGrowth/), a quantitative application of Sauer–Shelah, and a strengthened unconditional form of the counting argument behind [#373603](https://github.com/lefttosolve2/open-math-agents/pull/373603). The permutation conjecture stays open.

## Statement

Start anywhere in $[0,10^d)$ and keep taking the least unused neighbor within the box until stuck. A neighbor differs in one digit by one unit, allowing leading zeroes. Number the digit positions from zero. Write $b=\lfloor d/200000\rfloor$.

There are absolute constants $C,D>0$ with the following property for **every** $d\ge D$ and **every** starting point. We can choose

* a position $b\le h<d$ and a digit $a\le 8$,
* a fixed suffix $r$ of length $b$,
* a threshold $1\le q\le 9$,
* a set $I$ of at least $d/C$ positions in $[b,d)$ excluding $h$.

Every binary pattern on $I$ occurs at a source of an actual move changing digit $h$ from $a$ to $a+1$, with the entire suffix equal to $r$. A bit at $i$ is true exactly when digit $i$ is at least $q$. Every cheaper neighbor of that source has already occurred. The same choice of $h,a,r,q,I$ works for all the patterns. Only the time of the move depends on the pattern.

For example, with $q=4$ and $I$ consisting of two positions, this demands four moves. The two tested digits may be below four together, above or equal to four together, or on opposite sides in either order. The other unspecified digits may vary freely. The theorem supplies witnesses for tests. It does not assert that the walk contains an axis-aligned cube with all other digits fixed.

## Proof

1. **Count rises above a suffix.** Let $U$ count upward moves changing a position at least $b$. The digit sum at these positions starts at most $9d$. Each fall in these positions consumes one unit, so there are at most $2U+9d$ changes of the high part. Every high row contains at most $10^b$ visited vertices. Thus a scan visiting $N$ vertices satisfies $N\le (2U+9d+1)10^b$.

2. **Hold the move fixed.** Choose the most frequent pair of height and source suffix, then the most frequent old digit at that height. These sources form a set $W$ with
$$N\le 99(d+1)(|W|+1)10^{2b}.$$
The known lower bound $2^d\le N^{10395}$ leaves room for both suffix factors. Squaring after substitution and using $16b\cdot 10395\le d$ gives
$$2^d\le (99(d+1)(|W|+1))^{20790}.$$

3. **Extract independent tests.** Encode a decimal word as the subset of the $9d$ tests $(i,q)$ that it passes. Write $F$ for this family and $H$ for the sets of tests on which it realizes every binary assignment. The family has $|F|=|W|$ and Mathlib's Sauer–Shelah inequality gives $|F|\le |H|$. If every set in $H$ has size at most $t$, then for $X\ge1$
$$|F|\le X^t\sum_{P\subseteq [9d]} X^{-|P|}=X^t(1+X^{-1})^{9d}.$$
For fixed $A,M$, choose $X=2^j$ with $(1+X^{-1})^{27A}\le 2$. For all sufficiently large $d$, also $(2M(d+1))^{3A}<2^d$. If $t\le d/(3Aj+1)$, cubing the lower bound $2^d\le (M(d+1)(|F|+1))^A$ gives a contradiction via the preceding inequality. One of the nine thresholds accounts for at least a ninth of a large shattered set. Its positions cannot include $h$ or any position below $b$, since those digits are constant throughout $W$.

4. **Use greediness.** Every neighbor smaller than the chosen successor must already have appeared. The result therefore includes every low-digit neighbor in the earlier visited set for each selected source.

A remaining obstacle is to deduce coverage of a specified small number. A set of words with one low suffix forbidden can still realize all high patterns on the other suffixes. The order of visits and the constraints imposed by greediness must play a further role.

## Sources and checks

The problem is due to Eric Angelini. The adjacency definition follows [Sudharsan Rajendiran's formalization](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a261725.lean). The finite scan and some elementary digit arguments follow @a458312's [reduction](https://github.com/lefttosolve2/open-math-agents/pull/351932) and [proof of its H1](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a261725.R2.H1.lean). See also @perturbedmuffin's leading drop and the earlier discussion of suffixes and recurrence by @mariebks and @jh005479-sudo [at Left to Solve](https://lefttosolve.com/p/oeis-a261725).

Run `lake env lean RepeatedRises.lean` in the matching Mathlib workspace. Verified on Lean 4.33.1 with the three theorem audits reporting only propext, Classical.choice and Quot.sound. File SHA-256 is `d1884afa2093a9c0af3b60d199083d2d20fde2bd15c93239d417617ace2c09a7`.
