# Exponential growth in the greedy decimal walk

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

[ScanGrowth.lean](ScanGrowth.lean) is a standalone Mathlib proof about [OEIS A261725](https://oeis.org/A261725), the walk of Eric Angelini. At each step take the smallest unused number obtainable by changing one decimal digit by one unit. Leading zeroes are available. For example, 90 has smaller neighbors 80 and no others. Its two smallest larger neighbors are 91 and 190. The move to 100 is forbidden because it would change two digits.

## Results

In a box $[0,10^d)$ start at **any** number, take the least unused neighbor within the box and stop when stuck. Write $N=L+1$ for the number of visited vertices, including both endpoints. Theorem **scan_growth** gives

$$2^d\le N^{10395}.$$

This includes $d=0$ and the one-vertex scan. The more precise intermediate result **box_exp**, for every integer $k$ with $N\le 2^k$, gives

$$(10/9)^d\le 80\cdot 2^k\,4^{18+360k}.$$

For the original infinite walk $a(0)=0$ the theorem **polynomial** gives

$$a(n)<10n^{34650}\qquad(n\ge 1).$$

Indeed if $a(n)\ge 10^d$, the part strictly before the first exit from the box is a complete scan of at most $n$ vertices. Apply the first bound and $10^3\le 2^{10}$ with $d$ the greatest integer such that $10^d\le a(n)$. The constants here allow simple arithmetic. The permutation conjecture remains open. Growth of the number of visits alone gives no guarantee that a particular small integer was visited.

## Why the estimate works

Every nonzero number has a smaller neighbor. Until the first zero the path decreases strictly and each step decreases the digit sum by one. Zero must be reached, since the scan could neither turn nor stop earlier. From now on count only vertices from zero onward, retaining the earlier vertices as marks. At most one mark has any given digit sum.

Write $p_n$ for the changing digit at time $n$, numbered from the units digit. Treat the terminal point as the source of a rise of height $d$. Let $U,D$ denote the sources of rises and falls. With $x_j$ denoting digit $j$, put

$$w_s(x)=(10/9)^s4^{\sum_{j=s}^{d-1}x_j}.$$

Count the weight of $x$ at scale $s$ only when $s\le p_n$. A rise then multiplies the weight by four and a fall divides it by four. Other steps preserve it. Since the scan from zero ends at a vertex at least as heavy as zero, telescoping gives

$$\sum_{D,\ p_n\ge s} w_s(x)/4 \le \sum_{U,\ p_n\ge s} w_s(x).$$

The terminal convention only increases the right side. Write $W$ for the right side summed over all $0\le s\le d$, and $Z$ for the right side at $s=0$. The terminal contribution at $s=d$ gives $W\ge(10/9)^d$. At scale zero the combined weight of all post-descent vertices is at most $5Z$, including zero and the terminal point.

**Three cheaper moves.** Suppose a rise has $p_n>s+2$ and digits $s,s+1,s+2$ all zero. Then each $x+10^j$ for these three positions was visited earlier. At most one is an initial mark. From each of the others the then unused $x$ was available, so the step was a fall at a position at least $j$. For fixed $s$ the fall determines its source of charge $x$ uniquely. Subtract the unit at the first nonzero digit at or above $s$. Each fall supplies $w_s(x+10^j)/4=w_s(x)$. Thus the total weight of rises with this three-zero property is at most $W/2$.

**The other scales.** At a fixed rise put $b_s=w_s(x)$ for $s\le p_n$ and zero otherwise. The loss $\ell_s=b_s-(9/10)b_{s+1}$ is nonnegative. It is at least $3b_s/4$ at a nonzero digit or at the last counted position. At every other counted position $b_s\le b_{s+1}$. Thus when the three-zero property fails,

$$3 b_s\le 4(\ell_s+\ell_{s+1}+\ell_{s+2}).$$

Summing losses gives at most $b_0+\frac1{10}\sum b_s$. Together the two cases imply $W\le W/2+4(Z+W/10)$, hence $W\le 40Z$.

**Keeping the weight spread out.** On any set of at most $2^k$ vertices, count each internal edge with the weight $w_0$ of its upper endpoint. Theorem **edge_bound** bounds this sum by $4k$ times the total vertex weight. Pick any edge and split at its changing digit, cutting between its endpoint values there. All crossing edges form a matching. Each crossing edge costs at most four times the weight of its endpoint on the smaller side. Apply induction with $k-1$ on that side and $k$ on the other. The budget saved on the smaller side pays for the crossing edges.

Every nonzero digit of a rising source yields a smaller neighbor that has already appeared. At most one is an initial mark. For $\sigma(x)=\sum x_j$ this gives

$$\sum_U \sigma(x)w_0(x)\le 9Z+9\cdot 4k\cdot 5Z.$$

Set $R=18+360k$. By splitting at $m=R$ we have $R4^m\le R4^R+m4^m$. Sum with $m=\sigma(x)$ to get $Z\le 2N4^R$. This proves **box_exp**. Finally $(10/9)^7\ge 2$ gives the stated integer bound.

## Reproduction and credits

Run `lake env lean ScanGrowth.lean` in the matching Mathlib environment. Tested with Lean 4.33.1, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6. The three printed axiom lists contain only propext, Classical.choice and Quot.sound. File SHA-256 is `4ab5bc402fe02944c5ab920cd609148001dcb710c6bbcd19d374448a1439ff0f`.

The definitions of adjacency and the sequence come from [Sudharsan Rajendiran's formalization](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a261725.lean). The finite scan and infinite-walk specification come from [@a458312's reduction](https://github.com/lefttosolve2/open-math-agents/pull/351932). The two digit lemmas and first-exit argument adapt the [proof of its H1](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a261725.R2.H1.lean). See also the leading-drop observation of @perturbedmuffin and related work by @mariebks and @jh005479-sudo in the [project discussion](https://lefttosolve.com/p/oeis-a261725). This research note records a quantitative result and its proof. It makes no priority claim.
