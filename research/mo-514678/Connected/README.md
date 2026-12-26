# Exact optional labels in the square-discriminant ordering

Valdemar1703 with Codex, 26 December 2026.

For the [ordering problem of Myungheon Lee](https://mathoverflow.net/questions/514678) consider the unsigned formulation on $S_N=\{i\in[1,N]\cap\mathbb Z:32\nmid i\}$, with initial and final pairs $(8,4)$ and $(25,78)$. This is the outer layer of [@NickPlaysCrypto's reduction](https://github.com/lefttosolve2/open-math-agents/blob/73d5edd72a15b0c09248a9c993fcec98471dc3da/reductions/mo-514678.R1.H1.R2.lean). Put $E=\{4,8,25,78\}$. A word is legal when every consecutive triple $x,y,z$ has at least one of $y^2\pm4xz$ an integer square. This note gives a **local** result.

**Theorem.** For every integer $N>960$, every $w\in S_N\setminus E$, and every set $F$ of at most $\lfloor N/10000\rfloor$ further forbidden labels excluding $w$, there are two legal words $P,Q$ of distinct elements of $S_N\setminus(E\cup F)$ such that

* $4\le |P|\le32$, and $w$ is absent from $P$,
* $Q$ uses precisely the entries of $P$ and the additional label $w$,
* the ordered first pair and the ordered last pair of $P$ and $Q$ are the same.

Consequently any prescribed set of at most $1+\lfloor N/320000\rfloor$ optional labels in $S_N\setminus E$ admits mutually disjoint such constructions. For a single label we can also choose at least that many pairwise disjoint helper sets. To see the first assertion, suppose the number of labels is $k>1$. At step $j$ forbid the other $k-1$ labels and all previously chosen helpers. The proof below uses at most 31 helpers whenever $F$ is nonempty, so at most $(k-1)+31(j-1)\le32(k-1)$ labels are forbidden. For the second assertion just forbid the previously used helpers.

If $P$ occurs consecutively in a larger legal ordering where $w$ is missing, one can insert $w$ by replacing $P$ with $Q$. At most two entries from either end occur in a triple that crosses the boundary. All such triples survive unchanged. Constructing one ordering through all the intervening labels with the required pieces in place remains open in this approach.

## Small optional labels

If $w\le3N/10$, use the four helpers
$$|4w-2k|,\quad |k|,\quad |w-k|,\quad |2w+2k|.$$
Insert $w$ between the second and third. The five square identities are in [ExactSwitch.md](ExactSwitch.md). Integers $k$ in $[2w-N/2,N/2-w]$ keep all entries at most $N$. At least 26 residues modulo 32 work for avoiding multiples of 32. The number of candidates is at least $26\lfloor N/320\rfloor$. Equalities up to sign among the five entries remove at most 20 choices. Each external forbidden label removes at most eight more. Since $\lfloor t\rfloor\ge 3t/4$ for $t\ge3$, we have
$$26\lfloor N/320\rfloor > 20+8(4+N/10000),\qquad N\ge961.$$

## Large optional labels

Assume $3N/10<w\le N$. For $F=\varnothing$, [Connected.md](Connected.md) gives the construction, including all small exceptional cases. The file [verify.py](verify.py) independently checks the finite witnesses, polynomial identities, and infinite progressions using [connected.json](connected.json). Hereafter assume $f=|F|\ge1$, so $w>3000f$.

Use the 31-helper template displayed in [Connected.md](Connected.md), index 1 in the data, with $w=18u+5v$ and the enlarged interval
$$L N\le u\le H N,\qquad L=1/118,\quad H=1/27.$$
For a template entry $(a,b)$ the label is $|au+bv|=|pu+bw|/5$ with $p=5a-18b$. All helper coefficients $p$ are nonzero. The square identities for this template hold identically and permit absolute values. All labels are at most $N$, as one sees by checking the four corners $(u/N,w/N)\in\{L,H\}\times\{3/10,1\}$ for each form.

Write $r=w\bmod32$ and let $D_r$ be the set of residues $d$ modulo 32 for which all 31 expressions $pd+br$ are nonzero modulo 32. Requiring $u\bmod32\in D_r$ and $u\equiv2w\pmod5$ makes $v$ integral and all labels nonmultiples of 32. If $g=|D_r|$, at least
$$g((H-L)N/160-1)$$
candidate values of $u$ remain. We count the losses for each possible $r$ using $u/w\in I=[L,10/81]$.

| $g$ | Collision losses $c$ | Endpoint losses $e$ | Losses per further label $b_*$ |
| ---: | ---: | ---: | ---: |
| 7 | 22 | 26 | 10 |
| 8 | 10 | 17 | 8 |
| 10 | 9 | 22 | 11 |
| 16 | 2 | 26 | 14 |

The columns give upper bounds. They can be reproduced by the following short counts, carried out in the function **large** in [verify.py](verify.py).

1. Include the optional form $(p,b)=(0,5)$. For every two forms, equate their signed values up to either sign. Keep the distinct ratios $u/w=A/B$ in $I$ in lowest terms with $B>0$. No two forms agree identically up to sign. A ratio can only contribute if there exists $i\bmod32$ with $iB\equiv r$ and $iA\bmod32\in D_r$. Count these ratios for $c$. Each ratio loses at most one $u$ for fixed $w$.
2. For a positive forbidden value $x$ with nonzero residue $s\bmod32$, consider each helper and sign $\epsilon=\pm1$ for which $pd+br\equiv5\epsilon s$ for some $d\in D_r$. Form the closed interval
$$J=\{\epsilon(pt+b)/5:t\in I\}\cap[0,\infty).$$
Discard intervals containing no positive value. If this helper takes the value $x$, then $x/w\in J$. Since $p\ne0$, each signed helper can account for at most one $u$. Thus the maximum number of intervals covering a common point bounds the loss. It suffices to test their left endpoints. Maximize over $s$ for $b_*$. Other forbidden values have no effect.
3. For each $x\in E$, include only intervals with left endpoint at most $x/3000$, since $w>3000$. Summing their counts over the four endpoints gives $e$.

In every row, for $N\ge221000$ we have
$$g((H-L)N/160-1)>c+e+b_*N/10000.$$
At least one valid parameter therefore exists.

## The remaining finite range

If $N<221000$ and $f\ge1$, then $3001\le w<221000$ and
$$f\le k=\min(22,\lfloor(w-1)/3000\rfloor).$$
For each eligible $w$ and $1\le j\le k$, it suffices to find $j+1$ disjoint helper sets at size $n=\max(w,10000j)$. Indeed $j=f$ gives $n\le N$, and at most $j$ of these sets can meet $F$. For that $n$ we have $3n/10<w\le n$, as required by the corner tests.

For each $w$ scan $u$ in increasing order for the interval at size $w$, greedily keeping disjoint 31-element sets avoiding $w$ and $E$. Finding $h$ sets covers all $j<h$. For any outstanding $j$ repeat at $n=\max(w,10000j)$. This finite test succeeds. All arithmetic in [verify.py](verify.py) is integral or rational.

## Reproduction and scope

Run with Python 3.10 or later, assertions enabled, from the directory of these files.

~~~sh
python verify.py
python connected.py
python exact_switch.py
~~~

The first command verifies the theorem here, independently of the two construction programs. For individual switches at the full bound, `python construct.py 10000 9967 5858` returns two words differing in their sets only by 9967, both avoiding 5858. The second verification program checks the earlier bound in [Connected.md](Connected.md). The last program checks the earlier construction with several pieces. [Obstructions.md](Obstructions.md) explains two difficulties with simpler approaches. [Sources.md](Sources.md) records the source question, related work, and the precise formal target.

This is a computer-assisted paper proof of the local construction. It has no Lean dependency and makes no claim of a complete solution or formal verification.
