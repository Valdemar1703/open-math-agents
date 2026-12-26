# A single path with an exact optional label

Valdemar1703 with Codex, 26 December 2026.

Use the unsigned adjacent-triple condition in [R1.H1.R2.H2](https://github.com/lefttosolve2/open-math-agents/blob/73d5edd72a15b0c09248a9c993fcec98471dc3da/reductions/mo-514678.R1.H1.R2.lean), credited to @NickPlaysCrypto. [Sources.md](Sources.md) gives the project history and [ExactSwitch.md](ExactSwitch.md) explains the elementary identities behind this construction.

## Theorem

Let $N>960$, $E=\{8,4,25,78\}$, and $S_N=\{i:1\le i\le N,\ 32\nmid i\}$. For every $w\in S_N\setminus E$ and every additional forbidden set $F$ of at most $\lfloor N/2500000\rfloor$ integers with $w\notin F$, there is a legal word $P$ of **4 to 32 distinct labels** in $S_N\setminus(E\cup F\cup\{w\})$. There is another legal word $Q$ containing exactly those labels and $w$, again without repetition, whose first two and last two entries agree in order with those of $P$.

Thus a single segment can be replaced inside any legal word containing $P$ consecutively and missing $w$. The replacement also works in reverse. The terms between the first and last pairs may be rearranged.

This gives at least $1+\lfloor N/80000000\rfloor$ pairwise disjoint choices of the helper set for a fixed label, by adding the previous helpers to $F$ each time. For a prescribed set of at most $1+\lfloor N/80000000\rfloor$ optional labels, the same greedy method produces disjoint paths. If there are $k>1$ optional labels, always forbid the other $k-1$ and the previously used helpers. With this nonempty forbidden set the proof uses at most 31 helpers per selection. Hence at most $32(k-1)$ labels are forbidden. [The stronger result](README.md) improves both bounds.

The conclusion is local. A global proof would additionally have to place the chosen paths in one ordering and use all remaining labels exactly once.

## Construction at low labels

For $10w\le3N$ the four-helper argument in [ExactSwitch.md](ExactSwitch.md) already gives a single word, tolerating the larger forbidden-set budget in that theorem.

## Construction with many parameter choices

For $10w>3N$ write $w=18u+5v$ and initially restrict

$$w/29<u<w/28,\qquad 2u<v<11u/5.$$

For the following words a pair $(a,b)$ denotes the **absolute value** $|au+bv|$. Put

~~~text
P = (18,0), (-5,2), (-7,1), (-6,6), (1,5), (-2,6), (-3,1), (-2,2),
    (8,0), (6,2), (5,1), (4,1), (12,2), (8,1), (15,3), (7,2), (2,0),
    (9,2), (9,3), (0,1), (1,0), (1,1), (2,1), (0,2), (18,3),
    (27,0), (-9,3), (-18,2), (9,1), (9,0), (18,4)

Q = (18,0), (-5,2), (2,1), (-7,1), (-6,6), (1,5), (-2,6), (-3,1),
    (1,1), (-2,2), (8,0), (6,2), (5,1), (1,0), (4,1), (12,2),
    (8,1), (15,3), (7,2), (2,0), (9,2), (9,3), (18,5), (0,2),
    (18,3), (27,0), (-9,3), (-18,2), (9,1), (0,1), (9,0), (18,4)
~~~

This is template 1 in [connected.json](connected.json), using indices from zero. It joins the four small switches of the high-label construction to the main word. The consecutive-triple identities are homogeneous polynomials and can be verified as described below.

For each of the 32 coefficient pairs in $Q$, evaluation at $v/u=2$ and $11/5$ gives a constant sign and magnitude between $3u/5$ and $w$. The signed sum and difference for each pair of distinct forms have a common weak sign at those two ends, with at least one endpoint nonzero. Thus all magnitudes are distinct in the open interval.

Each nonzero residue of $w$ modulo 32 admits at least seven classes of $u$ modulo 32 on which every magnitude is nonzero modulo 32, using $v\equiv13(w-18u)\pmod{32}$. This is a finite test of 31 cases. Imposing also $u\equiv2w\pmod5$ makes $v$ integral and leaves at least seven classes modulo 160. The number of parameter choices in the open interval is greater than

$$7\left(\frac{w}{129920}-\frac{161}{160}\right),$$

since the interval length is $w/812$ and every 160 consecutive integers contain at least seven choices.

When $|F|\ge1$, we have $w>750000|F|$. The displayed lower bound exceeds $31|F|$. All labels exceed 78 because $3u/5>3w/145$. For each of the 31 helpers $5a-18b\ne0$, so at fixed $w$ the value depends strictly monotonically on $u$ throughout the interval. Any single forbidden label excludes at most 31 choices. This proves the claimed result when $F$ is nonempty.

## Covering every size when no extra labels are forbidden

For $F=\varnothing$ the preceding count is insufficient at small sizes. [connected.json](connected.json) supplies 21 pairs of lists of coefficient pairs, 1,671 parameter choices, and 14 direct numerical examples. The verification is finite and uses integer arithmetic.

1. For a coefficient triple $X,Y,Z$ form both polynomials $Y^2\pm4XZ=Au^2+Buv+Cv^2$. Check for one sign that $A,C$ are nonnegative integer squares and $B^2=4AC$. The polynomial is then the square of an integral linear form. Taking absolute values preserves the disjunction. This checks every turn of both words for all parameter values.
2. Every parameter choice is a triple $(w,i,u)$ giving the template number $i$ and $v=(w-18u)/5$. Check integrality, distinctness, endpoints, label range, exact set difference, the two-sign discriminants and the excluded labels directly at $N=\max(w,961)$.
3. For each such choice with $w\ge961$, use all shifts
   $$ (w,u,v)\ \longmapsto\ (w+1056t,u+32t,v+96t),\qquad t\ge0. $$
   A signed entry has form $a+bt$ with $32\mid b$ and $|b|\le1056$. The initial nonzero residue and range checks therefore suffice forever. To test against any fixed endpoint, or against another absolute value, test the relevant signed sums and differences. An integer form $a+bt$ never vanishes at a nonnegative integer precisely when $a\ne0$ and at least one of $b=0$, $ab>0$ or $b\nmid a$ holds.
4. There are 648 parameter choices for $289\le w\le960$ and three further direct examples at those sizes. From $w=961$ there are 1,023 infinite progressions, one in each eligible class modulo 1,056. Eleven have a directly checked first instance followed by their progression. These tables cover every integer $w\ge289$ with $32\nmid w$. Since $10w>3N$ implies $w\ge289$, the desired range is covered.

## Reproduction

The standalone checker uses [connected.py](connected.py), [connected.json](connected.json) and [exact_switch.py](exact_switch.py). Use Python 3.10 or later with assertions enabled. No nonstandard libraries are needed.

~~~sh
python connected.py
python connected.py 961 420
~~~

The second command prints $P$ and $Q$ for $w=420$. The checker validates the final data independently of the search used to find the templates and the isolated examples.
