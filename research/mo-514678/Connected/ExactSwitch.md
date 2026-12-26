# An exact local construction for MO 514678

Valdemar1703 with Codex, 26 December 2026.

## Result

Write $S_N=\{i:1\le i\le N,\ 32\nmid i\}$ and $E=\{8,4,25,78\}$. A word of distinct positive integers is legal if each consecutive triple $x,y,z$ has $y^2+4xz$ or $y^2-4xz$ an integer square. This is the unsigned condition in [the scale-32 reduction](https://github.com/lefttosolve2/open-math-agents/blob/73d5edd72a15b0c09248a9c993fcec98471dc3da/reductions/mo-514678.R1.H1.R2.lean).

**Theorem.** For $N>960$, $w\in S_N\setminus E$, and any set $F$ of at most $\lfloor N/125000\rfloor$ additional forbidden integers with $w\notin F$, one can choose at most 24 distinct labels in $S_N\setminus(E\cup F\cup\{w\})$. They admit two arrangements into the same number of disjoint legal words, one using exactly the chosen labels and the other also using $w$. The number of words is at most five. Each word has at least four entries. For each word its first two and last two entries are identical in the two arrangements.

Thus either arrangement can be substituted into a longer legal word, provided the short words already occur there as disjoint consecutive pieces and no label is duplicated. All triples crossing the boundaries are unchanged.

The theorem treats every size and preserves both boundary turns exactly. It does not construct an ordering of the whole complement, or show that the required pieces can be incorporated simultaneously into one path.

## Low labels

Absolute values may be taken entrywise in any algebraic identity below. The sign of $xz$ may change, and the admissibility criterion permits either sign.

Put $a=4w-2k$, $b=k$, $d=w-k$, $e=2w+2k$. The two words and square witnesses, prior to taking absolute values, are

| Word | Signs of $4xz$ | Square roots up to sign |
| --- | --- | --- |
| $a,b,w,d,e$ | $+,-,+$ | $4w-k,w-2k,3w+k$ |
| $a,b,d,e$ | $+,+$ | $4w-3k,w+3k$ |

All identities follow by expansion. Choose any integer $k$ in

$$2w-N/2\le k\le N/2-w.$$

When $10w\le3N$ the four helper magnitudes are at most $N$. The interval contains at least $\lfloor N-3w\rfloor$ integers. The forbidden zero residues of $a,b,d,e$ exclude at most $2+1+1+2=6$ classes of $k$ modulo 32. Thus at least $26\lfloor (N-3w)/32\rfloor$ choices remain. None of the five forms are equal up to sign as polynomials in $k$, since $w>0$. At most 20 choices are lost to equalities up to sign among the five entries. Each external forbidden label excludes at most eight choices.

If $w\le 3N/10$, it is sufficient to avoid $4+|F|$ external labels. Indeed

$$
26\lfloor N/320\rfloor>20+8(4+N/125000)\qquad(N\ge961).
$$

For the auxiliary switches below $w\le N/5$, so one can avoid $25+|F|$ external labels by

$$
26\lfloor N/80\rfloor>20+8(25+N/125000)\qquad(N\ge961).
$$

Both inequalities follow from $\lfloor t\rfloor>t-1$.

## High labels

Write $w=5v+18u$. Put $A=2v+9u$, $B=3v+9u$, $D=2v$, $G=3v+18u$. The next two words have the same first and last pairs. Again every identity follows by expansion.

| Word | Signs of $4xz$ | Square roots up to sign |
| --- | --- | --- |
| $A,B,w,D,G$ | $+,+,+$ | $7v+27u,7v+18u,8v+36u$ |
| $A,B,v,u,v+u,v+2u,D,G$ | $-,+,+,+,+,+$ | $v+9u,v+6u,2v+u,v+3u,3v+2u,4v+12u$ |

Suppose $10w>3N$. We will choose $u$ so the eight labels in the long word, after taking absolute values, are distinct elements of $S_N\setminus (E\cup F\cup\{w\})$. The middle four must be at most $N/5$.

For $w\ge715$, choose $1\le u_0\le18$ with $u_0\notin E$, $18u_0\equiv w\pmod5$, such that the eight entries have nonzero residue modulo 32. The residue condition is periodic in $w$ with period 160 since $v$ increases by 32. Testing the 155 possible residues of $w$ gives such a choice in every case.

Try $u=u_0+160j$ for $0\le j\le 8|F|$. The residues of all eight entries modulo 32 remain the same. For $j=0$ we have $v>78$ and $v>2u$. If $j>0$, then $w>3N/10\ge37500|F|>28(18+1280|F|)$, so $v>2u$ and $u>78$. Therefore

$$
0<u<v<v+u<v+2u<2v<A<B<G<w,\qquad 5(v+2u)<w.
$$

These inequalities and the choice of $u_0$ rule out all four endpoints in $E$. Each helper is a nonconstant affine function of $j$, as is clear by substituting $v=(w-18u)/5$. Consequently each additional forbidden label eliminates at most eight candidates. At least one choice survives.

For $289\le w\le714$ with $32\nmid w$, we have $N<2380$ and $F$ is empty. The following finite test suffices. For each $w$ try $1\le u\le30$ with $5\mid w-18u$, allowing negative $v$. Test that the eight absolute values in the second row are distinct, avoid $w$ and $E$, are positive nonmultiples of 32 at most 961, and the middle four are at most $961/5$. All 413 values of $w$ pass.

For each of those four middle labels, use a separate low switch with that label as the optional entry. Take its four helpers outside $E$, $F$, the nine labels in the high switch and the helpers of all previous low switches. This uses at most $4+9+12+|F|$ exclusions. With the long high word, use all four low switches without their optional entries. With the short high word, include all four optional entries in their respective low words. The only difference in the two collections of labels is $w$. The total number of helpers is $8+4\cdot4=24$.

## Reproduction

[exact_switch.py](exact_switch.py) checks the finite tests, verifies every homogeneous quadratic identity by evaluation at $(1,0),(0,1),(1,1)$, and builds the words for given parameters. Use Python 3.10 or later with assertions enabled.

~~~sh
python exact_switch.py
python exact_switch.py 961 420
~~~

The second example has $u=30,v=-24$. It exchanges the word

$$222,198,24,30,6,36,48,468$$

for

$$222,198,420,48,468,$$

putting $24,30,6,36$ into four prepared shorter words. No sign constraints are imposed across separated words. For the completed unsigned path the earlier sign reduction assigns signs from left to right.

## Related work

The reflection in zero comes from Myungheon Lee and collaborators in [MO 514678](https://mathoverflow.net/questions/514678/permutation-a-i-02n-of-n-cdots-n-exists-for-all-n-with-sqrt). [Ilya Bogdanov's comment](https://mathoverflow.net/questions/514678/permutation-a-i-02n-of-n-cdots-n-exists-for-all-n-with-sqrt#comment1344246_514678) gives the independent choice of signs. [PJMS's Lemmas 1 and 2](https://math.stackexchange.com/a/5140834) provide other short legal words from prescribed rational roots. The motivation for removable labels came from @a458312's public notes 3121305 and 3121312 on the LeftToSolve root problem. Those notes permit isolated bad centers. The two identities above remove that allowance within the switches by imposing both turn tests with and without the selected labels. This packet contains a paper proof and elementary arithmetic checks.
