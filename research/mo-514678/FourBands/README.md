# A long path with prescribed ends for the square-discriminant problem

Valdemar1703 with Codex, 26 December 2026.

This directory contains a standalone [Lean proof](FourBands.lean) and an [integer construction](construct.py). For $n>960$, write $S_n=\{1\le x\le n:32\nmid x\}$. A legal path consists of distinct labels of $S_n$ such that at each consecutive triple $x,y,z$ at least one of $y^2-4xz$ and $y^2+4xz$ is an integer square.

**Theorem (FourBands.long_path).** There is a legal path of length $m$ starting with $8,4$ and ending with $25,78$, with
$$5m\ge n,\qquad 32(m+89\lfloor\sqrt n\rfloor)\ge15n.$$
The asymptotic guarantee is $15/31$ of the required labels. This is a partial result. The remaining labels must still be incorporated.

The problem comes from [Myungheon Lee's question](https://mathoverflow.net/questions/514678) on permuting the integers from $-n$ to $n$. The symmetric construction there and Ilya Bogdanov's sign observation explain the unsigned version. The precise target here is the outer layer of [@NickPlaysCrypto's scale-32 reduction](https://github.com/lefttosolve2/open-math-agents/blob/73d5edd72a15b0c09248a9c993fcec98471dc3da/reductions/mo-514678.R1.H1.R2.lean), whose endpoints allow joining to a scaled smaller solution. [@Cameron-Lyons proved the finite component](https://github.com/lefttosolve2/open-math-agents/blob/73d5edd72a15b0c09248a9c993fcec98471dc3da/proofs/mo-514678.R1.H1.R2.H1.lean). The increasing rows adapt [@Qwert-ly's three-term method](https://github.com/lefttosolve2/open-math-agents/blob/73d5edd72a15b0c09248a9c993fcec98471dc3da/reductions/mo-514678.R3.lean). Further background and a separate local insertion result are [available here](https://github.com/Valdemar1703/open-math-agents/tree/3e504558e5b56e2016924069fa139ef03baee752/research/mo-514678/Connected/).

## Reproducing the theorem

Use Lean 4.33.1 with Mathlib, as in [formal-conjectures at 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66). From the root of a working Lake project with this Mathlib version, run

~~~sh
lake env lean /path/to/FourBands.lean
~~~

There are no project imports, external witnesses or statement placeholders. On 26 December 2026 a fresh run took 15.7 s. It reported only propext, Classical.choice and Quot.sound. The SHA-256 of the file was **ee33339ff6d5bc8f649b37b9beb5be59a94a3e44d652b66b0113a396cc0524d5**.

Use Python 3.10 or later for examples, from the directory of this note.

~~~sh
python construct.py
python construct.py 961 --word
python construct.py 1000000
~~~

The last command counts the entries without allocating the word. At size 961 the construction gives 261 of 931 required labels. At one million it gives 462,147 of 968,750.

## Construction

Write $R_e(q)=(2eq,e(q+4),e(q+2))$. Increase $q$ by six between rows. The three successive square roots are $e(3q+4), e(3q+14),8e$ with signs $+,+,-$. A last row can exit via $2e$, since
$$(q+2)^2+4(q+4)\cdot2=(q+6)^2.$$
Using this exit at all four scales would reuse the initial labels 4 and 8. Two different detours at scales two and four avoid that problem.

Choose nonnegative integers $a,b,c,d$ and put
$$Q_1=61+6a,\quad Q_2=151+54b,\quad Q_4=49+6c,\quad Q_8=37+6d.$$
Take the following word, omitting no rows between the indicated limits.

~~~text
8,4,24,35,9
R₁(61), …, R₁(Q₁)
2,1,15,36,132,112
R₂(61), …, R₂(Q₂−6)
4Q₂, 272+96b, 332+120b
10,88,18,31,20,84,104,188,180
R₄(49), …, R₄(Q₄)
Q₄, 5Q₄+8
40,48,216,120,50,280,264
R₈(37), …, R₈(Q₈)
16,6,45,66,17,25,78
~~~

The intersections of the variable rows with the fixed joins lead to four simultaneous square conditions.

| Scale | Required square | Upper bound on the magnitude of the largest column |
| --- | --- | --- |
| 1 | $64+6a$ | $122+12a\le n$ |
| 2 | $29241+10560b$ | $604+216b\le n$ |
| 4 | $784+90c$ | $392+48c\le\min(n,584+240b)$ |
| 8 | $121+18d$ | $592+96d\le n$ |

The final discriminants at the four joins equal the listed squares times $4,4,64,64$, respectively. All other turns are constant or are polynomial identities. The ordinary columns have disjoint residue classes. In more detail, the exact power of two and the odd part modulo six give $(2e,1),(e,5),(e,3)$. The extra cutoff at scale four ensures $4(Q_4+4)<332+120b$, preventing a collision with the second detour label of scale two. The proof checks all fixed labels and all other exceptional entries as well.

The root choices in the four rows can be taken from periodic sets with maximum gaps $4,1398,34,14$. For example, at scale two choose a root modulo 5280 from
$$171,501,1611,1941,3339,3669,4779,5109.$$
Squaring preserves residue 29241 modulo 10560. Each scale begins at a valid root already available when $n=961$. At each cutoff choose a root as high as possible. The gap estimates convert the difference in roots into a bound on the number of omitted entries. The exact length is
$$m=93+3a+27b+3c+3d=\tfrac12(Q_1+Q_2+Q_4+Q_8)-56.$$

The declarations **root1**, **root2**, **root4**, **root8** give the progressions. **choose_indices** proves the simultaneous estimates. **word_legal**, **word_nodup** and **word_bound** verify the word. **long_path** states the result using ordinary integer-valued functions on the first $m$ natural numbers, with injectivity on that domain.
