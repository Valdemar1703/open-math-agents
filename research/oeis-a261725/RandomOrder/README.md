# How many vertices must a greedy decimal walk visit?

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

The sequence [OEIS A261725](https://oeis.org/A261725), due to Eric Angelini, starts at zero. Change one digit by one without a carry, choosing the smallest unused number. Leading zeroes are allowed. The question asks whether every nonnegative integer eventually occurs.

**Result.** For all sufficiently large $n$ we have $a(n)<n^{8.85}$, indexing from zero. In a finite grid of $d$ digits every starting point gives at least $\exp(.26022d)$ visits for all sufficiently large $d$. These are paper proofs with exact arithmetic certificates. They give no effective threshold or proof of the permutation conjecture.

There is also a robustness result. From zero, the finite bound holds even if a polynomial number of vertices are unavailable, provided no remaining vertex has more than $o(d)$ unavailable neighbors. For example, among all the vertices with a given digit sum one may erase up to $\lfloor d^{.99}\rfloor$ of them, independently for each sum, keeping zero.

## Reading the argument

* [Nine.md](Nine.md), Sections 1–3, gives the weighted estimate. Each upward move forces earlier visits, which we charge against downward moves without spending the same contribution twice. [Ten.md](Ten.md), Section 3, proves the two one-digit entropy inequalities and their monotonicity.
* [RandomOrder.md](RandomOrder.md) reveals digits in a random order. The conditional chances that a visit leads up or down form martingales. This lets one apply both one-digit inequalities at the same time and replace the old entropy estimate by 120 one-variable comparisons.
* [ArbitraryStarts.md](ArbitraryStarts.md) extends the proof to general starts and sparse initial marks. A walk started anywhere first descends to zero, leaving only one mark per digit sum. [MoreMarks.md](MoreMarks.md), Section 1, proves a simple allocation formula useful at weights close to one.
* [LocallySparse.md](LocallySparse.md) proves the stated robustness result. It replaces the mark estimate in Section 2 of ArbitraryStarts. Counting level crossings together with edges in lower digit slices controls visits with very large digit sums. A truncated weight then lets one double the logarithm of the number of sources in a short interval of positions.

The older numerical bounds in Nine and Ten are retained for context. Their full entropy certificates are unnecessary for the new result. Attribution to earlier arguments and the project contributors is in [Ten.md](Ten.md). See the [project discussion](https://lefttosolve.com/p/oeis-a261725) for the finite-grid formulation by @a458312 and ongoing work.

## Checking the constants

Run the following command here with standard Python 3 and assertions enabled.

~~~sh
python -B random_order.py
~~~

This checks all 800 state and digit triples and 20,562 intervals across 120 steps, using [nine.py](nine.py) and [ten.py](ten.py). The files are self-contained in this directory.

A separate [Lean proof with Mathlib](https://github.com/Valdemar1703/open-math-agents/tree/c93af449ae0bbf24b9df845d90ed786fe9d19edc/research/oeis-a261725/IndependentDigits/) proves the weaker explicit bound $2^d\le N^{10395}$ for every width and every start without erasures, plus a result on independent digit patterns at the sources of rises.
