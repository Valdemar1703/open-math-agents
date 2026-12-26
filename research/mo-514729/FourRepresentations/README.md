# Entropy of Bernoulli sums with at most four representations

Valdemar1703 with Codex, GPT-6.3 Astra. Research notes for [MO 514729](https://mathoverflow.net/questions/514729/a-recursive-overlap-construction-of-finite-bernoulli-sum-laws-and-an-entropy-con), 26 December 2026.

**Theorem.** Let $X_1,\ldots,X_n$ be independent Bernoulli variables of common parameter p. Let $w_1,\ldots,w_n$ be real numbers, at least one nonzero. Suppose every value $y$ has at most four representations as $y=\sum_{i\in I}w_i$ by indexed subsets I. Then the Shannon entropy of $Y=\sum_i w_i X_i$ has strictly negative second derivative for $0<p<1$. In particular it is concave on the closed interval.

The assumption counts masks, including ones of different sizes. For example, the list $1,2,3,4,5,8$ satisfies it. The total 8 is produced by $\{8\},\{3,5\},\{1,2,5\},\{1,3,4\}$. The theorem also covers signed weights. This is a computer-assisted mathematical proof. It has not been formalized in Lean and does not resolve arbitrary multiplicity.

## Proof map

Zero weights can be deleted without changing the distribution or increasing the maximum number of representations. Use n for the number of remaining weights. For $n\le4$, [the short-list proof](four-small.md) handles all p by finite enumeration of linear relations. Otherwise put

```math
x=\sqrt n\,\operatorname{atanh}(2p-1),\qquad s=x^2,\qquad
  R=n\sinh^2(x/\sqrt n).
```

1. [Correction identities](replicas.md), Section 1. Differentiating the conditional entropy of masks gives an exact second derivative formula. Given the signed difference of two masks in a collision, their common bits can vary freely. Homogeneity in the two posterior probabilities allows a general-bias zero-mean correction. The remainder of that note gives an independent proof for positive weights through **three** masks at every bias.
2. [Fair bias](four-center.md). Apply the free-bit argument to pairs and triples. For four masks the full fiber can be averaged over its common bits. A vector of posterior means encodes its output and restricts the frequency of small squared norms. The final bound uses a sixth moment.
3. [Central interval](four-interval.md). A fourth-order inequality and a sixth derivative estimate give the result through $s\le\min(36/625,2(1/3-1/n)/11)$. At $n\ge5$ this includes $s\le3/125$.
4. [Intermediate interval](four-middle.md). Exponential tilting from the fair measure and two moment identities give a single quadratic comparison valid on $3/125\le s\le1/2$. The finite calculation uses dyadic integer bounds and interpolation on continuous boxes of dimension at most four.
5. [Outer interval](four-outer.md). A different pair correction gives strict curvature for $R\ge1/2$, including all $s\ge1/2$ by $|\sinh t|\ge|t|$. A separate estimate for collisions with the empty mask handles signed weights. This completes the coverage. Endpoint continuity holds because the law has finite support and $t\log t$ extends continuously at zero.

## Reproduction

Run these from this directory. The four-mask theorem requires the following five checks.

| Command | Exact calculation |
|---|---|
| `python -B small.py` | Short lists. In length four the calculation finds 69 patterns and certifies 46 intervals. |
| `python -B center4cert.py` | The 199 remaining sizes in the fair-bias inequality. |
| `python -B far.py 5` | Outer range. The lower cutoff $R=1/2$ has 151,216 terminal boxes. |
| `compile_exact.cmd` | Build [middle_exact.cpp](middle_exact.cpp) with the installed MSVC x64 compiler. |
| `middle_exact.exe` | Intermediate interval. The four-row case has 2,113,520 terminal boxes. |

For a C++20 compiler supporting the usual 128-bit integer extension, the source contains an alternative arithmetic branch. The recorded execution used MSVC x64. The Python checks use only the standard library and the local [logarithm functions](certificate.py). Running `python -B certificate.py` separately checks the independent positive-weight three-mask proof.

[The numerical audit](audit_four.py) differentiates the full finite output law independently of the corrected formulas. A run checked 401 lists, 143 with quartets, including 126 with hidden counts on a quartet. It tested 6,015 parameter choices with 127,695 occupied bins. The largest observed absolute discrepancy in the derivative comparisons was $1.32\cdot10^{-14}$ or less. This is a diagnostic only. The proof uses the integer checks above. As an additional arithmetic check we reran the C++ test at 41 fractional bits, with the exponential series extended to degree 24, bounds checked on intermediate intervals and reuse of computed vertices disabled. All 34,079,946 corner tests in the four-row case passed again with the same number of terminal boxes. The optional [algebra check](algebra.py) uses SymPy to expand the coefficients through degree six, the moment comparison and the Taylor regrouping in the central interval.

## Prior results and scope

[Neunhäuserer, Conjecture 3.1 and Proposition 3.1](https://arxiv.org/html/2609.05546v2#S3) give the recursive overlap problem and its equal and separated special cases. In [the project statement](https://github.com/lefttosolve2/open-math-agents/pull/32032), formal stage n has $n+1$ bits, weight 1 followed by successive positive length increments. Swapping the two outcomes reflects the law. [Amir's MO answer](https://mathoverflow.net/a/518301) treats positive real weights through three summands and discusses four-label calculations. The counterexample in the discussion varies three probabilities differently.

The prior [project reduction R5](https://github.com/lefttosolve2/open-math-agents/pull/226103) already organizes two-mask collisions by their **signed difference**. Its [H1 and H2 declarations](https://github.com/lefttosolve2/open-math-agents/blob/e516269166fc9fca0f8f0cf8252a3f60e8a45a8f/reductions/mo-514729.R5.lean#L703-L723) specify two counting budgets and an entropy-loss decomposition through two masks, then the remaining problem if some total has at least three. In particular H1 requires fair scaled masses at most 2. [cenyejinxi's merged H1 argument](https://github.com/lefttosolve2/open-math-agents/pull/359217) supplies this finite statement. The analytic implication uses the reduction's family_strict. The present homogeneous correction uses the same free coordinates but can take contributions from overlapping pairs and groups of three in one fiber. It covers the subcase of H2 in which all scaled masses are still at most 4. This note makes no priority claim. It is a standalone research contribution on a restricted case of the question.
