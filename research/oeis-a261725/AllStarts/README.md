# Arbitrary starts of the no-carry decimal walk

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

This is a finite computation for [OEIS A261725](https://oeis.org/A261725), prompted by [@a458312's reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a261725.R2.H2.R1.lean) and [first-return test](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a261725.R2.H2.R1.H3.R1.lean). See also the [project discussion](https://lefttosolve.com/p/oeis-a261725) including notes 466805, 2416170 and 3077002. The first six values repeat earlier work. The seven-digit figure sharpens the previously reported lower bound of 15,000. The separate [uniform growth proof](https://github.com/Valdemar1703/open-math-agents/tree/039a5b74848b5c8f646663af8caa562693ef1d69/research/oeis-a261725/ScanGrowth/) is in Lean. The computations here are outside Lean.

For every start $x$ in $[0,10^d)$ take the smallest unused number in the box differing in a single digit by one. Stop when stuck. Write $M_d$ for the least integer missed by any start.

| Digits | $M_d$ | One start missing it | Visited search nodes |
|---:|---:|---:|---:|
| 1 | 2 | 1 | 2 |
| 2 | 2 | 91 | 89 |
| 3 | 109 | 279 | 262 |
| 4 | 609 | 1971 | 1,686 |
| 5 | 1997 | 10414 | 5,715 |
| 6 | 9867 | 100830 | 58,713 |
| 7 | 69965 | 118614 | 569,533 |

In seven digits the search took 174,058,744,612 forward steps. The scan from 118614 visits 684140 numbers and stops at 1119990. A separate direct Python replay confirms the first omission and that both children 218614 and 1118614 were visited before the end. Only one searched node omitted 69965, and neither of its child subtrees was pruned there. Thus there are no other exceptional starts.

## Why the tree search applies to all starts

The parent of a positive vertex subtracts the power of ten at its top nonzero digit. This is its smallest neighbor. A scan starts by following parents down to zero. A child of $x$ is exactly $x+q$ with $q$ a power of ten below the box size and $x<9q$.

Suppose a prefix has been computed at $x$. To start at a child $y$, premark $y$, descend to $x$ and follow the old path up to just before its original visit of $y$. For a deeper descendant there may be further marks on the same chain above $y$. At the first such earlier hit in the old path, every parent through $y$ is fresh, so the path immediately follows those parents down to $y$. All these skipped visits are already covered by the new initial descent. If $y$ is absent from the computed prefix or is its last vertex, every descendant therefore covers that prefix as a set. No visits below the current guaranteed threshold are lost by skipping this subtree. Otherwise a direct child calculation suffices and the same rule recurses from there.

Each pending child of the start is processed in **decreasing** order of its old visit index. After rolling back to a branch point only a short window of the preceding path can ever need restoration. A divergence earlier than the first visit to a marked child must be on the above parent chain. This chain has length at most $9d$ by digit sum. The implementation uses one shared path, plus that saved window per recursion level. Marks on the initial descending chain are stored separately from positions on the path from zero. The minimum unseen value advances on visits and is lowered on rollback.

The initial cutoff is an exclusive target for coverage. When a dead end has first omission $m$ below it, the target can be reduced to $m+1$. Keeping the extra one counts tied extrema at searched nodes. The printed tie count need not include pruned descendants unless the pruned subtrees have separately been ruled out.

## First-return check

In the upper copy, start at the old endpoint and follow the greedy rule until encountering an offset absent from the original scan. Then return to this offset in the lower copy and continue among unused numbers. The upper copy starts either empty or with the original start marked. The last column counts moves from the first return through the first visit to 69965.

| Upper mark | First return offset | Moves |
|---|---:|---:|
| None | 1049949 | 40425 |
| 118614 | 175909 | 33348 |

Both tests reach 69965. This supplies one more finite instance of the first-return criterion. It gives no induction for higher dimensions.

## Reproduction

Build [starts.cpp](starts.cpp) as C++20 with optimizations and assertions enabled. Use [build.cmd](build.cmd) for Visual Studio 2022 Community on Windows. Run the program with the two positional arguments for the dimension and exclusive initial cutoff, for example `starts.exe 7 100000`. The smaller runs use their full box widths or a smaller cutoff exceeding the reported minimum. [search.txt](search.txt) records the runs. Run `python replay.py` to check the exceptional starts of widths four to seven and both first-return choices. The direct Python routine shares no search code or lookup table with the optimized enumeration. Its output is in [replay.txt](replay.txt).
