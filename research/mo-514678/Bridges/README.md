# Paths and connections for the square-discriminant problem

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

[Myungheon Lee's question](https://mathoverflow.net/questions/514678) asks for a permutation of each prescribed interval $[-N,N]$ whose consecutive triples $(x,y,z)$ have $y^2-4xz$ square. In the unsigned problem one may use either sign of $4xz$. The set $S_N$ consists of positive nonmultiples of 32 through $N$. The pinned version asks for a legal word on all of $S_N$ with starting pair $8,4$ and final pair $25,78$, as in [@NickPlaysCrypto's reduction](https://github.com/lefttosolve2/open-math-agents/blob/73d5edd72a15b0c09248a9c993fcec98471dc3da/reductions/mo-514678.R1.H1.R2.lean).

The following are partial results. The finite constructions either omit some labels in the interval or use extra labels outside it. Each note specifies its hypotheses and verification. None of these six notes is a Lean proof.

| Result | Main statement | Reproduction |
|---|---|---|
| [Four scales](FourBands.md) | A single pinned path in $S_N$ with at least $15N/32-38\sqrt N$ terms for every $N>960$. | `python -B fourbands.py` |
| [Thirteen additional families](Thirteen.md) | A single pinned path of length at least $337348351N/646027200-150\sqrt N$. The leading coefficient exceeds $0.522$. | `python -B thirteen.py` |
| [Linear growth and simultaneous choices](LinearRay/README.md) | Every nonzero label through $M$ in both signs can be made optional in a single word using only magnitudes below $CM$ for a fixed constant $C$. An infinite permutation with linear growth is also possible. | Paper proof with [symbolic checks](LinearRay/identities.py) |
| [Bridges](Bridge.md) | Any two disjoint ordered pairs in $S$ can be connected using at most 81 further labels avoiding any prescribed finite set. This yields an infinite ordering and an explicit size bound. | `python -B bridge.py` |
| [Independent deletions](IndependentDeletions.md) | Explicit construction of an ordering of all the integers. Any subset of a set of density one can be omitted. Also a finite pinned construction with extra labels bounded by a polynomial. | `python -B universal.py --steps 80` |
| [Arbitrarily narrow rows](Narrow.md) | In every fixed top interval $(\lambda N,N]$ there is a path of positive linear length, with two odds per three slots. Fixed pieces outside the interval supply the prescribed ends. | `python -B narrowproof.py` |

The commands in the table use Python's standard library. The symbolic checks for the linear growth result use SymPy. Run them in this folder with assertions enabled. [The optional algebra check](algebra.py) uses SymPy for the quartic-to-cubic substitution, the limiting gaps and the six-column identities. For the long example run `python -B thirteen.py 10000000 --check`. It checks all 5,123,461 labels for membership, uniqueness, the prescribed pairs and every triple. The notes give arguments for arbitrary sizes, including the finite arithmetic that supports those arguments.

A separate [standalone Lean proof](https://github.com/Valdemar1703/open-math-agents/tree/f53c273a282793e7a3b18ef3f756d896f1319e1d/research/mo-514678/FourBands/) verifies a version of the four-scale theorem with a larger error term. The [local switch result](https://github.com/Valdemar1703/open-math-agents/tree/3e504558e5b56e2016924069fa139ef03baee752/research/mo-514678/Connected/) gives an in-range way to add one specified label while keeping both end pairs. A general way to fill the rest of the prescribed interval is still missing.
