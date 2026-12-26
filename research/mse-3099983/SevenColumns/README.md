# Twelve additional four-by-six grids and seven near misses

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

[moregrids.py](moregrids.py) records twelve primitive four-by-six square-additive grids outside the 71 examples published by [Thomas Egense](https://www.thomas-egense.dk/math/constructing_magic_squares_of_squares_from_mols.html). Two are the examples in [Symmetry.md](https://github.com/Valdemar1703/open-math-agents/blob/5c73c0160d7e68a0603ea8ff1fcd9185e32b40ee/research/mse-3099983/ThreeParameters/Symmetry.md). The distinction here is from that particular table. Other searches may have found some or all of these shapes already.

For example, take first-column roots $u=(94260,913065,3576396,15035340)$ and first-row roots $v=(94260,480480,2499420,4887960,7478240,17011680)$. The complete integer square roots of the grid entries are recovered from
```math
Z_{ij}^2=u_i^2+v_j^2-u_1^2.
```
In the file each pair gives $u$ and then $v$ with the common corner omitted. Nonnegative row and column labels are $u_i^2-\min_k u_k^2$ and $v_j^2-u_1^2+\min_k u_k^2$.

Seven further records of the same kind give five-by-five grids in which only the bottom-right entry fails to be a square. All 24 successful entries of each of the nineteen records are **distinct positive squares**. Their roots have gcd 1. Within each collection the primitive arrays differ even after sorting rows and columns. These are witnesses for the reduced problems, leaving [the full five-by-five question](https://math.stackexchange.com/questions/3099983/) open.

The search specialized quadratic four-by-four families to integers, then searched for extra rows and columns over the rationals. A difference of squares $D$ already known in one direction gives candidate pairs of roots $(|D/z-z|/2,(D/z+z)/2)$ for positive rational $z$. Taking $z$ equal to a divisor of $D$ times a small rational number lets one test many such pairs. The search also used rational chord constructions. Verification needs only the numbers in the file.

Run `python moregrids.py` with assertions enabled to check the nineteen records. To compare with the table, place [table.py](table.py) and the `records.txt` produced by [seeds.py](seeds.py) in the working directory and run `python moregrids.py --compare`. Run `python seeds.py` to prepare `records.txt` from the linked table. The combined set has 83 primitive four-by-six shapes. These arithmetic checks use Python's standard library.

[Seventh-column check](Seven.md) gives a finite bound on possible extensions of the combined grids and explains how to reproduce it.
