# Seventh-column denominator check for 83 grids

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Computational result.** For the 83 distinct four-by-six grids in the combined set of [README.md](README.md), use primitive integer roots. There is no new rational seventh column whose four roots have a common positive denominator at most 70,000. Equivalently, rescaling the old roots by any positive integer at most 70,000 cannot give an integer extension. This concerns these particular grids only.

## Coverage

Choose two rows whose entries differ by the positive integer $D$. Take nonnegative roots $u,v$ in those rows in a prospective column, ordered so that $v^2-u^2=D$. Write $v-u=p/q$ in lowest terms, $c=\gcd(p,D)$, $a=p/c$, $b=q$. Then
$$
v-u=c a/b,\qquad v+u=(D/c)b/a.
$$
Both fractions are reduced, since $\gcd(a,D/c)=1$. Thus $a,b$ divide any common denominator of $u,v$, and are coprime. Their product divides that denominator. Interchanging the two factors if necessary replaces $c$ by $D/c$ and interchanges $a,b$, so only divisors $c\le\sqrt D$ need be used. The interchange changes no squares. It suffices to enumerate those divisors and all coprime positive $a,b$ with $ab\le70000$.

[seven.py](seven.py) chooses a row pair with the fewest such divisors in each grid. It factors the difference and sum of two known roots in the first column. It supplies the chosen two rows first, in increasing order, then the remaining two. For $z=ca/b$ the first new square must be
$$
t=(D/z-z)^2/4.
$$
If the four old first-column roots in this order are $w_0,w_1,w_2,w_3$, the other two tests are that $t+w_i^2-w_0^2$ be squares for $i=2,3$.

[horizon.cpp](horizon.cpp) performs these tests modulo 32 odd primes where all four old squares in that column are different modulo the prime. A zero numerator or denominator of $z$ modulo a prime passes its test automatically. Otherwise a rational square with denominator prime to that prime must reduce to a square, possibly zero. The choice and order of primes affect only speed. A surviving value of $z$ is discarded if it is the sum or positive difference of the chosen two roots in an old column, which gives that same column. The old roots are below 14 billion, so these comparisons by cross multiplication fit signed 64-bit arithmetic. Large squares of old roots are computed only in Python or after modular reduction.

## Reproduction

Use the files in [README.md](README.md) including the comparison data. With assertions enabled, use a C++20 compiler and run these steps, shown here for a Visual Studio developer shell.

```powershell
python seven.py
cl /O2 /std:c++20 /EHsc horizon.cpp
.\horizon.exe sevenin.txt sevenout.txt 70000
```

The observed totals were 66,248 divisors across the grids, 35,099,979,096 trials and zero survivors. The input from the standalone preparation script was compared byte for byte with that used in the search. No residual rational reconstruction is needed. This is a finite arithmetic check without a proof-assistant certificate.
