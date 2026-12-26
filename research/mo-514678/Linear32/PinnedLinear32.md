# A linearly bounded extension with both prescribed endpoint pairs

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

The final [four-pin theorem](FourPins.md) makes every other low magnitude optional. This intermediate result has a shorter length bound.

This consequence of [the local extension](README.md), [Bridge.md](https://github.com/Valdemar1703/open-math-agents/blob/21f1fc97fb1f458864aed9fd366ec09a063daa05/research/mo-514678/Bridges/Bridge.md) and [the linear construction](https://github.com/Valdemar1703/open-math-agents/tree/21f1fc97fb1f458864aed9fd366ec09a063daa05/research/mo-514678/Bridges/LinearRay/) addresses the two prescribed pairs in the scale-32 formulation. Put $S=\{n\ge1:32\nmid n\}$.

**Theorem.** For every real $D\ge1$ there is $C_D$ such that, for every integer $M\ge78$, there is a signed integer word with all of the following properties.

* The first pair is $(8,4)$ and the last is $(25,78)$.
* The magnitudes are distinct members of $S$. They include **every** member of $S$ through $M$. Any other magnitude lies in $(DM,C_D M]$.
* For every consecutive triple $x,y,z$, the integer $y^2-4xz$ is a square.
* The length is at most $13784 M$. All but at most ten entries of magnitude through $M$ can independently be deleted, with all the other entries retaining their order and signs. The two endpoint pairs are preserved.

Taking absolute values yields the unsigned test of [R1.H1.R2.H2](https://lefttosolve.com/p/mo-514678.R1.H1.R2.H2). The excess labels above $DM$ remain a gap in solving that problem.

## A sweep with homogeneous endpoints

For $V=3^k$ the least power of three exceeding $M$, use the lists of the linear construction. List $i$ consists of the orbit of $3^i$ under doubling modulo $V$, ending at $(V+3^i)/2$. It contains exactly the numbers of 3-adic valuation $i$.

Use the lists in this order.

```math
k-1,k-2,\ldots,1,0,1,\ldots,k-2,k-1.
```

The descending pass consists of the first $k$ lists through list 0. The rest make up the ascending pass. The transition from the end of list $i\ge1$ to the start of list $i-1$ is $w'=(2w-V)/3$. This is a fourth affine type. Choose $h'$ to be the squarefree part of $6h$ on this type, so $(2/3)h'/h$ is a rational square. All other transitions are as before. The starting and terminal targets are $V/3$ and $2V/3$.

Use a separate menu of $R$ choices at each switch. On the first pass take $u=u_0+32i$ and on the second take $u=u_0+32(R+i)$ for $0\le i<R$, with $u_0$ as in Linear32. Use $B>100K(64R)^2+100$ with the same congruences as before, and $P>\max(6K,128R,3)$. Increase the odd integer $K$ so $K>\max(D,1000)$.

### Changes to the proof of the linear construction

For the additional transition the compact interval for $w/V$ is $[1/2,1]$. At every position where it occurs, $w$ and $V$ are divisible by 3. Use the integral coordinates $(W,Q)=(w/3,V/3)$ in this template. Then the next target is $2W-Q$, and both endpoint pairs have integer coefficients in these coordinates. For the valuation split use $W/Q=w/V$. The transformation by 3 is invertible at 2 and at every prime in the menus. The two coefficient determinants are multiplied by 9 compared with the original basis, which changes neither their 2-adic valuations nor their ratio. As a result the lattice check and the determinant calculation of Linear32 still apply.

For a fixed switch role, equal magnitudes force $w$ and $h u^2$ to agree by the same divisibility estimate as in the original construction. Since $h$ is squarefree and $u$ positive, this forces $h,u$ to agree. The two passes have disjoint menus. Within one pass a target occurs only once, so the role determines its position and choice as required.

In counting transition types also record the passes of both endpoints. There are at most $4\cdot4\cdot4\cdot2^{10000}$ types, from the four affine substitutions, four choices of $h$, two pass flags and the residue of $w/V$. Within a type a target still occurs at most once. The estimate in Section 4 of the linear construction remains valid with $H=3441$, $T=64\cdot2^{10000}$ and $R=2^{30000}$. In particular the left side of (6) is below $1/24$.

Consequently we have a legal sweep with distinct mandatory magnitudes in $S$ lying above $KV$ and at most $C_0V$ for a constant $C_0$ independent of $M$. Each target occurs on the first pass as an independently deletable entry $-w$. Omit every optional entry on the second pass.

## Restoring the fixed pairs

First suppose $k\ge15$. Choose $e\in\{6,7,8\}$ congruent to $k$ modulo three and write $V=3^e s^3$. Thus $s\ge27$ is odd.

Because the first and last targets are $V/3$ and $2V/3$, the first and last pairs of the sweep have the form $s^3 A$ and $s^3 Z$ for integer pairs $A,Z$ from a fixed finite collection. Explicitly, in the first pair evaluate the switch at $(w,V)=(3^{e-1},3^e)$ and use its first two entries. In the last pair evaluate at $(2\cdot3^{e-1},3^e)$ and use its last two. The remaining choices $h,u,e$ are from finite menus. Since $s$ is odd, all the resulting magnitudes still avoid multiples of 32. The sweep guarantees distinctness of the four magnitudes, and they all exceed $K3^e$.

Choose two fixed signed bridges by [Bridge.md](https://github.com/Valdemar1703/open-math-agents/blob/21f1fc97fb1f458864aed9fd366ec09a063daa05/research/mo-514678/Bridges/Bridge.md). Connect $(8,4)$ to $A$, then $Z$ to $(25,78)$. Require every new helper to exceed $3^8 C_0+100$ in magnitude, and require the second bridge to avoid the helpers of the first. These are finite exclusions. Since the choices of endpoint pairs are in a finite set, their bridge labels can be bounded by a constant depending only on the construction parameters. Scale both bridges by $s^3$. All their new helpers then exceed $C_0V$. Their upper bound remains a constant times $M$.

Concatenate as follows, overlapping identical pairs.

1. Begin $8,4,-s(8s+4),8s^3,4s^3$.
2. Follow the first scaled bridge into the start of the sweep.
3. Follow the sweep, then the second scaled bridge, ending at $25s^3,78s^3$.
4. Append $-s(25+78s),25,78$.

The outer joins are the cube identity of Bridge, first with $(\alpha,\beta)=(1,s)$ and then $(s,1)$. The ten magnitudes in these two outer joins are exactly

```math
8,4,25,78,\quad 8s^3,4s^3,25s^3,78s^3,\quad s(8s+4),s(25+78s).
```

They are distinct. Indeed the last two are strictly increasing in the displayed order and lie strictly between 78 and $4s^3$ for $s\ge27$. The scaled pins avoid multiples of 32, and the two joining labels have valuations two and zero. All ten are at most $103s^3\le103\cdot3M/729<M$.

Now include precisely those first-pass optional labels $-w$ for which $w\in S$, $w\le M$ and $w$ is absent from the ten displayed magnitudes. They are distinct in magnitude from all mandatory labels. This proves coverage, the separation of the extra labels and the independent deletion property.

There are $2(V-1)-2V/3=4V/3-2\le4M-2$ switches, since only list 0 is not repeated. The sweep has at most $3446$ entries per switch. Both outer bridges use at most 85 entries each, and the two outer joins add at most six altogether. Thus the length is below $13784M$.

## Bounded initial cases

There are finitely many $M\ge78$ with $k<15$. For these use the finite construction in [IndependentDeletions.md](https://github.com/Valdemar1703/open-math-agents/blob/21f1fc97fb1f458864aed9fd366ec09a063daa05/research/mo-514678/Bridges/IndependentDeletions.md) with $T=(S\cap[1,M])\setminus\{8,4,25,78\}$. Increase its helper threshold to $\lceil DM\rceil$ by choosing all switch parameters $u>3\lceil DM\rceil$ and excluding all other magnitudes up to that threshold in the bridges. The residue and collision count in the finite switch proof is unchanged. The length is at most $86M+85$. Increasing $C_D$ over the finite set of initial cases proves the uniform statement.

## Reducing the number of mandatory low entries to six

The theorem can be strengthened by increasing the constants, still only in terms of $D$. Choose a fixed positive odd $q$ with $4q^3>3^8D$ and take $K>1000 q^3$. Keep the decomposition $V=3^e s^3$ above. Replace the two outside cube multipliers $s$ by $q s$, and before scaling the two fixed bridges by $s^3$ use $q^3(8,4)$ and $q^3(25,78)$ in place of their respective pin pairs. These new fixed pairs still lie below the sweep endpoint pairs in magnitude, and multiplying by an odd number preserves the valuation conditions.

The four scaled pins now have magnitudes strictly between $DM$ and $KV$, since

```math
4q^3s^3=4q^3 V/3^e>DV>DM,\qquad
78q^3s^3<KV.
```

The two single joining labels have magnitude $O_D(V^{2/3})$ and are at most $M$ once $M$ is sufficiently large in terms of $D$. They still avoid multiples of 32 and are distinct from each other and the original pins. Thus only these two and the original four pins are mandatory through $M$. Use the bounded initial construction already given for any extra finite range of $M$.

This proof is mathematical. The optional arithmetic checks in [local32.py](local32.py) include the extra transition estimates and representative sweeps.
