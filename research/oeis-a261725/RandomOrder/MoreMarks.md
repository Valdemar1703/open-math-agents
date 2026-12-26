# More initial marks by varying the weight

Valdemar1703 with Codex (GPT-6.3 Astra), 26 December 2026.

**Theorem.** In [ArbitraryStarts.md](ArbitraryStarts.md) the two bounds on the number of initial marks may use any $K=K(d)\ge1$ with
$$
 K\log d=o(d).
$$
The resulting scan from zero still visits at least $\exp(.26022\,d)$ vertices for all sufficiently large $d$, uniformly over the allowed mark sets.

We retain all notation and estimates of that paper except its proof of (2) when the largest high sum is small. For a varying parameter $t$ write $Z_j(t),S_j(t)$ for $Z_j,S_j$ with $T$ replaced by $t$. Write $N_j=|H_j|$. The set $H_j$ includes the terminal as before.

## 1. An elementary estimate for small weights

For every $1<t\le1.1$ and $0\le s<k\le d$ we have
$$
 t^{k-s} Z_k(t)\le
  2 Z_s(t)+4(t-1)\sum_{j=s}^{k-1} t^{j-s} S_j(t).
 \tag{1}
$$
This uses the allocation argument in Section 3 of [ArbitraryStarts.md](ArbitraryStarts.md) with a single scalar state and no exceptional predecessor cost.

In detail set $r_a=t^{1-a}$, $w_j(x)=t^{j-s+\sigma_j(x)}$, and $A(v)=1/(t-1)-v$ on $0\le v\le1$. Start the state at zero. At each digit use $F_0(v)=1/t$ and $F_a(v)=0$ for $a>0$. Pay by the rule
$$
 q_a(v)=1+v-r_aF_a(v),\qquad q_{10}=0 .
$$
Thus $q_0=v$ and $q_a=1+v$ for $1\le a\le9$. At a descent capped at $b$, assign $q_{y_j}(v_j)w_j(y)/t$ for $s\le j\le b$, using the actual digits and digit zero if needed at $d$. These charges telescope to at most the corresponding descent budget because the final state is nonnegative.

The single potential inequality
$$
 1+r_a A(F_a(v))\le A(v)+q_{a+1}(v)
$$
is an equality for $a=0$. For $1\le a\le8$ it follows from $r_a\le1$. For $a=9$ it follows from
$$
 (1-t^{-8})/(t-1)=\sum_{b=1}^8 t^{-b}\ge8(1.1)^{-8}>2.
$$
This rule works even when the earlier descent went directly to the later source, since the same payment is used at the final scale. Each collection lost to an initial mark costs at most $2 w_j(x)$. By telescoping at sources and cancelling against the descent budget as in the earlier paper, we obtain
$$
 (\min A-1)t^{k-s} Z_k(t)
 \le A(0)Z_s(t)+2\sum_{j=s}^{k-1} t^{j-s}S_j(t).
$$
Use $\min A-1=1/(t-1)-2\ge 1/(2(t-1))$ to get (1).

## 2. Increasing the number of high sources

Fix any $\delta>0$ and take $j\le (1-\delta)d$. Choose
$$
 B=\left\lceil\sqrt{Kd/\log d}\right\rceil.
$$
Then $K=o(B)$ and $B\log d=o(d)$. If $m_j\ge B$ the original inequalities (3)–(4) of [ArbitraryStarts.md](ArbitraryStarts.md) give $S_j/Z_j=o(1)$ as before.

Assume $m_j<B$. Then for all $u\ge j$ we have $m_u\le m_j<B$, since $H_u\subseteq H_j$ and the high sum can only decrease when the cut increases. We show that $N_j\ge\exp(B)$.

First use (5) of that paper backwards from $d$ on intervals of length $l=\lceil 3B+K+2\rceil$. Each full interval at least doubles the count. After $\lceil8\log_2 d\rceil$ intervals we have a cut $k$ with $N_k\ge d^8$, having used $O(B\log d)=o(d)$ positions.

Now suppose $N_k\ge d^8$ but $R=\log N_k<B$. Take
$$
 u=R/(2B),\qquad v=\min(u,1/20),\qquad t=e^v,\qquad s=k-4B.
$$
Then $1<t\le1.1$. For $s\le a\le k$ we have $N_a\ge N_k$. The mark bound (3) of the earlier paper at this value of $t$ gives
$$
 \frac{(t-1) S_a(t)}{Z_a(t)}
 \le\frac{t K t^B}{N_k}\le\frac{1.1 K}{\sqrt{N_k}}
 \qquad(a<k).
$$
Apply (1) at all endpoints from $s+1$ through $k$. The product induction used after (6) in the earlier paper gives
$$
 t^{k-s} Z_k(t)\le 2Z_s(t)
 \exp(4.4 d K/\sqrt{N_k})\le3 Z_s(t)
$$
for all sufficiently large $d$ since $K\le d$ and $N_k\ge d^8$. Using $Z_s(t)\le t^B N_s$ and $Z_k(t)\ge N_k$ yields
$$
 \log N_s\ge R+3Bv-\log3.
$$
For $R<B$ one has $v\ge R/(20B)$, so $\log N_s\ge1.1R$ for sufficiently large $d$.

Repeat this step backwards until the log count reaches $B$. The required number of steps is $O(\log d)$ since $B\le d$. The total distance, including the first part, is $O(B\log d)=o(d)$. Thus all intervals fit above $j$ for sufficiently large $d$. Monotonicity then gives $N_j\ge\exp(B)$.

Consequently
$$
 S_j/Z_j\le\frac{T}{T-1}K T^B e^{-B}=o(1)
$$
uniformly on the indicated cuts, since $T=1.243<e$ and $K=o(B)$. This establishes (2) of [ArbitraryStarts.md](ArbitraryStarts.md) by the same final $\delta$ argument. The rest of that proof only requires (2) and $K=o(d)$.
