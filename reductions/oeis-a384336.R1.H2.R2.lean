import OMAReductions.R_oeis_a384336_R1
import Mathlib

/-!
# Recurrence of five, six and seven in the lagged divisor-counting sequence

Credit for the basic recurrence formulas, the three and four argument, and
the reduction to prime multiplicities goes to @thehalvo. The finite cover
principle was observed by @csjune and proved by @ZedingZhang in PR 250866.
The comparison of the counts at 3, 4 and 6 uses @wzwzwz9394's desk note of
12 December 2026. A few elementary divisor and power estimates below
are reused from @jacksundaynature's proof of R1.H1 (PR 195846).

The main new results are five_recurs, six_recurs and seven_recurs. The
first uses a bound for the prefix maximum and counts the later visits of
semiprimes that must yield four. The second uses the first occurrence of
2q relative to q. The third uses two sizes of prime and three intervals.
The combined theorem through_seven depends only on the already solved
R1.H1 for the starting point. The reduction itself needs no hypothesis
about that starting point. Failure of its target supplies one directly.

The two remaining assertions are escape from small divisors and descent
from a recurrent composite. Both are proved necessary in converse.
-/
-- Credit: @Valdemar1703
open Finset Filter OMA.S_oeis_a384336 OMA.R_oeis_a384336_R1

namespace DividendVisits

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma add_visit (n v : ℕ) :
    c (n+1) v = c n v + if a n = v then 1 else 0 := by
  rw [hc, hc, count_step]

lemma count_mono {i j : ℕ} (h : i ≤ j) (v : ℕ) : c i v ≤ c j v := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [add_visit hc]; omega

lemma after_visit {i j v : ℕ} (hi : a i = v) (h : i < j) : c i v < c j v := by
  have hh := count_mono hc (show i + 1 ≤ j from h) v
  rw [add_visit hc, if_pos hi] at hh
  exact hh

lemma visit {n r v : ℕ} (hr : r < c n v) :
    ∃ i < n, a i = v ∧ c i v = r := by
  obtain ⟨i,hi,he⟩ := ranked_visit v r (show r < ((List.range n).map a).count v by rwa [← hc])
  rw [← hc] at he
  exact ⟨i, by by_contra! h; have := count_mono hc h v; omega, hi, he⟩

lemma count_pos {n v : ℕ} : 0 < c n v ↔ ∃ i < n, a i = v := by
  constructor
  · intro h
    obtain ⟨i,hi,e,_⟩ := visit hc h
    exact ⟨i,hi,e⟩
  · rintro ⟨i,hi,e⟩
    exact lt_of_le_of_lt (Nat.zero_le _) (after_visit hc e hi)

lemma hits (n v : ℕ) : c n v = #((range n).filter fun i => a i = v) := by
  induction n with
  | zero => simp [hc]
  | succ n ih =>
    rw [add_visit hc, ih, range_add_one, filter_insert]
    split <;> simp_all only [mem_filter, mem_range, Nat.lt_irrefl, false_and,
      not_false_eq_true, card_insert_of_notMem, add_zero]

lemma count_cap {v n : ℕ} (h : ∀ i ≥ n, a i ≠ v) {j : ℕ} (hj : n ≤ j) :
    c j v = c n v := by
  induction j, hj using Nat.le_induction with
  | base => rfl
  | succ i hi ih => rw [add_visit hc, if_neg (h i hi), ih, Nat.add_zero]

lemma stable {v : ℕ} (hf : {i : ℕ | a i = v}.Finite) :
    ∃ n, ∀ j ≥ n, c j v = c n v := by
  obtain ⟨n, hn⟩ := hf.bddAbove
  exact ⟨n+1, fun _ hj => count_cap hc (fun i hi he => (not_lt.mpr (hn he)) hi) hj⟩

lemma high {v : ℕ} (hv : {i : ℕ | a i = v}.Infinite) (r : ℕ) :
    ∀ᶠ n in atTop, r ≤ c n v := by
  obtain ⟨i,hi⟩ := unbounded_count v hv r
  rw [← hc] at hi
  exact eventually_atTop.2 ⟨i, fun _ h => hi.trans (count_mono hc h v)⟩

end Counts

-- These initial identities follow the proof of @thehalvo in R1.
private lemma ones_and_bound (n : ℕ) :
    ((List.range (n + 4)).map a).count 1 = 3 ∧ 2 ≤ a (n + 4) := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((List.range ((n + 4) + 1)).map a).count 1 = 3 ∧ 2 ≤ a ((n + 4) + 1)
    constructor
    · rw [OMA.R_oeis_a384336_R1.count_step, if_neg (by omega), ih.1]
    · rw [successor_eq _ (by omega)]
      have h := List.count_le_length (a := 1)
        (l := ((List.range (n + 4)).map a).filter (fun v => decide (v ∣ a (n + 4))))
      rw [List.count_filter (by simp), ih.1] at h
      omega

private lemma early_values {i : ℕ} (hi : i < 5) : a i = 1 ∨ a i = 2 := by
  interval_cases i <;> decide

private lemma number_of_twos (n : ℕ) : ((List.range (n + 5)).map a).count 2 = 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    change ((List.range ((n + 5) + 1)).map a).count 2 = 2
    have h := List.count_le_length (a := 1)
      (l := ((List.range (n + 4)).map a).filter (fun v => decide (v ∣ a (n + 4))))
    rw [List.count_filter (by simp), (ones_and_bound n).1, ← successor_eq _ (by omega)] at h
    have hne : a (n + 5) ≠ 2 := Nat.ne_of_gt h
    rw [OMA.R_oeis_a384336_R1.count_step, if_neg hne, ih]

lemma pos_a (i : ℕ) : 0 < a i := by
  by_cases h : i < 5
  · rcases early_values h with e|e <;> omega
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ i by omega)
    have := (ones_and_bound j).2
    omega

private lemma divisors_list (l : List ℕ) (v : ℕ) (hv : 0 < v) :
    (l.filter (fun d => decide (d ∣ v))).length = ∑ d ∈ v.divisors, l.count d := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp_rw [List.count_cons, beq_iff_eq, sum_add_distrib, sum_ite_eq, Nat.mem_divisors]
    by_cases he : x ∣ v <;> simp [he, hv.ne', ih]

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma ones {i : ℕ} (hi : 4 ≤ i) : c i 1 = 3 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [hc, (ones_and_bound n).1]

lemma twos {i : ℕ} (hi : 5 ≤ i) : c i 2 = 2 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' hi
  rw [hc, number_of_twos]

lemma outcome {i v : ℕ} (hi : 0 < i) (h : a i = v) :
    a (i+1) = ∑ d ∈ v.divisors, c i d := by
  have hv := h ▸ pos_a i
  rw [successor_eq i hi, h, divisors_list _ _ hv]
  simp_rw [hc]

lemma out_strict {i j : ℕ} (hi : 0 < i) (hj : i < j) (h : a i = a j) :
    a (i+1) < a (j+1) := by
  rw [outcome hc hi h, outcome hc (by omega : 0 < j) rfl]
  exact sum_lt_sum (fun d _ => count_mono hc hj.le d)
    ⟨a j, Nat.mem_divisors.mpr ⟨dvd_refl _, (pos_a j).ne'⟩, after_visit hc h hj⟩

lemma nvis {n v : ℕ} (h : c n v = 0) {i : ℕ} (hi : i < n) : a i ≠ v :=
  fun e => by have := after_visit hc e hi; omega

lemma bound_vis (n v : ℕ) {b : ℕ}
    (h : ∀ i < n, a i = v → c i v < b) : c n v ≤ b := by
  by_contra! hne
  obtain ⟨i,hi,e,hb⟩ := visit hc hne
  exact (h i hi e).ne hb

lemma count_gap {i j v : ℕ} (h : c i v < c j v) :
    ∃ k, i ≤ k ∧ k < j ∧ a k = v := by
  obtain ⟨k,hk,e,hk'⟩ := visit hc h
  exact ⟨k,by by_contra! h'; have := after_visit hc e h'; omega,hk,e⟩

lemma prime_out {p i : ℕ} (hp : Nat.Prime p) (h : 2 < p) (he : a i = p) :
    a (i+1) = 3 + c i p := by
  rw [hc, prime_successor hp h he]

lemma list_out {d i : ℕ} (hd : 3 ≤ d) (hd' : d ≤ 5) (he : a i = d) :
    a (i+1) = (if d = 4 then 5 else 3) + c i d := by
  interval_cases d
  · exact prime_out hc (by decide) (by decide) he
  · rw [hc, four_successor he]; rfl
  · exact prime_out hc (by decide) (by decide) he

lemma list_hit {n v d : ℕ} (hd : 3 ≤ d) (hd' : d ≤ 5) (hv : 5 ≤ v)
    (h : v ≤ c n d + 1) :
    ∃ i, i+1 < n ∧ a i = d ∧ a (i+1) = v := by
  let b := if d = 4 then 5 else 3
  have hb : 3 ≤ b ∧ b ≤ 5 := by unfold b; split <;> omega
  have hcnt : v-b < c n d := by omega
  obtain ⟨i,hi,e,hr⟩ := visit hc hcnt
  have eq := list_out hc hd hd' e
  change a (i+1) = b + c i d at eq
  have hout : a (i+1) = v := by omega
  by_cases hn : i+1 < n
  · exact ⟨i,hn,e,hout⟩
  · have hn' : n = i+1 := by omega
    subst n
    rw [add_visit hc, if_pos e] at h
    omega

lemma sources {r n v : ℕ}
    (hs : ∀ d ∈ Icc 3 (r+2), ∃ i, i+1 < n ∧ a i = d ∧ a (i+1) = v) :
    r ≤ c n v ∧ (c n v ≤ r → ∀ i, i+1 < n → a (i+1) = v → 3 ≤ a i ∧ a i ≤ r+2) := by
  let t := (range n).filter fun i => a i = v
  let s := t.image (fun i => a (i-1))
  have hs' : s.card ≤ c n v := by rw [hits hc]; exact card_image_le
  have hsub : Icc 3 (r+2) ⊆ s := by
    intro d hd
    obtain ⟨i,hi,e,hv'⟩ := hs d hd
    exact mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_range.mpr hi,hv'⟩,by simpa using e⟩
  have he : #(Icc 3 (r+2)) = r := by rw [Nat.card_Icc]; omega
  have := card_le_card hsub
  refine ⟨by omega,?_⟩
  intro hv' i hi hi'
  have heq : Icc 3 (r+2) = s := eq_of_subset_of_card_le hsub (by omega)
  apply mem_Icc.mp
  rw [heq]
  exact mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_range.mpr hi,hi'⟩,rfl⟩

lemma lists_count {n v r : ℕ} (h : r ≤ 3) (hv : 5 ≤ v)
    (hreach : ∀ d, 3 ≤ d → d ≤ r+2 → v ≤ c n d + 1) :
    r ≤ c n v ∧ (c n v ≤ r → ∀ i, i+1 < n → a (i+1) = v → 3 ≤ a i ∧ a i ≤ r+2) := by
  apply sources hc
  intro d hd
  obtain ⟨hl,hu⟩ := mem_Icc.mp hd
  exact list_hit hc hl (by omega) hv (hreach d hl hu)

lemma prime_cap {r : ℕ} (hf : {i : ℕ | a i = r+3}.Finite) :
    ∀ᶠ p in atTop, Nat.Prime p → ∀ n, c n p ≤ r := by
  obtain ⟨b,hb⟩ := hf.bddAbove
  filter_upwards [eventually_gt_atTop 2, eventually_gt_atTop ((range (b+1)).sup a)]
    with p hp hb' hpr n
  by_contra! h
  obtain ⟨i,_,e,he⟩ := visit hc h
  have h' : a (i+1) = r+3 := by rw [prime_out hc hpr hp e, he, add_comm]
  have hi : i+1 ≤ b := hb h'
  have := le_sup (f := a) (mem_range.mpr (show i < b+1 by omega))
  omega

lemma lists_all {v r : ℕ} (h : r ≤ 3) (hv : 5 ≤ v)
    (hr : ∀ d, 3 ≤ d → d ≤ r+2 → {i : ℕ | a i = d}.Infinite) :
    ∀ᶠ n in atTop, r ≤ c n v ∧
      (c n v ≤ r → ∀ i, i+1 < n → a (i+1) = v → 3 ≤ a i ∧ a i ≤ r+2) := by
  have hh : ∀ᶠ n in atTop, ∀ d ∈ Icc 3 (r+2), v ≤ c n d :=
    (eventually_all_finset _).2 fun d hd =>
      high hc (hr d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) v
  filter_upwards [hh] with n hn
  exact lists_count hc h hv fun d h1 h2 => (hn d (mem_Icc.mpr ⟨h1,h2⟩)).trans (Nat.le_succ _)

lemma prime_lists {r : ℕ} (h : r ≤ 3)
    (hr : ∀ d, 3 ≤ d → d ≤ r+2 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = r+3}.Finite) :
    ∀ᶠ p in atTop, Nat.Prime p → (∀ n, c n p ≤ r) ∧
      (∀ᶠ n in atTop, c n p = r) ∧
      ∀ i, a (i+1) = p → 3 ≤ a i ∧ a i ≤ r+2 := by
  filter_upwards [prime_cap hc hf, eventually_ge_atTop 5] with p hp h5 hpr
  have hh := lists_all hc h h5 hr
  refine ⟨hp hpr,?_,?_⟩
  · filter_upwards [hh] with n hn
    exact le_antisymm (hp hpr n) hn.1
  · intro i e
    obtain ⟨n,hn,hi⟩ := (hh.and (eventually_gt_atTop (i+1))).exists
    exact hn.2 (hp hpr n) i hi e

end Counts

lemma sum_mul_prime {b q : ℕ} (hp : Nat.Prime q) (hb : Nat.Coprime b q) (f : ℕ → ℕ) :
    ∑ d ∈ (b*q).divisors, f d = ∑ d ∈ b.divisors, (f d + f (d*q)) := by
  rw [hb.divisors_mul, sum_map]
  change ∑ x ∈ (b.divisors ×ˢ q.divisors).attach, (fun y : ℕ × ℕ => f (y.1*y.2)) x.val = _
  rw [sum_attach _ (fun y : ℕ × ℕ => f (y.1*y.2)), sum_product]
  simp [Nat.Prime.divisors hp, hp.ne_one.symm]

lemma sum_prime_pair {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (f : ℕ → ℕ) :
    ∑ d ∈ (p*q).divisors, f d = f 1 + f q + (f p + f (p*q)) := by
  rw [sum_mul_prime hq (hp.coprime_iff_not_dvd.mpr fun h => hne
    ((Nat.dvd_prime hq).mp h |>.resolve_left hp.ne_one))]
  simp [Nat.Prime.divisors hp, hp.ne_one.symm]

lemma later_index {i v : ℕ} (h : 2 < v) (e : a i = v) : 5 ≤ i := by
  by_contra! hi
  rcases early_values hi with he | he <;> omega

lemma beyond_indices (n : ℕ) :
    ∀ᶠ v in atTop, ∀ i, a i = v → n ≤ i := by
  filter_upwards [eventually_gt_atTop ((range n).sup a)] with v h i e
  by_contra! hi
  have := le_sup (f := a) (mem_range.mpr hi)
  omega

lemma avoids_small (r : ℕ)
    (hcover : ∀ v, 0 < v → (∀ d, 3 ≤ d → d ≤ r+2 → ¬ d ∣ v) →
       {i : ℕ | a i = v}.Finite) (hf : {i : ℕ | a i = r+3}.Finite) (K : ℕ) :
    ∀ᶠ v in atTop, ∀ i, a i = v → ∀ t, t ≤ K → a (i+1) = t →
      (∃ d, 3 ≤ d ∧ d ≤ r+2 ∧ d ∣ t) ∧ t ≠ r+3 := by
  have hs : ∀ᶠ j in atTop, ∀ t ∈ Icc 1 K, a j = t →
      (∃ d, 3 ≤ d ∧ d ≤ r+2 ∧ d ∣ t) ∧ t ≠ r+3 := by
    refine (eventually_all_finset _).2 (fun t ht => ?_)
    by_cases h1 : (∃ d, 3 ≤ d ∧ d ≤ r+2 ∧ d ∣ t) ∧ t ≠ r+3
    · exact Eventually.of_forall (fun _ _ => h1)
    have hfin : {i : ℕ | a i = t}.Finite := by
      by_cases h2 : t = r+3
      · exact h2.symm ▸ hf
      apply hcover t (mem_Icc.mp ht).1
      exact fun d h3 hu hd => h1 ⟨⟨d,h3,hu,hd⟩,h2⟩
    obtain ⟨b,hb⟩ := hfin.bddAbove
    filter_upwards [eventually_gt_atTop b] with j hj e
    exact False.elim ((not_lt.mpr (hb e)) hj)
  obtain ⟨j,hj⟩ := eventually_atTop.1 hs
  filter_upwards [beyond_indices j] with v hv i hi t ht e
  exact hj (i+1) (by have := hv i hi; omega) t
    (mem_Icc.mpr ⟨e ▸ pos_a _,ht⟩) e

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma all_out {v : ℕ} (hv : 0 < v) (hi : {i : ℕ | a i = v}.Infinite)
    (hs : ∀ d ∈ v.divisors.erase v, {i : ℕ | a i = d}.Finite) :
    ∀ᶠ y in atTop, ∃ i, a i = v ∧ a (i+1) = y := by
  have hall : ∀ᶠ n in atTop, ∀ d ∈ v.divisors.erase v, ∀ i ≥ n, a i ≠ d := by
    refine (eventually_all_finset _).2 fun d hd => ?_
    obtain ⟨b,hb⟩ := (hs d hd).bddAbove
    filter_upwards [eventually_gt_atTop b] with n hn i hi' he
    exact (not_lt.mpr (hb he)) (hn.trans_le hi')
  obtain ⟨n,hn,hn'⟩ := (hall.and (eventually_gt_atTop 0)).exists
  let t := ∑ d ∈ v.divisors.erase v, c n d
  filter_upwards [eventually_ge_atTop (c n v + t)] with y hy
  obtain ⟨k,hk⟩ := (high hc hi (y-t+1)).exists
  obtain ⟨i,_,e,he⟩ := visit hc (show y-t < c k v by omega)
  have hnle : n ≤ i := by
    by_contra! h
    have := after_visit hc e h
    omega
  refine ⟨i,e,?_⟩
  have ht : ∑ d ∈ v.divisors.erase v, c i d = t := by
    exact sum_congr rfl fun d hd => count_cap hc (hn d hd) hnle
  rw [outcome hc (by omega : 0 < i) e,
    ← add_sum_erase _ _ (Nat.mem_divisors.mpr ⟨dvd_refl v,hv.ne'⟩), ht]
  omega

lemma cover {r : ℕ} (h : r ≤ 3)
    (hr : ∀ d, 3 ≤ d → d ≤ r+2 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = r+3}.Finite) {v : ℕ} (hv : 0 < v)
    (he : ∀ d, 3 ≤ d → d ≤ r + 2 → ¬ d ∣ v) : {i : ℕ | a i = v}.Finite := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    by_contra hrec
    have hs : ∀ d ∈ v.divisors.erase v, {i : ℕ | a i = d}.Finite := by
      intro d hd
      obtain ⟨hne,hd⟩ := mem_erase.mp hd
      have hh := (Nat.mem_divisors.mp hd).1
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd hv hh) hne) (Nat.pos_of_dvd_of_pos hh hv)
        (fun k hk hk' hk'' => he k hk hk' (dvd_trans hk'' hh))
    obtain ⟨b,hb⟩ := eventually_atTop.1 ((all_out hc hv hrec hs).and (prime_lists hc h hr hf))
    obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes b
    obtain ⟨i,hi,e⟩ := (hb p hp).1
    have ha := ((hb p hp).2 hpr).2.2 i e
    exact he (a i) ha.1 ha.2 (by rw [hi])

lemma pair_out {p q i : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (he : a i = p*q) :
    a (i+1) = 3 + c i p + c i q + c i (p*q) := by
  have hi := later_index (v := p*q) (by nlinarith [hp.two_le, hq.two_le]) he
  rw [outcome hc (by omega : 0 < i) he, sum_prime_pair hp hq hne, ones hc (by omega)]
  omega

lemma earlier_in_list {d i u v : ℕ} (hd : 3 ≤ d) (hu : d ≤ 5) (he : a i = d)
    (hy : a (i+1) = v) (hu' : 5 ≤ u) (hlt : u < v) :
    ∃ j < i, a j = d ∧ a (j+1) = u := by
  let b := if d = 4 then 5 else 3
  have hb : b ≤ 5 := by unfold b; split <;> omega
  have hv : b + c i d = v := (list_out hc hd hu he).symm.trans hy
  obtain ⟨j, hj, hj', e⟩ := visit hc (show u-b < c i d by omega)
  have he' : a (j+1) = b + c j d := list_out hc hd hu hj'
  exact ⟨j,hj,hj',by omega⟩

lemma list_finish {r v : ℕ} (hl : 1 ≤ r) (hu : r ≤ 3) (hv : 5 ≤ v)
    (hr : ∀ d, 3 ≤ d → d ≤ r+2 → {i : ℕ | a i = d}.Infinite) :
    ∃ i, a i = v ∧ r ≤ c i v + 1 ∧
      (∀ u, 5 ≤ u → u < v → r ≤ c i u) ∧
      (c i v + 1 ≤ r → ∀ j, a (j+1) = v → j+1 ≤ i → 3 ≤ a j ∧ a j ≤ r+2) ∧
      ∀ d ∈ Icc 3 (r+2), ∃ j, j+1 ≤ i ∧ a j = d ∧ a (j+1) = v := by
  have ex (d : ℕ) (hd : d ∈ Icc 3 (r+2)) : ∃ j, a j = d ∧ a (j+1) = v := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    obtain ⟨n,hn⟩ := (high hc (hr d h1 h2) v).exists
    obtain ⟨j,_,hj,e⟩ := list_hit hc h1 (by omega) hv (n:=n) (by omega)
    exact ⟨j,hj,e⟩
  choose! f hf using ex
  have hn : (Icc 3 (r+2)).Nonempty := ⟨3,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨b,hb,hb'⟩ := exists_max_image _ f hn
  let i := f b + 1
  have he : a i = v := (hf b hb).2
  have hs : ∀ d ∈ Icc 3 (r+2), ∃ j, j+1 ≤ i ∧ a j = d ∧ a (j+1) = v :=
    fun d hd => ⟨f d, Nat.succ_le_succ (hb' d hd),hf d hd⟩
  have hc' := sources hc (n := i+1) (r:=r) (v:=v) (by
    intro d hd
    obtain ⟨j,hj,hj'⟩ := hs d hd
    exact ⟨j, Nat.lt_succ_iff.mpr hj,hj'⟩)
  rw [add_visit hc, if_pos he] at hc'
  refine ⟨i,he,hc'.1,?_,fun h j hj hj' => hc'.2 h j (Nat.lt_succ_iff.mpr hj') hj,hs⟩
  intro u hu' huv
  apply (sources hc (n := i) (v := u) (r := r) ?_).1
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  obtain ⟨j,hj,e,e'⟩ := hs d hd
  obtain ⟨k,hk,hk'⟩ := earlier_in_list hc h1 (by omega) e e' hu' huv
  exact ⟨k,by omega,hk'⟩

lemma bad5 (hr : ∀ d, 3 ≤ d → d ≤ 4 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = 5}.Finite) :
    ∀ᶠ v in atTop, ∀ i, a i = v → a (i+1) ≠ 5 ∧ a (i+1) ≠ 7 ∧
      a (i+1) ≠ 10 ∧ a (i+1) ≠ 11 ∧ a (i+1) ≠ 13 ∧ a (i+1) ≠ 14 := by
  filter_upwards [avoids_small 2 (fun _ => cover hc (r:=2) (by decide) hr hf) hf 14]
    with v hv i hi
  by_cases h : a (i+1) ≤ 14
  · obtain ⟨⟨d,h1,h2,hd⟩,hne⟩ := hv i hi _ h rfl
    interval_cases d <;> omega
  · omega

lemma bad6 (hr : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = 6}.Finite) :
    ∀ᶠ v in atTop, ∀ i, a i = v → a (i+1) ≠ 6 ∧ a (i+1) ≠ 7 ∧
      a (i+1) ≠ 11 ∧ a (i+1) ≠ 13 ∧ a (i+1) ≠ 14 := by
  filter_upwards [avoids_small 3 (fun _ => cover hc (r:=3) (by decide) hr hf) hf 14]
    with v hv i hi
  by_cases h : a (i+1) ≤ 14
  · obtain ⟨⟨d,h1,h2,hd⟩,hne⟩ := hv i hi _ h rfl
    interval_cases d <;> omega
  · omega

lemma two_pair {q i : ℕ} (hq : Nat.Prime q) (h : 2 < q) (he : a i = 2*q) :
    a (i+1) = 5 + c i q + c i (2*q) := by
  rw [pair_out hc Nat.prime_two hq h.ne he,
     twos hc (later_index (show 2 < 2*q by omega) he)]

/-- If six stops, fix one large prime p. Among the first three visits to pq,
all three must precede the last q. -/
lemma visits_before_last {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hne : p ≠ q)
    (hp3 : ∀ i, a i = p*q → c i p = 3)
    (hq3 : ∀ i, c i q ≤ 3)
    {n : ℕ} (hn : 2 < c n (p*q))
    (hbad : ∀ i, a i = p*q → a (i+1) ≠ 6 ∧ a (i+1) ≠ 7 ∧
        a (i+1) ≠ 11 ∧ a (i+1) ≠ 13 ∧ a (i+1) ≠ 14) :
    ∀ i, a i = p*q → c i (p*q) ≤ 3 ∧ (c i (p*q) ≤ 2 → c i q ≤ 2) := by
  have floorq (i : ℕ) (e : a i = p*q) : 2 ≤ c i q := by
      by_cases h : c i (p*q) = 0
      · have := pair_out hc hp hq hne e
        have := hp3 i e
        have := hbad i e
        omega
      obtain ⟨j,hj,hj',h0⟩ := visit hc (Nat.pos_of_ne_zero h)
      have := pair_out hc hp hq hne hj'
      have := hp3 j hj'
      have := hbad j hj'
      have := count_mono hc hj.le q
      omega
  have aux (i : ℕ) (e : a i = p*q) :
      2 ≤ c i q ∧ (c i (p*q) ≤ 2 → c i q ≤ 2) ∧ c i (p*q) ≠ 4 := by
    have h2 := floorq i e
    have h1 := pair_out hc hp hq hne e
    have h2' := hp3 i e
    have h3 := hbad i e
    have h4 := hq3 i
    have hne4 : c i (p*q) ≠ 4 := by
      intro he
      obtain ⟨j,hj,hj',hj''⟩ := visit hc (n := i) (v := p*q) (r := 3) (by omega)
      have := floorq j hj'
      have := count_mono hc hj.le q
      have := hp3 j hj'
      have := pair_out hc hp hq hne hj'
      have := hbad j hj'
      omega
    refine ⟨h2,?_,hne4⟩
    intro ht
    have ht' := hn
    obtain ⟨j,hj,hj',hj''⟩ := visit hc ht'
    have hji : i ≤ j := by
      by_contra! hji
      have := after_visit hc hj' hji
      omega
    have := count_mono hc hji q
    have := hp3 j hj'
    have := pair_out hc hp hq hne hj'
    have := hbad j hj'
    have := hq3 j
    omega
  intro i e
  have := aux i e
  refine ⟨?_,this.2.1⟩
  by_contra! hge
  by_cases he : c i (p*q) = 4
  · exact this.2.2 he
  obtain ⟨j,_,hj,hj'⟩ := visit hc (show 4 < c i (p*q) by omega)
  exact (aux j hj).2.2 hj'

/-- Under the hypothesis that six stops, twice every sufficiently large
prime appears before the prime itself, and that visit produces five. -/
lemma double_before (hr : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = 6}.Finite) :
    ∀ᶠ q in atTop, Nat.Prime q →
      ∀ n, a n = q → ∃ j < n, a j = 2*q ∧ a (j+1) = 5 := by
  have hh := prime_lists hc (r:=3) le_rfl hr hf
  obtain ⟨b,hb⟩ := eventually_atTop.1 hh
  obtain ⟨p,hpb,hp⟩ := Nat.exists_infinite_primes (b+4)
  have hp4 : 4 ≤ p := by omega
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((hb p (by omega) hp).2.1)
  obtain ⟨K,hK⟩ := eventually_atTop.1 ((bad6 hc hr hf).and (beyond_indices N))
  filter_upwards [hh, eventually_gt_atTop p, eventually_ge_atTop K] with q hq hlt hKq hqr n en
  have hq1 : 5 ≤ q := by omega
  have hq2 := (hq hqr).1
  have hprod : 2*q < p*q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  obtain ⟨hbq,hbq'⟩ := hK (p*q) (by omega)
  obtain ⟨fin,_,hcnt,_,_,he⟩ :=
    list_finish hc (r:=3) (v:=p*q) (by decide) le_rfl (by omega) hr
  have hnn : 2 < c (fin+1) (p*q) := by
    exact (sources hc (r:=3) (v:=p*q) (n:=fin+1) (by
      intro d hd
      obtain ⟨k,hk,hk'⟩ := he d hd
      exact ⟨k,by omega,hk'⟩)).1
  have hvis := visits_before_last hc hp hqr hlt.ne
    (fun i e => hN i (hbq' i e)) hq2 hnn hbq
  have first : ∃ i, 3 ≤ a i ∧ a i ≤ 5 ∧ a (i+1) = p*q ∧ c (i+1) q ≤ 2 := by
    obtain ⟨i,_,e,e'⟩ := he 3 (by decide)
    obtain ⟨j,_,f,f'⟩ := he 4 (by decide)
    have hne : i ≠ j := by intro h; rw [h] at e; omega
    rcases lt_or_gt_of_ne hne with h|h
    · have h1 := after_visit hc e' (show i+1 < j+1 by omega)
      have h2 := (hvis _ f').1
      exact ⟨i,by omega,by omega,e',(hvis _ e').2 (by omega)⟩
    · have h1 := after_visit hc f' (show j+1 < i+1 by omega)
      have h2 := (hvis _ e').1
      exact ⟨j,by omega,by omega,f',(hvis _ f').2 (by omega)⟩
  obtain ⟨i,h1,h2,e,h3⟩ := first
  obtain ⟨k,hk,_,ek⟩ := earlier_in_list hc h1 h2 rfl e (by omega) hprod
  have hp0 : 0 < c (i+1) (2*q) := (count_pos hc).2 ⟨k+1,by omega,ek⟩
  obtain ⟨j,hj,ej,h0⟩ := visit hc hp0
  have heq := two_pair hc hqr (by omega) ej
  have hle := count_mono hc hj.le q
  have hbad := (hK (2*q) (by omega)).1 j ej
  have hz : c j q = 0 := by omega
  have hjn : j < n := by
    by_contra! h
    rcases eq_or_lt_of_le h with hn|hn
    · subst n; omega
    · have := after_visit hc en hn; omega
  exact ⟨j,hjn,ej,by omega⟩

/-- Count source labels by the positions immediately following their visits. -/
lemma through {S P : Finset ℕ} {n : ℕ}
    (h : ∀ v ∈ P, ∃ i < n, a i = v ∧ a (i+1) ∈ S) :
    P.card ≤ ∑ d ∈ S, c (n+1) d := by
  let T (d : ℕ) := (range (n+1)).filter fun i => a i = d
  have hs : P ⊆ (S.biUnion T).image (fun j => a (j-1)) := by
    intro v hv
    obtain ⟨i,hi,he,hd⟩ := h v hv
    exact mem_image.mpr ⟨i+1,mem_biUnion.mpr ⟨a (i+1),hd,
      mem_filter.mpr ⟨mem_range.mpr (by omega),rfl⟩⟩,by simpa using he⟩
  exact ((card_le_card hs).trans card_image_le).trans
    (card_biUnion_le.trans (sum_le_sum fun d _ => (hits hc _ d).ge))

lemma sum_next_le (n : ℕ) (S : Finset ℕ) :
    ∑ d ∈ S, c (n+1) d ≤ ∑ d ∈ S, c n d + 1 := by
  simp_rw [add_visit hc, sum_add_distrib, sum_ite_eq]
  split <;> omega

end Counts

lemma ordered_product {p q r s : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r) (hs : Nat.Prime s)
    (hlt : p < q) (hlt' : r < s) (h : p*q = r*s) : p = r ∧ q = s := by
  have h1 := hp.dvd_mul.mp (show p ∣ r*s by rw [← h]; exact dvd_mul_right _ _)
  have h2 := hr.dvd_mul.mp (show r ∣ p*q by rw [h]; exact dvd_mul_right _ _)
  have he : p = r := by
    rcases h1 with h1|h1
    · exact (Nat.dvd_prime hr).mp h1 |>.resolve_left hp.ne_one
    rcases h2 with h2|h2
    · exact ((Nat.dvd_prime hp).mp h2 |>.resolve_left hr.ne_one).symm
    have ee := (Nat.dvd_prime hs).mp h1 |>.resolve_left hp.ne_one
    have eq := Nat.le_of_dvd (show 0 < q by omega) h2
    rw [ee] at h
    have := Nat.eq_of_mul_eq_mul_right hs.pos (by rw [mul_comm q]; exact h : q*s = r*s)
    omega
  subst r
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left hp.pos h⟩

lemma prime_pairs (P : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p) :
    P.card * P.card ≤ P.card +
      2 * ((((P ×ˢ P).filter (fun x => x.1 < x.2)).image (fun x => x.1 * x.2)).card) := by
  let L := (P ×ˢ P).filter fun x => x.1 < x.2
  have hinj : Set.InjOn (fun (x : ℕ × ℕ) => x.1 * x.2) L := by
    intro x hx y hy he
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    obtain ⟨hy,hy'⟩ := mem_filter.mp hy
    obtain ⟨a1,a2⟩ := ordered_product (hp _ (mem_product.mp hx).1) (hp _ (mem_product.mp hy).1)
      (hp _ (mem_product.mp hy).2) hx' hy' he
    exact Prod.ext a1 a2
  rw [card_image_of_injOn hinj]
  have sub : P ×ˢ P ⊆ P.image (fun p => (p,p)) ∪ L ∪ L.image Prod.swap := by
    rintro ⟨p,q⟩ h
    obtain ⟨hp',hq⟩ := mem_product.mp h
    rcases lt_trichotomy p q with he|he|he
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨h,he⟩))
    · subst q
      exact mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨p,hp',rfl⟩))
    · exact mem_union_right _ (mem_image.mpr ⟨(q,p),mem_filter.mpr
        ⟨mem_product.mpr ⟨hq,hp'⟩,he⟩,rfl⟩)
  have hh := (card_le_card sub).trans (card_union_le _ _)
  rw [card_product] at hh
  have h1 := card_union_le (P.image (fun p => (p,p))) L
  have h2 : (P.image (fun p => (p,p))).card ≤ P.card := card_image_le
  have h3 : (L.image Prod.swap).card ≤ L.card := card_image_le
  change _ ≤ P.card + 2 * L.card
  omega

lemma discard_small (b y : ℕ) :
    y.primeCounting ≤ #((y.primesLE).filter (fun p => b ≤ p)) + b := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  have h : y.primesLE ⊆ (y.primesLE.filter fun p => b ≤ p) ∪ range b := by
    intro p hp
    exact mem_union.mpr ((le_or_gt b p).imp (fun h => mem_filter.mpr ⟨hp,h⟩) mem_range.mpr)
  simpa only [card_range] using (card_le_card h).trans (card_union_le _ _)

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma hits_prime {n y b v : ℕ}
    (h : ∀ p ≥ b, p ≤ y → Nat.Prime p → ∃ i < n, a (i+1) = v ∧ a i = p) :
    y.primeCounting ≤ c n v + 1 + b := by
  have he := through hc (P:=y.primesLE.filter fun p => b ≤ p) (S:={v}) (n:=n) (by
    intro p hp
    obtain ⟨hp',hh⟩ := mem_filter.mp hp
    obtain ⟨hy,hp''⟩ := Nat.mem_primesLE.mp hp'
    obtain ⟨i,hi,he,e⟩ := h p hh hy hp''
    exact ⟨i,hi,e,mem_singleton.mpr he⟩)
  rw [sum_singleton,add_visit hc] at he
  have := discard_small b y
  split at he <;> omega

lemma many_primes {d n : ℕ} (hd : 3 ≤ d) (hu : d ≤ 5) :
    (c n d).primeCounting ≤ c n 3 + 6 := by
  apply hits_prime hc (b:=5) (v:=3)
  intro p h1 h2 hp
  obtain ⟨i,hi,_,e⟩ := list_hit hc hd hu h1 (show p ≤ c n d+1 by omega)
  obtain ⟨j,hj,hj',h0⟩ := visit hc ((count_pos hc).2 (show ∃ r < n, a r = p from ⟨_,hi,e⟩))
  exact ⟨j,hj,by rw [prime_out hc hp (by omega) hj',h0],hj'⟩

lemma twice_primes {n y : ℕ} (h3 : y ≤ c n 3) (h5 : y ≤ c n 5) :
    y.primeCounting ≤ c n 4 + 6 := by
  apply hits_prime hc (b:=5)
  intro p h1 h2 hp
  obtain ⟨i,hi,e,ei⟩ := list_hit hc (d:=3) le_rfl (by decide) h1 (show p ≤ c n 3 + 1 by omega)
  obtain ⟨j,hj,f,ej⟩ := list_hit hc (d:=5) (by decide) le_rfl h1 (show p ≤ c n 5 + 1 by omega)
  have he : i ≠ j := by intro h; rw [h] at e; omega
  have hn : 1 < c n p := by
    have := after_visit hc ei hi
    have := after_visit hc ej hj
    rcases lt_or_gt_of_ne he with h|h
    · have := after_visit hc ei (show i+1 < j+1 by omega); omega
    · have := after_visit hc ej (show j+1 < i+1 by omega); omega
  obtain ⟨k,hk,hk',h1'⟩ := visit hc hn
  exact ⟨k,hk,by rw [prime_out hc hp (by omega) hk',h1'],hk'⟩

lemma more_fives (hr : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = 6}.Finite) :
    ∃ B, ∀ n, (c n 3).primeCounting ≤ c n 5 + B := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (double_before hc hr hf)
  refine ⟨b+6, fun n => ?_⟩
  let P := (c n 3).primesLE.filter fun p => b+5 ≤ p
  have h := through hc (P:=P.image (fun p => 2*p)) (S:={5}) (n:=n) (by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨hp',hh⟩ := mem_filter.mp hp
    obtain ⟨hy,hp''⟩ := Nat.mem_primesLE.mp hp'
    obtain ⟨j,hj,_,e⟩ := list_hit hc (v:=p) (d:=3) le_rfl (by decide) (by omega)
      (show p ≤ c n 3 + 1 by omega)
    obtain ⟨i,hi,he,e'⟩ := hb p (by omega) hp'' _ e
    exact ⟨i,by omega,he,mem_singleton.mpr e'⟩)
  rw [card_image_of_injective _ (fun x y h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h),
    sum_singleton,add_visit hc] at h
  have hh : (c n 3).primeCounting ≤ P.card + (b+5) := discard_small _ _
  split at h <;> omega

/-- Distinct successors fill a subset of the interval up to the divisor
count. Every sufficiently large prime in that interval is a gap. -/
lemma missing_primes {b v n : ℕ} (h : 2 < v)
    (hp : ∀ i, a i = v → Nat.Prime (a (i+1)) → a (i+1) < b) :
    let T := ∑ d ∈ v.divisors, c n d
    T.primeCounting + c n v ≤ T + b := by
  intro T
  let S := (range n).filter (fun i => a i = v)
  let L := S.image (fun i => a (i+1))
  let P := T.primesLE.filter fun p => b ≤ p
  have hc' : L.card = c n v := by
    unfold L
    rw [hits hc, card_image_of_injOn]
    intro i hi j hj he
    have e := (mem_filter.mp hi).2
    have f := (mem_filter.mp hj).2
    rcases lt_trichotomy i j with ht|ht|ht
    · exact False.elim ((out_strict hc (by have := later_index h e; omega) ht
        (e.trans f.symm)).ne he)
    · exact ht
    · exact False.elim ((out_strict hc (by have := later_index h f; omega) ht
        (f.trans e.symm)).ne he.symm)
  have hdis : Disjoint P L := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx'
    obtain ⟨h1,h2⟩ := mem_filter.mp hx
    exact (hp i (mem_filter.mp hi).2 (Nat.mem_primesLE.mp h1).2).not_ge h2
  have hsub : P ∪ L ⊆ Icc 1 T := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp (mem_filter.mp hx).1
      exact mem_Icc.mpr ⟨h2.pos,h1⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    exact mem_Icc.mpr ⟨pos_a _,by
      rw [outcome hc (by have := later_index h e; omega : 0 < i) e]
      exact sum_le_sum fun d _ => count_mono hc hin.le d⟩
  have hcard := card_le_card hsub
  rw [card_union_of_disjoint hdis,hc',Nat.card_Icc] at hcard
  have he : T.primeCounting ≤ P.card+b := discard_small _ _
  omega

lemma forbid_primes {r : ℕ} (h : r ≤ 3)
    (hr : ∀ d, 3 ≤ d → d ≤ r+2 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = r+3}.Finite) :
    ∃ b, ∀ v, r+2 < v → ∀ i, a i = v → Nat.Prime (a (i+1)) → a (i+1) < b := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (prime_lists hc h hr hf)
  refine ⟨b,fun v hv i hi hp => ?_⟩
  by_contra! hle
  have := ((hb _ hle hp).2.2 i rfl).2
  omega

lemma gap_bounds {r v b : ℕ} (h : 2 < v)
    (hp : ∀ i, a i = v → Nat.Prime (a (i+1)) → a (i+1) < b)
    (n : ℕ) (h6 : 6 = v ∧ r = 3 ∨ 8 = v ∧ r = 4) :
    (c n v).primeCounting ≤ c n r + b + 5 := by
  have hh := missing_primes hc (n:=n) h hp
  have hs : ∑ d ∈ v.divisors, c n d = c n 1 + c n 2 + c n r + c n v := by
    rcases h6 with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · change ∑ d ∈ (2*3:ℕ).divisors, c n d = _
      rw [sum_prime_pair (by decide : Nat.Prime 2) (by decide : Nat.Prime 3) (by decide), show (2:ℕ)*3 = 6 by decide]
      omega
    · rw [show (8:ℕ).divisors = {1,2,4,8} by decide]
      simp; omega
  have h1 := count_mono hc (le_max_left n 5) 1
  have h2 := count_mono hc (le_max_left n 5) 2
  rw [ones hc (i:=max n 5) (by omega)] at h1
  rw [twos hc (i:=max n 5) (by omega)] at h2
  dsimp only at hh
  rw [hs] at hh
  have := Nat.monotone_primeCounting (show c n v ≤ c n 1 + c n 2 + c n r + c n v by omega)
  omega

lemma first_five (hr : ∀ d, 3 ≤ d → d ≤ 4 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = 5}.Finite) :
    ∃ B, ∀ p ≥ B, ∀ q > p, Nat.Prime p → Nat.Prime q →
      ∀ i, a i = p*q → c i (p*q) = 0 →
        (a (i+1) ∈ ({3,4,6} : Finset ℕ)) ∧ ¬(2 ≤ c i p ∧ 2 ≤ c i q) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((bad5 hc hr hf).and (prime_cap hc (r:=2) hf))
  refine ⟨B,fun p hp q hq h1 h2 i e h0 => ?_⟩
  have b1 := (hB _ hp).2 h1 i
  have b2 := (hB _ (hp.trans hq.le)).2 h2 i
  have h3 := (hB (p*q) (hp.trans (Nat.le_mul_of_pos_right _ h2.pos))).1 i e
  have h4 := pair_out hc h1 h2 hq.ne e
  simp only [mem_insert, mem_singleton]
  omega

lemma first_six (hr : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = 6}.Finite) :
    ∃ B, ∀ p ≥ B, ∀ q > p, Nat.Prime p → Nat.Prime q →
      ∀ i, a i = p*q → c i (p*q) = 0 →
        (a (i+1) ∈ ({3,4,5,8} : Finset ℕ)) ∧ ¬(3 ≤ c i p ∧ 3 ≤ c i q) := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 ((bad6 hc hr hf).and (prime_cap hc (r:=3) hf))
  refine ⟨B+5,fun p hp q hq h1 h2 i e h0 => ?_⟩
  have b1 := (hB p (by omega)).2 h1
  have b2 := (hB q (by omega)).2 h2
  have ht := Nat.le_mul_of_pos_right p h2.pos
  have h3 := (hB (p*q) (by omega)).1
  have h4 := pair_out hc h1 h2 hq.ne e
  have hn : ¬ (3 ≤ c i p ∧ 3 ≤ c i q) := by
    rintro ⟨h5,h6⟩
    obtain ⟨n,hn⟩ := (lists_all hc (r:=3) (v:=p*q) le_rfl (by omega) hr).exists
    obtain ⟨j,hj,hj',he⟩ := visit hc (show 2 < c n (p*q) from hn.1)
    have hij : i ≤ j := by
      by_contra! hji
      have := after_visit hc hj' hji
      omega
    have := count_mono hc hij p
    have := count_mono hc hij q
    have := b1 j
    have := b2 j
    have := pair_out hc h1 h2 hq.ne hj'
    have := h3 j hj'
    omega
  have := b1 i
  have := b2 i
  have := h3 i e
  simp only [mem_insert, mem_singleton]
  omega

lemma pair_budget {r y B n : ℕ} {S : Finset ℕ} (hr0 : 0 < r) (h : r ≤ 3) (h5 : 5 ≤ B)
    (hr : ∀ d, 3 ≤ d → d ≤ r+2 → {i : ℕ | a i = d}.Infinite)
    (hp : ∀ p ≥ B, ∀ q > p, Nat.Prime p → Nat.Prime q →
      ∀ i, a i = p*q → c i (p*q) = 0 →
        a (i+1) ∈ S ∧ ¬(r ≤ c i p ∧ r ≤ c i q))
    (hreach : ∀ d, 3 ≤ d → d ≤ r+2 → y ≤ c n d) :
    ∃ D : ℕ, y.primeCounting ≤ D + B ∧
       D * D ≤ D + 2 * ((∑ v ∈ S, c n v) + 1) := by
  let P := y.primesLE.filter fun p => B ≤ p
  have hprime : ∀ p ∈ P, Nat.Prime p := fun p hmem =>
    (Nat.mem_primesLE.mp (mem_filter.mp hmem).1).2
  refine ⟨P.card, discard_small B y, (prime_pairs P hprime).trans ?_⟩
  apply Nat.add_le_add_left
  apply Nat.mul_le_mul_left
  apply le_trans _ (sum_next_le hc n S)
  apply through hc
  intro v hv
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hv
  obtain ⟨hmem,hlt⟩ := mem_filter.mp hpq
  obtain ⟨h1,h2⟩ : p ∈ P ∧ q ∈ P := mem_product.mp hmem
  change p < q at hlt
  change ∃ i < n, a i = p*q ∧ a (i+1) ∈ S
  have hpb := (mem_filter.mp h1).2
  have hpy := (Nat.mem_primesLE.mp (mem_filter.mp h1).1).1
  have hqy := (Nat.mem_primesLE.mp (mem_filter.mp h2).1).1
  have ht := Nat.le_mul_of_pos_right p (hprime q h2).pos
  obtain ⟨k,hk⟩ := (lists_all hc (r:=r) (v:=p*q) h (by omega) hr).exists
  obtain ⟨i,_,e,e0⟩ := visit hc (hr0.trans_le hk.1)
  have he := hp p hpb q hlt (hprime p h1) (hprime q h2) i e e0
  refine ⟨i,?_,e,he.1⟩
  by_contra! hni
  apply he.2
  constructor
  · apply (lists_count hc (r:=r) (n:=i) (v:=p) h (by omega) ?_).1
    exact fun d h1 h2 => (hpy.trans ((hreach d h1 h2).trans (count_mono hc hni d))).trans
      (Nat.le_succ _)
  · apply (lists_count hc (r:=r) (n:=i) (v:=q) h (by omega) ?_).1
    exact fun d h1 h2 => (hqy.trans ((hreach d h1 h2).trans (count_mono hc hni d))).trans
      (Nat.le_succ _)

end Counts

section Growth

private theorem cheb_power {n c : ℕ} (hn : 0 < n)
    (budget : c*n+(n+1) ≤ 2^n) :
    c ≤ (2^n:ℕ).primeCounting := by
  have z : ((2^n:ℕ):ℝ) = 2^n := by norm_cast
  have lg : Real.log ((2^n:ℕ):ℝ) = (n:ℝ) * Real.log 2 := by rw [z,Real.log_pow]
  have pos : 0 < Real.log (2:ℝ) := Real.log_pos (by norm_num)
  have bd : Real.log (((2^n:ℕ):ℝ)+1) ≤ ((n:ℝ)+1) * Real.log 2 := by
    have H : ((2^n:ℕ):ℝ)+1 ≤ 2^(n+1) := by
      exact_mod_cast (show 2^n+1 ≤ (2:ℕ)^(n+1) by rw [pow_succ];have := Nat.one_le_two_pow (n:=n);omega)
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using Real.log_le_log (by positivity) H
  have C : (c:ℝ) ≤ (((2^n:ℕ):ℝ)*Real.log 2 - Real.log (((2^n:ℕ):ℝ)+1)) /
      Real.log ((2^n:ℕ):ℝ) := by
    rw [lg]
    apply (le_div_iff₀ (by positivity)).mpr
    have B : (c:ℝ)*n+(n+1) ≤ ((2^n:ℕ):ℝ) := by exact_mod_cast budget
    linarith only [bd,mul_le_mul_of_nonneg_right B pos.le]
  exact_mod_cast C.trans (Chebyshev.pi_ge _)

lemma square_vs_power {t : ℕ} (ht : 4 ≤ t) : t*t ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ]; nlinarith

lemma pi_scale {t s : ℕ} (ht : 5 ≤ t) (hs : 2*s+3 ≤ t) :
    2^(s*t) ≤ (2^((s+1)*t) : ℕ).primeCounting := by
  apply cheb_power (by positivity)
  have he : 2*((s+1)*t)+1 ≤ 2^t := by
    apply le_trans _ (square_vs_power (by omega : 4 ≤ t))
    nlinarith
  rw [add_mul,one_mul,pow_add]
  have h1 := Nat.one_le_two_pow (n:=s*t)
  have hh := Nat.mul_le_mul_right ((s+1)*t+1) h1
  have hh' := Nat.mul_le_mul_left (2^(s*t)) he
  rw [one_mul] at hh
  nlinarith only [hh,hh']

lemma scale_grow {t u v : ℕ} (ht : 8 ≤ t) (h : u < v) :
    256 * 2^(u*t) ≤ 2^(v*t) := by
  calc
    _ = 2^8 * 2^(u*t) := by rfl
    _ = 2^(8+u*t) := (pow_add _ _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith)

lemma reduce_count {t s n K : ℕ} (ht : 8 ≤ t) (hs : 2*s+5 ≤ t)
    (hK : K ≤ 2^t) (hs1 : 1 ≤ s) (h : n.primeCounting ≤ 2^(s*t) + K) :
    n < 2^((s+2)*t) := by
  by_contra! hge
  have hπ := (pi_scale (s:=s+1) (t:=t) (by omega) (by omega)).trans
    (Nat.monotone_primeCounting hge)
  have hh := scale_grow ht (show s < s+1 by omega)
  have hk := hK.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show t ≤ s*t by nlinarith))
  have := Nat.one_le_two_pow (n:=s*t)
  omega

lemma scale_pairs {t s r B D : ℕ} (ht : 8 ≤ t) (hr : 2*r+3 ≤ t)
    (hB : B ≤ 2^t) (hr1 : 1 < r) (hs : s < r+r)
    (h1 : (2^((r+1)*t) : ℕ).primeCounting ≤ D+B)
    (h2 : D * D ≤ D + 12 * 2^(s*t)) : False := by
  have ha := (pi_scale (s:=r) (by omega : 5 ≤ t) hr).trans h1
  have hb : 256 * B ≤ 2^(r*t) := by
    have := scale_grow ht hr1
    rw [one_mul] at this
    omega
  have hm := Nat.one_le_two_pow (n:=r*t)
  have hD : 1 ≤ D := by omega
  have hh := scale_grow ht hs
  rw [add_mul, pow_add] at hh
  have hU : 8 ≤ 2^(r*t) :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ r*t by nlinarith)
  have hs' : 2^(r*t) ≤ 2*D := by omega
  have : 2 ≤ D := by omega
  nlinarith only [hh,h2,this,Nat.mul_le_mul hs' hs']

end Growth

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma fourth_scale (hr : ∀ d, 3 ≤ d → d ≤ 4 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = 5}.Finite) (s : ℕ) (hs : 2 ≤ s) :
    ∀ᶠ t in atTop, ∀ n, c n 3 ≤ 2^((2*s)*t) → c n 4 < 2^((s+6)*t) := by
  obtain ⟨b,hb⟩ := first_five hc hr hf
  obtain ⟨K,hK⟩ := forbid_primes hc (r:=2) (by decide) hr hf
  filter_upwards [eventually_ge_atTop (4*s+30), eventually_ge_atTop (K+b+10)]
    with t ht ht' n hn
  have ht2 := Nat.lt_two_pow_self (n:=t)
  have hy : c n 4 < 2^((2*s+2)*t) := by
    apply reduce_count (K:=6) (by omega) (by omega) (by omega) (by omega)
    exact (many_primes hc (n:=n) (d:=4) (by decide) (by decide)).trans
      (Nat.add_le_add_right hn _)
  have hz : c n 6 < 2^((2*s+2)*t) := by
    apply reduce_count (K:=K+5) (by omega) (by omega) (by omega) (by omega)
    have := gap_bounds hc (r:=3) (by decide : 2 < 6) (hK 6 (by decide)) n
      (Or.inl ⟨rfl,rfl⟩)
    omega
  by_contra! hge
  have hX : 2^((s+4)*t) ≤ c n 3 := by
    by_contra! hlt
    have hu := reduce_count (n:=c n 4) (K:=6) (s:=s+4)
      (by omega : 8 ≤ t) (by omega) (by omega) (by omega)
      ((many_primes hc (n:=n) (d:=4) (by decide) (by decide)).trans
        (Nat.add_le_add_right hlt.le _))
    exact hu.not_ge hge
  have hY : 2^((s+4)*t) ≤ c n 4 :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_right t (by omega : s+4 ≤ s+6))) hge
  obtain ⟨D,h₁,h₂⟩ := pair_budget hc (n:=n) (S:={3,4,6}) (r:=2) (y:=2^((s+4)*t))
    (B:=b+5) (by decide) (by decide) (by omega) hr (fun p h => hb p (by omega))
    (by intro d hl hu; interval_cases d <;> assumption)
  norm_num at h₂
  have hx := hn.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right t (by omega : 2*s ≤ 2*s+2)))
  exact scale_pairs (s:=2*s+2) (r:=s+3) (by omega : 8 ≤ t)
    (by omega) (by omega) (by omega) (by omega) h₁ (by omega)

theorem six_recurs (hr : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) :
    {i : ℕ | a i = 6}.Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := first_six hc hr hf
  obtain ⟨K,hK⟩ := forbid_primes hc (r:=3) (by decide) hr hf
  obtain ⟨L,hL⟩ := more_fives hc hr hf
  let t := K+b+L+100
  have ht : K+b+L+100 ≤ t := le_rfl
  have ht2 := Nat.lt_two_pow_self (n:=t)
  obtain ⟨m,hm⟩ := (high hc (hr 3 le_rfl (by decide)) (2^(32*t)+1)).exists
  obtain ⟨n,_,_,hn⟩ := visit hc (n:=m) (r:=2^(32*t)) (v:=3) (by omega)
  have h5 : 2^(30*t) ≤ c n 5 := by
    by_contra! hlt
    have hu := reduce_count (n:=c n 3) (K:=L) (s:=30)
      (by omega : 8 ≤ t) (by omega) (by omega) (by omega)
      ((hL n).trans (Nat.add_le_add_right hlt.le _))
    exact hu.ne hn
  have h3 : 2^(30*t) ≤ c n 3 := le_trans (Nat.pow_le_pow_right
    (by decide : 0 < 2) (Nat.mul_le_mul_right t (by decide : 30 ≤ 32))) hn.ge
  have h4 : 2^(28*t) ≤ c n 4 := by
    by_contra! hlt
    have hu := reduce_count (n:=2^(30*t)) (K:=6) (s:=28)
      (by omega : 8 ≤ t) (by omega) (by omega) (by omega)
      ((twice_primes hc h3 h5).trans (Nat.add_le_add_right hlt.le _))
    exact (lt_irrefl _ hu)
  have h45 : ∀ d, 3 ≤ d → d ≤ 5 → c n d < 2^(34*t) := by
    intro d hd hu
    apply reduce_count (s:=32) (K:=6) (by omega) (by omega) (by omega) (by omega)
    rw [← hn]
    exact many_primes hc hd hu
  have h8 : c n 8 < 2^(36*t) := by
    apply reduce_count (s:=34) (K:=K+5) (by omega) (by omega) (by omega) (by omega)
    have := gap_bounds hc (r:=4) (by decide : 2 < 8) (hK 8 (by decide)) n
      (Or.inr ⟨rfl,rfl⟩)
    have := h45 4 (by decide) (by decide)
    omega
  have hle := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right t (by decide : 28 ≤ 30))
  obtain ⟨D,h₁,h₂⟩ := pair_budget hc (n:=n) (S:={3,4,5,8}) (r:=3) (y:=2^(28*t))
    (B:=b+5) (by decide) le_rfl (by omega) hr (fun p h => hb p (by omega))
    (by intro d hl hu; interval_cases d <;> first | exact h4 | exact hle.trans h3 | exact hle.trans h5)
  norm_num at h₂
  have hL' := Nat.pow_le_pow_right (by decide : 0 < 2)
    (Nat.mul_le_mul_right t (by decide : 34 ≤ 36))
  have := h45 3 (by decide) (by decide)
  have := h45 4 (by decide) (by decide)
  have := h45 5 (by decide) (by decide)
  exact scale_pairs (s:=36) (r:=27) (by omega : 8 ≤ t)
    (by omega) (by omega) (by omega) (by omega) h₁ (by omega)

lemma one_only {n s : ℕ} (hs : 5+c n 4 < s)
    (hl : ∀ i, a (i+1) = s → 3 ≤ a i ∧ a i ≤ 4) :
    c n s ≤ 1 := by
  have H (i : ℕ) (hi : i < n) (e : a i = s) :
      a (i-1) = 3 ∧ a ((i-1)+1) = s ∧ 0 < i-1 := by
    have := later_index (by omega : 2 < s) e
    have he : a ((i-1)+1) = s := by rwa [Nat.sub_add_cancel (by omega)]
    have hb := hl _ he
    have hc' := list_out hc hb.1 (by omega) rfl
    have hm := count_mono hc (by omega : i-1 ≤ n) 4
    by_cases h4 : a (i-1) = 4
    · rw [h4,if_pos rfl] at hc'
      omega
    · exact ⟨by omega,he,by omega⟩
  apply bound_vis hc
  intro i hi e
  by_contra! h
  obtain ⟨j,hj,ej,_⟩ := visit hc (n:=i) (v:=s) (r:=0) (by omega)
  obtain ⟨e1,e2,e3⟩ := H i hi e
  obtain ⟨f1,f2,f3⟩ := H j (hj.trans hi) ej
  have := out_strict hc f3 (show j-1 < i-1 by omega) (f1.trans e1.symm)
  omega

lemma before_pair {p s i : ℕ} (hp : Nat.Prime p) (hs : Nat.Prime s) (hne : p ≠ s)
    (hbad : ∀ j, a j = p*s → a (j+1) ≠ 5 ∧ a (j+1) ≠ 7)
    (hprior : ∀ j, a j = p*s → c j p = 2)
    (hcs : c i s ≤ 1) (he : 0 < c i (p*s)) : c i (p*s) = 1 ∧ c i s = 1 := by
  obtain ⟨j,hj,ej,h0⟩ := visit hc he
  have := pair_out hc hp hs hne ej
  have := hbad j ej
  have := hprior j ej
  have := count_mono hc hj.le s
  refine ⟨?_,by omega⟩
  by_contra! h
  obtain ⟨k,hk,ek,h1⟩ := visit hc (show 1 < c i (p*s) by omega)
  have := pair_out hc hp hs hne ek
  have := hbad k ek
  have := hprior k ek
  have := count_mono hc hk.le s
  have hjk : j ≤ k := by
    by_contra! hh
    have := after_visit hc ek hh
    omega
  have := count_mono hc hjk s
  omega

lemma triple_out {p q s i : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hs : Nat.Prime s)
    (hpq : p < q) (hqs : q < s) (e : a i = p*q*s) :
    a (i+1) = 3 + c i s + (c i q + c i (q*s)) +
      (c i p + c i (p*s) + (c i (p*q) + c i (p*q*s))) := by
  have hcop := hs.coprime_iff_not_dvd.mpr (show ¬ s ∣ p*q by
    rw [hs.dvd_mul]
    exact not_or.mpr ⟨fun h => (Nat.le_of_dvd hp.pos h).not_gt (hpq.trans hqs),
      fun h => (Nat.le_of_dvd hq.pos h).not_gt hqs⟩)
  have hi := later_index (show 2 < p*q*s by
    have h := Nat.le_mul_of_pos_left s (Nat.mul_pos hp.pos hq.pos)
    have := hp.two_le
    omega) e
  rw [outcome hc (by omega : 0 < i) e, sum_mul_prime hs hcop.symm,
    sum_prime_pair hp hq hpq.ne,ones hc (by omega)]
  simp only [one_mul]

/-- At the scheduled occurrence of pqs, the preceding divisors force
an impossible first or second small successor. -/
lemma triple_block {p q s i : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q) (hs : Nat.Prime s)
    (hpq : p < q) (hqs : q < s)
    (hpri : ∀ j, a j = p*q*s → c j p = 2 ∧ c j q = 2 ∧ c j (p*q) = 3)
    (hbad : ∀ j, a j = p*q*s → a (j+1) ≠ 10 ∧ a (j+1) ≠ 11 ∧
      a (j+1) ≠ 13 ∧ a (j+1) ≠ 14)
    (he : a i = p*q*s) (h1 : c i s = 1) (h2 : c i (p*s) = 1) (h3 : c i (q*s) = 1) :
    False := by
  have out (j : ℕ) (ej : a j = p*q*s) :
      a (j+1) = 10 + c j s + c j (p*s) + c j (q*s) + c j (p*q*s) := by
    obtain ⟨ep,eq',epq⟩ := hpri j ej
    rw [triple_out hc hp hq hs hpq hqs ej,ep,eq',epq]
    omega
  have := out i he
  have := hbad i he
  have h : 1 < c i (p*q*s) := by omega
  obtain ⟨j,hj,ej,hx⟩ := visit hc h
  obtain ⟨k,hk,ek,hy⟩ := visit hc (show 0 < c j (p*q*s) by omega)
  have hx1 := count_mono hc hk.le s
  have hx2 := count_mono hc hk.le (p*s)
  have hx3 := count_mono hc hk.le (q*s)
  have hy1 := count_mono hc hj.le s
  have hy2 := count_mono hc hj.le (p*s)
  have hy3 := count_mono hc hj.le (q*s)
  have := out k ek
  have := hbad k ek
  have := out j ej
  have := hbad j ej
  omega

lemma no_three_pairs (hr : ∀ d, 3 ≤ d → d ≤ 4 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = 5}.Finite) {p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hpq : p < q) (hprior : ∀ᶠ n in atTop, c n p = 2 ∧ c n q = 2) :
    ¬ (∀ᶠ n in atTop, c n (p*q) = 3) := by
  intro h3
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hprior.and h3)
  obtain ⟨B,hB⟩ := eventually_atTop.1
    (((bad5 hc hr hf).and (beyond_indices N)).and (prime_lists hc (r:=2) (by decide) hr hf))
  obtain ⟨t,ht,hscale⟩ := ((eventually_ge_atTop (p*q+B+2100)).and
    (fourth_scale hc hr hf 500 (by decide))).exists
  have ht2 := Nat.lt_two_pow_self (n:=t)
  have hpq' : q ≤ p*q := Nat.le_mul_of_pos_left _ hp.pos
  have hw : 2^t ≤ 2^(700*t) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  obtain ⟨s,hs0,hs1,hs⟩ : ∃ s : ℕ, 2^(700*t) < s ∧ s ≤ 2^(900*t) ∧ Nat.Prime s := by
    by_contra! h
    have hu : (2^(900*t):ℕ).primesLE ⊆ Icc 1 (2^(700*t)) := by
      intro s hs
      obtain ⟨hs1,hp'⟩ := Nat.mem_primesLE.mp hs
      exact mem_Icc.mpr ⟨hp'.pos,le_of_not_gt fun h' => h s h' hs1 hp'⟩
    have hh := card_le_card hu
    rw [Nat.primesLE_card_eq_primeCounting,Nat.card_Icc] at hh
    have hl := pi_scale (s:=899) (by omega : 5 ≤ t) (by omega)
    change 2^(899*t) ≤ (2^(900*t):ℕ).primeCounting at hl
    have he := scale_grow (by omega : 8 ≤ t) (by decide : 700 < 899)
    have hz := Nat.one_le_two_pow (n:=700*t)
    omega
  have hqs : q < s := by omega
  have hs5 : 5 ≤ s := by omega
  obtain ⟨n,hn⟩ := (high hc (hr 3 le_rfl (by decide)) (2^(1000*t)+1)).exists
  obtain ⟨m,_,_,hm⟩ := visit hc (n:=n) (v:=3) (r:=2^(1000*t)) (by omega)
  have ha : c m 4 < 2^(506*t) := hscale m hm.le
  have hcs := one_only hc (n:=m) (s:=s)
    (by have := scale_grow (by omega : 8 ≤ t) (by decide : 506 < 700)
        have := Nat.one_le_two_pow (n:=506*t)
        omega)
    ((hB s (by omega)).2 hs).2.2
  have hps := Nat.le_mul_of_pos_left s hp.pos
  have hqs' := Nat.le_mul_of_pos_left s hq.pos
  have h1 : p*s < p*q*s := by
    rw [mul_right_comm p q]
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt (Nat.mul_pos hp.pos hs.pos)
  have h2 : q*s < p*q*s := by
    rw [mul_assoc]
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt (Nat.mul_pos hq.pos hs.pos)
  have hy : p*q*s ≤ 2^(1000*t) := calc
    _ ≤ 2^t * 2^(900*t) := Nat.mul_le_mul (by omega) hs1
    _ ≤ _ := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  obtain ⟨j,hj,hj',ej⟩ := list_hit hc (v:=p*q*s) (d:=3) le_rfl (by decide)
    (by omega) (show p*q*s ≤ c m 3 + 1 by omega)
  have he (v : ℕ) (hv : 5 ≤ v) (hv' : v < p*q*s) : 0 < c (j+1) v := by
    obtain ⟨k,hk,_,ek⟩ := earlier_in_list hc le_rfl (by decide : 3 ≤ 5) hj' ej hv hv'
    exact (count_pos hc).2 ⟨k+1,by omega,ek⟩
  have hi := (count_mono hc hj.le s).trans hcs
  obtain ⟨hp1,hs'⟩ := before_pair hc hp hs (hpq.trans hqs).ne
    (fun i e => ⟨((hB (p*s) (by omega)).1.1 i e).1, ((hB (p*s) (by omega)).1.1 i e).2.1⟩)
    (fun i e => (hN i ((hB (p*s) (by omega)).1.2 i e)).1.1)
    hi (he (p*s) (by omega) h1)
  obtain ⟨hq1,_⟩ := before_pair hc hq hs hqs.ne
    (fun i e => ⟨((hB (q*s) (by omega)).1.1 i e).1, ((hB (q*s) (by omega)).1.1 i e).2.1⟩)
    (fun i e => (hN i ((hB (q*s) (by omega)).1.2 i e)).1.2)
    hi (he (q*s) (by omega) h2)
  have htr := (hB (p*q*s) (by omega)).1
  refine triple_block hc hp hq hs hpq hqs ?_ ?_ ej hs' hp1 hq1
  · intro i e
    obtain ⟨⟨a1,a2⟩,a3⟩ := hN i (htr.2 i e)
    exact ⟨a1,a2,a3⟩
  · exact fun i e => (htr.1 i e).2.2

lemma third_needed (hr : ∀ d, 3 ≤ d → d ≤ 4 → {i : ℕ | a i = d}.Infinite)
    {p v j : ℕ} (h : 5 ≤ p) (h' : p < v) (hj : a j = v) (h0 : c j p = 0) :
    ∃ i, a i = v ∧ 2 ≤ c i v ∧ (∀ u, 5 ≤ u → u < v → 2 ≤ c i u) := by
  obtain ⟨i,e,hc',hbefore,hex,_⟩ :=
    list_finish hc (r:=2) (by decide) (by decide) (show 5 ≤ v by omega) hr
  have hh := hbefore p h h'
  have hji : j < i := by
    by_contra! hle
    have := count_mono hc hle p
    omega
  refine ⟨i,e,?_,hbefore⟩
  by_contra! hsmall
  have hpos := later_index (by omega : 2 < v) hj
  have hj' : a ((j-1)+1) = v := by rwa [Nat.sub_add_cancel (by omega)]
  have he := hex (by omega) _ hj' (by omega)
  obtain ⟨k,hk,_,ek⟩ := earlier_in_list hc he.1 (by omega) rfl hj' h h'
  have := (count_pos hc).2 (show ∃ r < j, a r = p from ⟨k+1,by omega,ek⟩)
  omega

lemma square_four (hr : ∀ d, 3 ≤ d → d ≤ 4 → {i : ℕ | a i = d}.Infinite)
    {p j : ℕ} (hp : Nat.Prime p) (h : 5 ≤ p) (hj : a j = p*p) (h0 : c j p = 0)
    (hcap : ∀ n, c n p ≤ 2)
    (hbad : ∀ i, a i = p*p → a (i+1) ≠ 5 ∧ a (i+1) ≠ 7) :
    ∃ k, a k = p*p ∧ a (k+1) = 4 ∧ c k p = 0 := by
  have h2 := third_needed hc hr h (show p < p*p by nlinarith) hj h0
  obtain ⟨i,ei,hi,_⟩ := h2
  obtain ⟨k,hk,ek,hk'⟩ := visit hc (show 1 < c i (p*p) by omega)
  obtain ⟨t,ht,et,ht'⟩ := visit hc
    (show 2 < c (i+1) (p*p) by
      rw [add_visit hc, if_pos ei]; omega)
  have he (v : ℕ) (e : a v = p*p) :
      a (v+1) = 3 + c v p + c v (p*p) := by
    rw [hc, hc, ← pow_two]
    exact square_successor hp (by rw [pow_two,e])
  have := he t et
  have := hbad t et
  have := hcap t
  have := he k ek
  have := hbad k ek
  have hkt : k ≤ t := by
    by_contra! hlt
    have := after_visit hc et hlt
    omega
  have := count_mono hc hkt p
  exact ⟨k,ek,by omega,by omega⟩

lemma distinct_four (hr : ∀ d, 3 ≤ d → d ≤ 4 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = 5}.Finite) {p q j : ℕ}
    (hp : Nat.Prime p) (hq : Nat.Prime q) (h : 5 ≤ p) (hlt : p < q)
    (hj : a j = p*q) (h0 : c j p = 0)
    (hcap : ∀ n, c n p ≤ 2) (hcap' : ∀ n, c n q ≤ 2)
    (hbad : ∀ i, a i = p*q → a (i+1) ≠ 5 ∧ a (i+1) ≠ 7 ∧
      a (i+1) ≠ 10 ∧ a (i+1) ≠ 11) :
    ∃ k, a k = p*q ∧ a (k+1) = 4 ∧ c k p = 0 := by
  obtain ⟨i,ei,hi,hb⟩ := third_needed hc hr h (show p < p*q by nlinarith) hj h0
  have hh (n : ℕ) (hn : i ≤ n) : c n p = 2 ∧ c n q = 2 := by
    exact ⟨le_antisymm (hcap n) ((hb p h (by nlinarith)).trans (count_mono hc hn _)),
      le_antisymm (hcap' n) ((hb q (by omega) (by nlinarith)).trans (count_mono hc hn _))⟩
  have hi' : 3 ≤ c (i+1) (p*q) := by rw [add_visit hc, if_pos ei]; omega
  by_contra hn
  obtain ⟨k,_,ek,hk⟩ := visit hc (show 1 < c i (p*q) by omega)
  have he (v : ℕ) (e : a v = p*q) := pair_out hc hp hq hlt.ne e
  have hx : 6 ≤ a (k+1) := by
    have := he k ek
    have := hbad k ek
    by_contra! hsmall
    exact hn ⟨k,ek,by omega,by omega⟩
  have hmk : 2 ≤ c k p + c k q := by have := he k ek; omega
  have hhigh (n : ℕ) (en : a n = p*q) (hn : 2 ≤ c n (p*q)) : 3 ≤ c n p + c n q := by
    have hk' : k ≤ n := by
      by_contra! ht
      have := after_visit hc en ht
      omega
    have := count_mono hc hk' p
    have := count_mono hc hk' q
    by_cases h2 : c n (p*q) = 2
    · have := he n en
      have := hbad n en
      omega
    obtain ⟨u,hu,eu,hu'⟩ := visit hc (show 2 < c n (p*q) by omega)
    have hku : k ≤ u := by
      by_contra! ht
      have := after_visit hc eu ht
      omega
    have := count_mono hc hku p
    have := count_mono hc hku q
    have := count_mono hc hu.le p
    have := count_mono hc hu.le q
    have := he u eu
    have := hbad u eu
    omega
  have hlim (n : ℕ) : c n (p*q) ≤ 4 := by
    by_contra! h5
    obtain ⟨t,_,et,ht⟩ := visit hc h5
    have := hhigh _ et (by omega)
    have := hcap t
    have := hcap' t
    have := he t et
    have := hbad t et
    omega
  have hle (n : ℕ) : c n (p*q) ≤ 3 := by
    apply bound_vis hc
    intro t ht et
    have := after_visit hc et ht
    have := hlim n
    by_contra! h3
    have hit : i ≤ t := by
      by_contra! ht'
      have := after_visit hc et ht'
      have heq := hlim (i+1)
      rw [add_visit hc, if_pos ei] at heq
      omega
    have := hh t hit
    have := hbad t et
    have := he t et
    omega
  exact no_three_pairs hc hr hf hp hq hlt (eventually_atTop.2 ⟨i,hh⟩)
    (eventually_atTop.2 ⟨i+1,fun j hj => le_antisymm (hle _) (hi'.trans (count_mono hc hj _))⟩)

/-- A late return to three cannot have any nontrivial divisor that has
already occurred. In particular all prime factors exceed the current
count of threes. -/
lemma fresh_three {i : ℕ} (hi : 5 ≤ i) (he : a (i+1) = 3)
    (h3 : 5 ≤ c i 3) :
    1 < a i ∧ ∀ p : ℕ, Nat.Prime p → p ∣ a i → c i p = 0 ∧ c i 3 < p := by
  refine ⟨?_,?_⟩
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ i by omega)
    exact (ones_and_bound k).2
  intro p hp hpd
  have ep : c i p = 0 := by
    have hp' := hp.one_lt
    have e := outcome hc (by omega : 0 < i) (rfl : a i = a i)
    rw [← add_sum_erase _ _ (Nat.one_mem_divisors.mpr (pos_a i).ne'), ones hc (by omega)] at e
    have le := single_le_sum (f:=c i) (fun d _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hp'.ne',Nat.mem_divisors.mpr ⟨hpd,(pos_a i).ne'⟩⟩)
    omega
  refine ⟨ep,?_⟩
  by_contra! h
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    rcases hp.eq_two_or_odd with h|h
    · subst p
      have := twos hc hi
      omega
    by_cases h' : p = 3
    · subst p; omega
    omega
  obtain ⟨j,hj,_,ej⟩ := list_hit hc (d:=3) le_rfl (by decide) hp5 (show p ≤ c i 3 + 1 by omega)
  exact nvis hc ep hj ej

end Counts

lemma factor_low {v L U : ℕ} (hv : 1 < v) (hn : ¬Nat.Prime v)
    (hl : ∀ p : ℕ, Nat.Prime p → p ∣ v → L ≤ p)
    (h3 : v < L*L*L) (h2 : v ≤ U*U) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p ≤ q ∧ p ≤ U ∧ v = p*q := by
  obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd hv.ne'
  obtain ⟨q,hq,r,hr⟩ := Nat.exists_prime_and_dvd
    (show k ≠ 1 by intro e; rw [e,mul_one] at hk; exact hn (hk.symm ▸ hp))
  have hv' : v = p*q*r := by rw [hk, hr,mul_assoc]
  have h1 := hl p hp ⟨k,hk⟩
  have h2' := hl q hq (dvd_mul_of_dvd_left (dvd_mul_left q p) r |>.trans (dvd_of_eq hv'.symm))
  have : r = 1 := by
    by_contra he
    obtain ⟨s,hs,hsr⟩ := Nat.exists_prime_and_dvd he
    have h := hl s hs (hsr.trans (hv'.symm ▸ dvd_mul_left r (p*q)))
    have hr' : 0 < r := by by_contra! hz; simp [show r = 0 by omega] at hv'; omega
    have := Nat.mul_le_mul (Nat.mul_le_mul h1 h2') (h.trans (Nat.le_of_dvd hr' hsr))
    omega
  rw [this,mul_one] at hv'
  rcases le_total p q with h|h
  · exact ⟨p,q,hp,hq,h,by nlinarith,hv'⟩
  · exact ⟨q,p,hq,hp,h,by nlinarith,by rw [mul_comm];exact hv'⟩

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma three_budget {n B : ℕ} (hB : 5 ≤ B) (S : Finset ℕ)
    (h : ∀ i < n, 5 ≤ i → a (i+1) = 3 → B ≤ c i 3 → a i ∈ S) :
    c n 3 ≤ B + 1 + S.card := by
  let T := Ico (B+1) (c n 3)
  have ex (r : ℕ) (hr : r ∈ T) :
      ∃ i < n, 5 ≤ i ∧ a (i+1) = 3 ∧ c i 3 = r ∧ a i ∈ S := by
    obtain ⟨hl,hu⟩ := mem_Ico.mp hr
    obtain ⟨j,hj,ej,hj'⟩ := visit hc hu
    have hj5 := later_index (by decide : 2 < 3) ej
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ j by omega)
    rw [add_comm 1 i] at ej hj hj' hj5
    have hi : B ≤ i := by
      have hct := List.count_le_length (a:=3) (l:=(List.range (i+1)).map a)
      rw [← hc,List.length_map,List.length_range] at hct
      omega
    have hi' : c i 3 = r := by
      rw [add_visit hc] at hj'
      split at hj' <;> rename_i hif
      · have := list_out hc le_rfl (by decide : 3 ≤ 5) hif
        rw [if_neg (by decide : 3 ≠ 4)] at this
        omega
      omega
    exact ⟨i,by omega,by omega,ej,hi',h i (by omega) (by omega) ej (by omega)⟩
  choose! f hf using ex
  have le : T.card ≤ S.card := by
    apply card_le_card_of_injOn (fun r => a (f r))
    · exact fun r hr => (hf r hr).2.2.2.2
    intro x hx y hy he
    obtain ⟨_,h1,e1,f1,_⟩ := hf x hx
    obtain ⟨_,h2,e2,f2,_⟩ := hf y hy
    change a (f x) = a (f y) at he
    rcases lt_trichotomy (f x) (f y) with l|l|l
    · have := out_strict hc (by omega) l he; omega
    · rw [l] at f1; omega
    · have := out_strict hc (by omega) l he.symm; omega
  unfold T at le
  rw [Nat.card_Ico] at le
  omega

lemma three_cost (hr : ∀ d, 3 ≤ d → d ≤ 4 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = 5}.Finite) :
    ∀ᶠ B in atTop, ∀ n m, c n 4 ≤ c n 3 →
      (∀ i < n, a i < B*B*B ∧ a i ≤ c m 3 * c m 3) →
        c n 3 ≤ B + 1 + (c n 3 + 5)/2 + 1 + c (m+1) 4 := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (prime_lists hc (by decide : 2 ≤ 3) hr hf)
  obtain ⟨b',hb'⟩ := eventually_atTop.1 (bad5 hc hr hf)
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop b',
    eventually_ge_atTop 5] with B hB hB' h5 n m hnm hh
  let P := (range ((c n 3 + 5)/2 + 1)).image (fun x => 2*x+1)
  let F := (range (m+1)).filter (fun j => a j = 4)
  have bound : c n 3 ≤ B + 1 + #(P ∪ F.image (fun j => a (j-1))) := by
    apply three_budget hc h5
    intro i hi hi' he hi3
    obtain ⟨hv,hp⟩ := fresh_three hc hi' he (by omega)
    by_cases h : Nat.Prime (a i)
    · apply mem_union_left
      obtain ⟨_,hg⟩ := hp _ h (dvd_refl _)
      have e : a ((i-1)+1) = a i := by rw [Nat.sub_add_cancel (by omega)]
      obtain ⟨hl,hu⟩ := (hb _ (by omega : b ≤ a i) h).2.2 (i-1) e
      have l := list_out hc hl (by omega) rfl
      rw [e] at l
      have hodd : a i % 2 = 1 := h.eq_two_or_odd.resolve_left (by omega)
      refine mem_image.mpr ⟨a i/2, mem_range.mpr ?_, by omega⟩
      have h3 := count_mono hc (by omega : i-1 ≤ n) 3
      have h4 := count_mono hc (by omega : i-1 ≤ n) 4
      rcases (show a (i-1) = 3 ∨ a (i-1) = 4 by omega) with hv|hv <;>
        rw [hv] at l <;> split at l <;> omega
    obtain ⟨p,q,hp',hq,hpq,hpm,eq⟩ := factor_low hv h
      (fun r hr hd => hi3.trans (hp r hr hd).2.le) (hh i hi).1 (hh i hi).2
    have ep := hp p hp' (eq.symm ▸ dvd_mul_right p q)
    have hbad := hb' (p*q)
      (by have := Nat.le_of_dvd (by omega : 0 < p*q) (dvd_mul_right p q); omega)
    have hc1 := (hb p (by omega) hp').1
    have hc2 := (hb q (by omega) hq).1
    have ex : ∃ k, a k = p*q ∧ a (k+1) = 4 ∧ c k p = 0 := by
      rcases hpq.eq_or_lt with heq|hlt
      · subst q
        exact square_four hc hr hp' (by omega) eq ep.1 hc1
          (fun j e => ⟨(hbad j e).1,(hbad j e).2.1⟩)
      exact distinct_four hc hr hf hp' hq (by omega) hlt eq ep.1 hc1 hc2
        (fun j e => ⟨(hbad j e).1,(hbad j e).2.1,(hbad j e).2.2.1,(hbad j e).2.2.2.1⟩)
    obtain ⟨k,ek,ek',hk⟩ := ex
    obtain ⟨u,hu,_,eu⟩ := list_hit hc (d:=3) le_rfl (by decide) (by omega : 5 ≤ p)
      (show p ≤ c m 3 + 1 by omega)
    have hk' : k < m := by
      by_contra! hle
      exact nvis hc hk (hu.trans_le hle) eu
    exact mem_union_right _ (mem_image.mpr
      ⟨k+1,mem_filter.mpr ⟨mem_range.mpr (by omega),ek'⟩,by simp [ek,eq]⟩)
  have hP : P.card ≤ (c n 3 + 5)/2 + 1 := card_image_le.trans (card_range _).le
  have hF : #(F.image (fun j => a (j-1))) ≤ c (m+1) 4 :=
    card_image_le.trans (hits hc _ _).symm.le
  have := card_union_le P (F.image (fun j => a (j-1)))
  omega

lemma records_forced (hr : ∀ d, 3 ≤ d → d ≤ 4 → {i : ℕ | a i = d}.Infinite)
    (hf : {i : ℕ | a i = 5}.Finite) :
    ∀ᶠ t : ℕ in atTop, ∃ n, c n 3 = 2^(1000*t) ∧ c n 4 ≤ c n 3 ∧
      ∃ i < n, 2^(2950*t) < a i := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (three_cost hc hr hf)
  filter_upwards [eventually_ge_atTop b, eventually_ge_atTop 8,
    fourth_scale hc hr hf 500 (by decide), fourth_scale hc hr hf 980 (by decide)]
    with t ht ht' h4 h4'
  have ex (r : ℕ) : ∃ n, c n 3 = r := by
    obtain ⟨i,hi⟩ := (high hc (hr 3 le_rfl (by decide)) (r+1)).exists
    obtain ⟨j,_,_,hj⟩ := visit hc (show r < c i 3 by omega)
    exact ⟨j,hj⟩
  obtain ⟨n,hn⟩ := ex (2^(1000*t))
  obtain ⟨m,hm⟩ := ex (2^(1960*t))
  have hy : c n 4 < 2^(506*t) := h4 n hn.le
  have hz : c m 4 < 2^(986*t) := h4' m hm.le
  have hy' : c n 4 ≤ c n 3 := hy.le.trans (hn.symm ▸
    (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 506*t ≤ 1000*t)))
  refine ⟨n,hn,hy',?_⟩
  by_contra! hsmall
  have hl := Nat.lt_two_pow_self (n:=999*t)
  have he := hb (2^(999*t)) (by omega) n m hy' (fun i hi => by
    rw [hm, ←pow_add, ←pow_add, ←pow_add]
    constructor
    · exact (hsmall i hi).trans_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
    · exact (hsmall i hi).trans (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
  have := scale_grow ht' (by decide : 999 < 1000)
  have := scale_grow ht' (by decide : 986 < 1000)
  rw [add_visit hc m] at he
  split at he <;> omega

end Counts

/-! ### Elementary bounds on exceptional sets

Write a positive label as a square times a squarefree integer. Both
exceptional sets, large squares and many distinct factors, can be estimated
uniformly on initial intervals. A variable moment will give an exponential
saving later. -/
section Typical

lemma push_sum {α β : Type} [DecidableEq β] {s : Finset α} {t : Finset β}
    (f : α → β) (g : β → ℕ) (u : α → ℕ)
    (h : ∀ a ∈ s, f a ∈ t) (hin : Set.InjOn f s) (he : ∀ a ∈ s, u a = g (f a)) :
    ∑ a ∈ s, u a ≤ ∑ b ∈ t, g b := by
  calc
    _ = ∑ a ∈ s, g (f a) := sum_congr rfl he
    _ = ∑ b ∈ s.image f, g b := (sum_image hin).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr h) (by intros;omega)

lemma omega_step {n : ℕ} (hn : 0 < n) (R : ℕ) :
    (R+1)^n.primeFactors.card ≤ ∑ d ∈ n.divisors, R^d.primeFactors.card := by
  have e : (R+1)^n.primeFactors.card =
      ∑ S ∈ n.primeFactors.powerset, R^S.card := by
    simpa [add_comm 1] using prod_one_add (f:=fun _ : ℕ => R) n.primeFactors
  rw [e]
  have sub (S : Finset ℕ) (hS : S ∈ n.primeFactors.powerset) :
      (∏ p ∈ S, p).primeFactors = S := by
    exact Nat.primeFactors_prod fun p hp =>
      (Nat.mem_primeFactors.mp (mem_powerset.mp hS hp)).1
  apply push_sum (fun S : Finset ℕ => ∏ p ∈ S, p) (fun d => R^d.primeFactors.card)
  · intro S hS
    exact Nat.mem_divisors.mpr
      ⟨(prod_dvd_prod_of_subset _ _ id (mem_powerset.mp hS)).trans
        (Nat.prod_primeFactors_dvd n),hn.ne'⟩
  · intro S hS T hT eq
    exact (sub S hS).symm.trans ((congrArg Nat.primeFactors eq).trans (sub T hT))
  · intro S hS
    rw [sub S hS]

lemma divisor_sum_interval (H : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Ioc 0 H, ∑ d ∈ x.divisors, f d ≤
    ∑ y ∈ Ioc 0 H, ∑ d ∈ Ioc 0 (H/y), f d := by
  rw [sum_sigma', sum_sigma']
  apply push_sum (fun x : Σ _ : ℕ, ℕ => (⟨x.1 / x.2, x.2⟩ : Σ _ : ℕ, ℕ))
    (fun z => f z.2)
  · rintro ⟨x,d⟩ h
    obtain ⟨hx,hd⟩ := mem_sigma.mp h
    obtain ⟨hpos,hx'⟩ := mem_Ioc.mp hx
    have ed : d ∣ x := Nat.dvd_of_mem_divisors hd
    have dp := Nat.pos_of_dvd_of_pos ed hpos
    have dex := Nat.le_of_dvd hpos ed
    have dy := Nat.div_pos dex dp
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨dy,(Nat.div_le_self _ _).trans hx'⟩,
      mem_Ioc.mpr ⟨dp,(Nat.le_div_iff_mul_le dy).mpr
        (by rw [Nat.mul_div_cancel' ed];exact hx')⟩⟩
  · rintro ⟨x,d⟩ hx ⟨y,e⟩ hy he
    have dx : d ∣ x := Nat.dvd_of_mem_divisors (mem_sigma.mp hx).2
    have ey : e ∣ y := Nat.dvd_of_mem_divisors (mem_sigma.mp hy).2
    have e' := congrArg (fun z : Σ _ : ℕ, ℕ => z.1*z.2) he
    have e'' := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) he
    dsimp at e' e''
    rw [Nat.div_mul_cancel dx,Nat.div_mul_cancel ey] at e'
    rw [e',e'']
  · intros; rfl

lemma dyadic_harmonic (H m : ℕ) :
    ∑ y ∈ Ioc 0 (2^m), H/y ≤ H*(m+1) := by
  induction m with
  | zero => simp [show Ioc (0:ℕ) 1 = {1} by decide]
  | succ m ih =>
    rw [pow_succ,←sum_Ioc_consecutive (fun y => H/y) (Nat.zero_le (2^m)) (by omega)]
    have hb : ∑ y ∈ Ioc (2^m) (2^m*2), H/y ≤ H := by
      calc
        _ ≤ ∑ _y ∈ Ioc (2^m) (2^m*2), H/2^m := by
          apply sum_le_sum
          intro y hy
          exact Nat.div_le_div_left (mem_Ioc.mp hy).1.le (by positivity)
        _ = 2^m*(H/2^m) := by rw [sum_const,Nat.card_Ioc,smul_eq_mul];congr 1;omega
        _ ≤ H := Nat.mul_div_le _ _
    rw [Nat.mul_succ H (m+1)]
    exact Nat.add_le_add ih hb

lemma omega_moment {H m : ℕ} (h : H ≤ 2^m) (R : ℕ) :
    ∑ v ∈ Ioc 0 H, R^v.primeFactors.card ≤ H*(m+1)^R := by
  induction R generalizing H with
  | zero =>
    calc
      _ ≤ ∑ _v ∈ Ioc 0 H, (1:ℕ) := by
        apply sum_le_sum;intro v _
        simpa only [one_pow] using Nat.pow_le_pow_left (by decide : 0 ≤ 1) v.primeFactors.card
      _ = _ := by simp
  | succ R ih =>
    calc
      _ ≤ ∑ v ∈ Ioc 0 H, ∑ d ∈ v.divisors, R^d.primeFactors.card := by
        exact sum_le_sum fun v hv => omega_step (mem_Ioc.mp hv).1 R
      _ ≤ ∑ y ∈ Ioc 0 H, ∑ d ∈ Ioc 0 (H/y), R^d.primeFactors.card :=
        divisor_sum_interval _ _
      _ ≤ ∑ y ∈ Ioc 0 H, H/y * (m+1)^R :=
        sum_le_sum fun _ _ => ih ((Nat.div_le_self _ _).trans h)
      _ ≤ ∑ y ∈ Ioc 0 (2^m), H/y * (m+1)^R :=
        sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right h) (by intros;omega)
      _ ≤ _ := by
        rw [←sum_mul,pow_succ',←mul_assoc]
        exact Nat.mul_le_mul_right _ (dyadic_harmonic H m)

lemma omega_tail {H m R : ℕ} (h : H ≤ 2^m) (hR : 0 < R) (k : ℕ) :
    #((Ioc 0 H).filter fun v => k ≤ v.primeFactors.card) * R^k ≤ H*(m+1)^R := by
  rw [← Nat.nsmul_eq_mul,← sum_const]
  calc
    _ ≤ ∑ v ∈ (Ioc 0 H).filter (fun v => k ≤ v.primeFactors.card), R^v.primeFactors.card :=
      sum_le_sum fun v hv => Nat.pow_le_pow_right hR (mem_filter.mp hv).2
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros;omega)).trans
      (omega_moment h R)

lemma square_slice {b B : ℕ} (hB : 0 < B) (hb : B ≤ b) (H : ℕ) :
    B * (H/(b+1)^2) + (B*H)/(b+1) ≤ (B*H)/b := by
  apply (Nat.le_div_iff_mul_le (by omega : 0 < b)).mpr
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b+1)
  have he := Nat.div_mul_le_self (B*H) (b+1)
  have hl := Nat.div_mul_le_self H ((b+1)^2)
  calc
    _ = B * ((H/(b+1)^2) * (b*(b+1))) + (B*H/(b+1)*(b+1))*b := by ring
    _ ≤ B * H + (B*H)*b := by
      exact Nat.add_le_add (Nat.mul_le_mul_left _
        ((Nat.mul_le_mul_left _ (show b*(b+1) ≤ (b+1)^2 by nlinarith)).trans hl))
        (Nat.mul_le_mul_right _ he)
    _ = _ := by ring

lemma square_series {B : ℕ} (hB : 0 < B) (H K : ℕ) :
    B * (∑ b ∈ Ioc B K, H / b^2) ≤ H := by
  rcases le_total K B with h|h
  · simp [Ioc_eq_empty_of_le h]
  suffices B * (∑ b ∈ Ioc B K, H/b^2) + B*H/K ≤ H by exact (Nat.le_add_right _ _).trans this
  induction K, h using Nat.le_induction with
  | base => simp [Nat.mul_div_cancel_left H hB]
  | succ b hb ih =>
    rw [sum_Ioc_succ_top hb, mul_add, add_assoc]
    exact (Nat.add_le_add_left (square_slice hB hb H) _).trans ih

/-- All but a controlled number of the labels have small square part
and few distinct prime factors. -/
lemma exceptional_set {B H m R k : ℕ} (hB : 0 < B) (h : H ≤ 2^m) (hR : 0 < R)
    (hcost : B * (m+1)^R ≤ R^k) :
    ∃ S : Finset ℕ, B * S.card ≤ 2 * H ∧
      ∀ v ∈ Ioc 0 H, v ∉ S → v.primeFactors.card < k ∧
        ∃ u w : ℕ, 0 < u ∧ u ≤ B ∧ 0 < w ∧ Squarefree w ∧ u^2*w = v := by
  let T := (Ioc 0 H).filter (fun v => k ≤ v.primeFactors.card)
  let U := (Ioc B H).biUnion (fun b => (Ioc 0 (H/b^2)).image (fun w => b^2*w))
  have ht : B * T.card ≤ H := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (m+1)^R by positivity)
    rw [mul_comm B, mul_assoc]
    exact (Nat.mul_le_mul_left _ hcost).trans (omega_tail h hR k)
  have hu : B * U.card ≤ H := by
    refine le_trans (Nat.mul_le_mul_left B ?_) (square_series hB H H)
    refine card_biUnion_le.trans (sum_le_sum ?_)
    intro b hb
    exact card_image_le.trans (by simp)
  refine ⟨T ∪ U, ?_, ?_⟩
  · have := Nat.mul_le_mul_left B (card_union_le T U)
    rw [mul_add] at this
    omega
  intro v hv hnu
  obtain ⟨hw,hu'⟩ := not_or.mp (mt mem_union.mpr hnu)
  obtain ⟨v0,vH⟩ := mem_Ioc.mp hv
  obtain ⟨w,u,wp,up,eq,sf⟩ := Nat.sq_mul_squarefree_of_pos v0
  refine ⟨lt_of_not_ge (fun he => hw (mem_filter.mpr ⟨hv,he⟩)),u,w,up,?_,wp,sf,eq⟩
  by_contra! hbig
  apply hu'
  have le : u ≤ H := le_trans (Nat.le_of_dvd v0
    (by rw [←eq,pow_two];exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _)) vH
  exact mem_biUnion.mpr ⟨u,mem_Ioc.mpr ⟨hbig,le⟩,mem_image.mpr
    ⟨w,mem_Ioc.mpr ⟨wp,(Nat.le_div_iff_mul_le (by positivity)).mpr
      (by rw [mul_comm,eq];exact vH)⟩,eq⟩⟩

-- The following three elementary estimates are reused from the H1 proof in
-- proofs/oeis-a384336.R1.H1.lean (LeftToSolve PR 195846).
open ArithmeticFunction
open scoped ArithmeticFunction.Omega

/-- Splitting off the smallest prime factor. -/
lemma minFac_split {v : ℕ} (hv : 2 ≤ v) :
    v = v.minFac * (v / v.minFac) ∧ (v.minFac).Prime ∧ 1 ≤ v / v.minFac ∧ v / v.minFac < v ∧
      Ω v = Ω (v / v.minFac) + 1 := by
  have hp : (v.minFac).Prime := Nat.minFac_prime (by omega)
  have hdv := Nat.minFac_dvd v
  have heq : v = v.minFac * (v / v.minFac) := (Nat.mul_div_cancel' hdv).symm
  have hy : 1 ≤ v / v.minFac := Nat.div_pos (Nat.minFac_le (by omega)) hp.pos
  refine ⟨heq, hp, hy, Nat.div_lt_self (by omega) hp.one_lt, ?_⟩
  conv_lhs => rw [heq]
  rw [cardFactors_mul hp.ne_zero (by omega), cardFactors_eq_one_iff_prime.mpr hp]
  ring

lemma two_pow_cardFactors_le {v : ℕ} (hv : v ≠ 0) : 2 ^ Ω v ≤ v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | h2
  · simp
  · obtain ⟨heq, hp, hy, hlt, hΩ⟩ := minFac_split h2
    have := ih _ hlt (by omega)
    rw [hΩ, pow_succ]
    calc 2 ^ Ω (v / v.minFac) * 2 ≤ (v / v.minFac) * v.minFac :=
          Nat.mul_le_mul this hp.two_le
      _ = v := by rw [mul_comm]; exact heq.symm

lemma cardFactors_le_log {v : ℕ} (hv : v ≠ 0) : Ω v ≤ Nat.log 2 v :=
  Nat.le_log_of_pow_le (by norm_num) (two_pow_cardFactors_le hv)

lemma succ_pow_le {k : ℕ} (hk : 1 ≤ k) (a : ℕ) : (a + 1) ^ k ≤ k ^ k * 2 ^ a := by
  set q := a / k
  have hq : k * q ≤ a := Nat.mul_div_le a k
  have ha : a + 1 ≤ k * (q + 1) := Nat.lt_mul_div_succ a (show 0 < k by omega)
  have hq2 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
  calc (a + 1) ^ k ≤ (k * (q + 1)) ^ k := Nat.pow_le_pow_left ha k
    _ = k ^ k * (q + 1) ^ k := by rw [mul_pow]
    _ ≤ k ^ k * (2 ^ q) ^ k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq2 k)
    _ = k ^ k * 2 ^ (k * q) := by rw [← pow_mul, mul_comm q k]
    _ ≤ k ^ k * 2 ^ a := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hq)

lemma card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ ((m.primeFactors.filter (· < 2 ^ k)).card) * m := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => simp only [Nat.divisors_zero, card_empty, mul_zero]; exact (Nat.zero_pow (by omega)).le
  | one => simp
  | prime_pow p n hp hn =>
    have hpn : (p ^ n).divisors.card = n + 1 := by
      rw [Nat.divisors_prime_pow hp]; simp
    rw [hpn, Nat.primeFactors_prime_pow (by omega) hp]
    by_cases hsmall : p < 2 ^ k
    · rw [filter_singleton, if_pos hsmall, card_singleton, pow_one]
      calc (n + 1) ^ k ≤ k ^ k * 2 ^ n := succ_pow_le hk n
        _ ≤ k ^ k * p ^ n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp.two_le n)
    · rw [filter_singleton, if_neg hsmall, card_empty, pow_zero, one_mul]
      push Not at hsmall
      calc (n + 1) ^ k ≤ (2 ^ n) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self k
        _ = (2 ^ k) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ p ^ n := Nat.pow_le_pow_left hsmall n
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab, mul_pow, Nat.Coprime.primeFactors_mul hab,
      filter_union, card_union_of_disjoint (disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add]
    calc a.divisors.card ^ k * b.divisors.card ^ k
        ≤ ((k ^ k) ^ (a.primeFactors.filter (· < 2 ^ k)).card * a) *
          ((k ^ k) ^ (b.primeFactors.filter (· < 2 ^ k)).card * b) := Nat.mul_le_mul iha ihb
      _ = _ := by ring

lemma card_divisors_pow_le' {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    m.divisors.card ^ k ≤ (k ^ k) ^ (2 ^ k) * m := by
  refine (card_divisors_pow_le hk m).trans (Nat.mul_le_mul_right _ ?_)
  apply Nat.pow_le_pow_right (pow_pos (by omega) k)
  calc (m.primeFactors.filter (· < 2 ^ k)).card ≤ (range (2 ^ k)).card := by
        apply card_le_card; intro p hp; simp only [mem_filter, mem_range] at hp ⊢; exact hp.2
    _ = 2 ^ k := card_range _

/-- Existential form (keeps the huge constant hidden). -/
lemma exists_card_divisors_pow_le {k : ℕ} (hk : 1 ≤ k) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ m : ℕ, m.divisors.card ^ k ≤ C * m :=
  ⟨(k ^ k) ^ (2 ^ k), Nat.one_le_pow _ _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega))),
    fun m => card_divisors_pow_le' hk m⟩

/-- Polynomial versus exponential: for all `c C`, eventually `c (ℓ+1)^C + c ≤ 2^ℓ`. -/
lemma eventually_mul_poly_le_two_pow (c C : ℕ) : ∃ L0, ∀ ℓ ≥ L0, c * (ℓ + 1) ^ C + c ≤ 2 ^ ℓ := by
  have ht : Tendsto (fun n : ℕ => ((n : ℝ)) ^ C / (2 : ℝ) ^ n) atTop (nhds 0) :=
    tendsto_pow_const_div_const_pow_of_one_lt C (by norm_num : (1 : ℝ) < 2)
  have ht1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ C / (2 : ℝ) ^ (n + 1)) atTop (nhds 0) :=
    ht.comp (tendsto_add_atTop_nat 1)
  have hcpos : (0 : ℝ) < 1 / (4 * ((c : ℝ) + 1)) := by positivity
  obtain ⟨L1, hL1⟩ := eventually_atTop.mp (ht1.eventually (gt_mem_nhds hcpos))
  refine ⟨max L1 (2 * c + 2), fun ℓ hℓ => ?_⟩
  have h1 := hL1 ℓ (le_trans (le_max_left _ _) hℓ)
  have hℓc : 2 * c + 2 ≤ ℓ := le_trans (le_max_right _ _) hℓ
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (ℓ + 1) := by positivity
  rw [div_lt_iff₀ hpos] at h1
  -- c (ℓ+1)^C ≤ 2^ℓ / 2
  have hA : (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ ℓ / 2 := by
    have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
    have : ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1)) := by
      rw [pow_succ] at h1
      have e : 1 / (4 * ((c : ℝ) + 1)) * ((2 : ℝ) ^ ℓ * 2) = (2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1)) := by
        field_simp; ring
      linarith
    calc (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C ≤ (c : ℝ) * ((2 : ℝ) ^ ℓ / (2 * ((c : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left this hc0
      _ ≤ (2 : ℝ) ^ ℓ / 2 := by
          rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
          have : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ := by positivity
          nlinarith
  -- c ≤ 2^ℓ / 2
  have hB : (c : ℝ) ≤ (2 : ℝ) ^ ℓ / 2 := by
    have h2 : 2 * c + 2 ≤ 2 ^ ℓ := le_trans hℓc (Nat.lt_two_pow_self).le
    have : ((2 * c + 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ℓ := by exact_mod_cast h2
    push_cast at this; linarith
  have : (c : ℝ) * ((ℓ + 1 : ℕ) : ℝ) ^ C + c ≤ (2 : ℝ) ^ ℓ := by linarith
  exact_mod_cast this

lemma omega_prod {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) :
    Ω (∏ p ∈ S, p) = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hp' := h _ (mem_insert_self _ _)
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => h q (mem_insert_of_mem hq)
    have hs : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS q hq).pos
    rw [prod_insert hp,card_insert_of_notMem hp,cardFactors_mul hp'.ne_zero hs.ne',
      cardFactors_eq_one_iff_prime.mpr hp',ih hS,add_comm]

lemma omega_squarefree {v : ℕ} (h : Squarefree v) : Ω v = v.primeFactors.card := by
  simpa only [Nat.prod_primeFactors_of_squarefree h] using
    omega_prod (S:=v.primeFactors) (fun _ hp => (Nat.mem_primeFactors.mp hp).1)

lemma typical_small {H j m : ℕ} (hj : 10 ≤ j)
    (hh : H ≤ 2^m) (hm : m+1 ≤ 2^(2*j+2)) :
    ∃ S : Finset ℕ, 500 * S.card ≤ H ∧
      ∀ v ∈ Ioc 0 H, v ∉ S → Ω v ≤ 12*j := by
  have hc : 1000 * (m+1)^2 ≤ 2^(10*j) := by
    calc
      _ ≤ 2^10 * (2^(2*j+2))^2 := Nat.mul_le_mul (by decide) (Nat.pow_le_pow_left hm _)
      _ ≤ _ := by rw [←pow_mul,←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨S,hS,he⟩ := exceptional_set (by decide : 0 < 1000) hh (by decide : 0 < 2) hc
  refine ⟨S,by omega,?_⟩
  intro v hv hn
  obtain ⟨ha,u,w,up,ub,wp,hsf,e⟩ := he v hv hn
  have hl : Ω u ≤ 10 :=
    (cardFactors_le_log up.ne').trans ((Nat.log_mono_right
      (show u ≤ (2:ℕ)^10 by omega)).trans (Nat.log_pow (by decide : 1 < 2) _).le)
  have hc : w.primeFactors.card ≤ v.primeFactors.card :=
    card_le_card (Nat.primeFactors_mono (e ▸ dvd_mul_left _ _) (mem_Ioc.mp hv).1.ne')
  rw [← e,pow_two,cardFactors_mul (by positivity) wp.ne',
    cardFactors_mul up.ne' up.ne',omega_squarefree hsf]
  omega

end Typical

open ArithmeticFunction
open scoped ArithmeticFunction.Omega

-- Also from the H1 proof, elementary facts about Ω.
lemma cardFactors_lt_of_dvd {d w : ℕ} (hw : w ≠ 0) (hd : d ∣ w) (hne : d ≠ w) : Ω d < Ω w := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hw
  have he0 : e ≠ 0 := by rintro rfl; simp at hw
  have he1 : e ≠ 1 := by rintro rfl; simp at hne
  rw [cardFactors_mul hd0 he0]
  have : 0 < Ω e := cardFactors_pos_iff_one_lt.mpr (by omega)
  omega
lemma card_divisors_le_two_pow_cardFactors {v : ℕ} (hv : v ≠ 0) : v.divisors.card ≤ 2 ^ Ω v := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  rcases (show v = 1 ∨ 2 ≤ v by omega) with rfl | h2
  · simp
  · obtain ⟨heq, hp, hy, hlt, hΩ⟩ := minFac_split h2
    set p := v.minFac
    set y := v / p
    have hsub : v.divisors ⊆ y.divisors ∪ y.divisors.image (p * ·) := by
      intro d hd
      have hdv := Nat.dvd_of_mem_divisors hd
      rw [Finset.mem_union, Finset.mem_image]
      by_cases hpd : p ∣ d
      · right
        obtain ⟨e, rfl⟩ := hpd
        refine ⟨e, Nat.mem_divisors.mpr ⟨?_, by omega⟩, rfl⟩
        rw [heq] at hdv
        exact Nat.dvd_of_mul_dvd_mul_left hp.pos hdv
      · left
        refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
        have hcop : Nat.Coprime d p :=
          (Nat.coprime_comm.mp ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd))
        rw [heq] at hdv
        exact hcop.dvd_of_dvd_mul_left hdv
    have h1 := Finset.card_le_card hsub
    have h2' := Finset.card_union_le y.divisors (y.divisors.image (p * ·))
    have h3 : (y.divisors.image (p * ·)).card ≤ y.divisors.card := Finset.card_image_le
    have h4 := ih y hlt (by omega)
    rw [hΩ, pow_succ]
    omega

lemma cheb_inverse {D m : ℕ} (h : D ≤ 2^(2*m+4)) :
    D ≤ 12*(m+1)*(D.primeCounting+2) := by
  by_cases hd : D ≤ 1
  · nlinarith
  let k := Nat.log 2 D
  have hk : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by simp;omega)
  have he : 2^k ≤ D := Nat.pow_log_le_self _ (by omega)
  have hu : D < 2^k*2 := by rw [←pow_succ];exact Nat.lt_pow_succ_log_self (by decide) _
  have hm : k ≤ 2*m+4 := (Nat.log_mono_right h).trans (Nat.log_pow (by decide : 1 < 2) _).le
  have budget : 2^k < (D.primeCounting+1)*k+(k+1) := by
    by_contra! hle
    have := (cheb_power (by omega : 0 < k) hle).trans (Nat.monotone_primeCounting he)
    omega
  nlinarith [Nat.mul_le_mul_left (D.primeCounting+1) hm]

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma at_most_three {v : ℕ} (hv : 0 < v) (hv' : v ≤ 2) (n : ℕ) : c n v ≤ 3 := by
  have h := count_mono hc (le_max_left n 5) v
  rcases (show v = 1 ∨ v = 2 by omega) with rfl|rfl
  · rw [ones hc (i:=max n 5) (by omega)] at h; exact h
  · rw [twos hc (i:=max n 5) (by omega)] at h;omega

lemma output_set {M v n : ℕ} (hv : 2 < v) (hM : ∀ i < n, a i ≤ M) :
    ∃ S : Finset ℕ, c n v ≤ S.card+1 ∧
      S ⊆ Ioc 0 (min M (∑ d ∈ v.divisors, c n d)) ∧ ∀ x ∈ S, ∃ i < n, a i = x := by
  let T := (range (n-1)).filter (fun i => a i = v)
  let S := T.image (fun i => a (i+1))
  have hs : S.card = c (n-1) v := by
    rw [hits hc]
    apply card_image_of_injOn
    intro i hi j hj he
    have e := (mem_filter.mp hi).2
    have f := (mem_filter.mp hj).2
    rcases lt_trichotomy i j with ht|ht|ht
    · exact False.elim ((out_strict hc (by have := later_index hv e; omega) ht
        (e.trans f.symm)).ne he)
    · exact ht
    · exact False.elim ((out_strict hc (by have := later_index hv f; omega) ht
        (f.trans e.symm)).ne he.symm)
  refine ⟨S,?_,?_,?_⟩
  · have := count_mono hc (by omega : n ≤ n-1+1) v
    rw [add_visit hc] at this
    split at this <;> omega
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    refine mem_Ioc.mpr ⟨pos_a _,le_min (hM _ (by omega)) ?_⟩
    rw [outcome hc (by have := later_index hv e;omega : 0 < i) e]
    exact sum_le_sum fun d _ => count_mono hc (by omega : i ≤ n) d
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have := mem_range.mp (mem_filter.mp hi).1
    exact ⟨i+1,by omega,rfl⟩

lemma basic_bound {M n v : ℕ} (hM : ∀ i < n, a i ≤ M) (hv : 0 < v) :
    c n v ≤ M+3 := by
  by_cases h : v ≤ 2
  · have := at_most_three hc hv h n;omega
  obtain ⟨S,hS,he,_⟩ := output_set hc (show 2 < v by omega) hM
  have := card_le_card he
  rw [Nat.card_Ioc] at this
  omega

lemma crude_total {M m v n : ℕ} (hM : ∀ i < n, a i ≤ M) (h : M ≤ 2^m) (hv : v ≤ M) :
    ∑ d ∈ v.divisors, c n d ≤ 2^(2*m+4) := by
  have hc' : v.divisors.card ≤ M := by
    have hs : v.divisors ⊆ Ioc 0 M := fun d hd =>
      mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,(Nat.le_of_dvd
        (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.dvd_of_mem_divisors hd)).trans hv⟩
    simpa using card_le_card hs
  calc
    _ ≤ ∑ _d ∈ v.divisors, (M+3) :=
      sum_le_sum fun d hd => basic_bound hc hM (Nat.pos_of_mem_divisors hd)
    _ = v.divisors.card * (M+3) := by rw [sum_const,smul_eq_mul]
    _ ≤ 2^m * (2^m*2^4) := Nat.mul_le_mul (hc'.trans h) (by have := Nat.one_le_two_pow (n:=m);omega)
    _ = _ := by rw [←pow_add,←pow_add];congr 1;omega

lemma coarse_step {M m n b j : ℕ} (hj : 10 ≤ j)
    (hM : ∀ i < n, a i ≤ M) (h : M ≤ 2^m) (hm : m+1 ≤ 2^(2*j+2))
    (hb : b+2 ≤ 2^j)
    (hp : ∀ v, 4 < v → ∀ i, a i = v → Nat.Prime (a (i+1)) → a (i+1) < b)
    {Y v : ℕ} (hy : 0 < Y) (hv : 0 < v) (hv' : v ≤ M)
    (h3 : v = 3 → c n 3 ≤ Y) (h4 : v = 4 → c n 4 ≤ Y) :
    ∑ d ∈ v.divisors, c n d ≤ 2^(4*j) * (Y + ∑ d ∈ v.divisors.erase v, c n d) := by
  let W := ∑ d ∈ v.divisors.erase v, c n d
  let D := ∑ d ∈ v.divisors, c n d
  have es : D = c n v + W := (add_sum_erase _ _ (Nat.mem_divisors_self v hv.ne')).symm
  change D ≤ 2^(4*j)*(Y+W)
  by_cases hv4 : v ≤ 4
  · have hsmall : c n v ≤ 3*Y := by
      by_cases h2 : v ≤ 2
      · have := at_most_three hc hv h2 n;omega
      rcases (show v = 3 ∨ v = 4 by omega) with rfl|rfl
      · have := h3 rfl;omega
      · have := h4 rfl;omega
    have hpow := Nat.lt_two_pow_self (n:=4*j)
    exact le_trans (show D ≤ 3 * (Y+W) by omega)
      (Nat.mul_le_mul_right _ (by omega))
  have hg : D.primeCounting + c n v ≤ D + b :=
    missing_primes hc (by omega : 2 < v) (hp v (by omega))
  have hpi : D.primeCounting + 2 ≤ (b+2) * (Y+W) := by nlinarith
  have hL : 12 * (m+1) * (b+2) ≤ 2^(4*j) := by
    calc
      _ ≤ 2^4 * 2^(2*j+2) * 2^j := Nat.mul_le_mul (Nat.mul_le_mul (by decide) hm) hb
      _ ≤ _ := by rw [←pow_add,←pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  exact (cheb_inverse (crude_total hc hM h hv')).trans
    ((Nat.mul_le_mul_left _ hpi).trans (by rw [←mul_assoc];exact Nat.mul_le_mul_right _ hL))

lemma coarse_iter {M m n b j : ℕ} (hj : 10 ≤ j)
    (hM : ∀ i < n, a i ≤ M) (h : M ≤ 2^m) (hm : m+1 ≤ 2^(2*j+2))
    (hb : b+2 ≤ 2^j)
    (hp : ∀ v, 4 < v → ∀ i, a i = v → Nat.Prime (a (i+1)) → a (i+1) < b)
    {Y v K : ℕ} (hy : 0 < Y) (hv : 0 < v) (hv' : v ≤ M)
    (h3 : 3 ∣ v → c n 3 ≤ Y) (h4 : 4 ∣ v → c n 4 ≤ Y) (hk : Ω v ≤ K) :
    ∑ d ∈ v.divisors, c n d ≤ Y * 2^((4*j+K+1)*(K+1)) := by
  suffices hi : ∀ r w, 0 < w → w ∣ v → Ω w < r →
      ∑ d ∈ w.divisors, c n d ≤ Y * 2^((4*j+K+1)*r) from
    hi _ v hv (dvd_refl v) (by omega)
  intro r
  induction r with
  | zero => intros;omega
  | succ r ih =>
    intro w hw hd hw'
    have hω : Ω w ≤ K := by
      by_cases e : w = v
      · rwa [e]
      have := cardFactors_lt_of_dvd hv.ne' hd e
      omega
    let W := w.divisors.erase w
    let L := Y * 2^((4*j+K+1)*r)
    have hL : Y ≤ L := Nat.le_mul_of_pos_right _ (by positivity)
    have hc' : W.card ≤ 2^K :=
      (card_le_card (erase_subset _ _)).trans ((card_divisors_le_two_pow_cardFactors hw.ne').trans
        (Nat.pow_le_pow_right (by decide) hω))
    have bound : ∑ d ∈ W, c n d ≤ 2^K * L := by
      calc
        _ ≤ ∑ _d ∈ W, L := by
          apply sum_le_sum
          intro d hd'
          obtain ⟨ene,ed⟩ := mem_erase.mp hd'
          have hp' := Nat.pos_of_mem_divisors ed
          have hdw := Nat.dvd_of_mem_divisors ed
          have := cardFactors_lt_of_dvd hw.ne' hdw ene
          exact (single_le_sum (f:=c n) (fun _ _ => Nat.zero_le _)
            (Nat.mem_divisors_self d hp'.ne')).trans (ih d hp' (hdw.trans hd) (by omega))
        _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ hc'
    have hsum : Y + ∑ d ∈ W, c n d ≤ 2^(K+1)*L := by
      rw [pow_succ]
      have hl := Nat.le_mul_of_pos_left L (show 0 < 2^K by positivity)
      nlinarith
    have hu := coarse_step hc hj hM h hm hb hp hy hw ((Nat.le_of_dvd hv hd).trans hv')
      (fun he => h3 (he ▸ hd)) (fun he => h4 (he ▸ hd))
    refine hu.trans ((Nat.mul_le_mul_left _ hsum).trans ?_)
    unfold L
    rw [Nat.mul_succ (4*j+K+1),pow_add _ _ (4*j+K+1),
      show 4*j+K+1 = 4*j+(K+1) by omega, pow_add _ (4*j)]
    exact le_of_eq (by ring)

lemma few_small {M m n b j d X : ℕ} (hj : 10 ≤ j)
    (hM : ∀ i < n, a i ≤ M) (h : M ≤ 2^m) (hm : m+1 ≤ 2^(2*j+2))
    (hb : b+2 ≤ 2^j)
    (hp : ∀ v, 4 < v → ∀ i, a i = v → Nat.Prime (a (i+1)) → a (i+1) < b)
    (hd : 200000*(j+1)^4 ≤ d)
    (hx : 0 < X) (h3 : c n 3 ≤ X) (h4 : c n 4 ≤ X) (S : Finset ℕ)
    (hs : ∀ v ∈ S, ∃ i < n, a i = v)
    (he : ∀ v ∈ S, 2 < v ∧ ¬3 ∣ v ∧ ¬4 ∣ v ∧ Ω v ≤ 12*j) :
    S.card ≤ X * 2^d + 1 := by
  let K := 300*j^2
  have hk : (4*j+12*j+1)*(12*j+1) ≤ K := by unfold K; nlinarith
  have hd' : K + (4*j+K+1)*(K+1) ≤ d := by
    refine le_trans ?_ hd
    unfold K
    nlinarith [Nat.zero_le (j^3), Nat.zero_le (j^4)]
  have out : S.card ≤ ∑ y ∈ Ioc 0 (2^K), c (n+1) y := by
    apply through hc
    intro v hv
    obtain ⟨i,hi,ev⟩ := hs v hv
    obtain ⟨hv',e3,e4,hk'⟩ := he v hv
    have hu := coarse_iter hc hj hM h hm hb hp (by decide : 0 < 1)
      (by omega : 0 < v) (ev ▸ hM i hi) (fun hd => (e3 hd).elim) (fun hd => (e4 hd).elim) hk'
    rw [one_mul] at hu
    refine ⟨i,hi,ev,mem_Ioc.mpr ⟨pos_a _,?_⟩⟩
    rw [outcome hc (by have := later_index hv' ev; omega : 0 < i) ev]
    exact (sum_le_sum fun u _ => count_mono hc hi.le u).trans
      (hu.trans (Nat.pow_le_pow_right (by decide) hk))
  have small : ∑ y ∈ Ioc 0 (2^K), c n y ≤ X * 2^d := by
    calc
      _ ≤ ∑ _y ∈ Ioc 0 (2^K), X * 2^((4*j+K+1)*(K+1)) := by
        apply sum_le_sum
        intro y hy
        obtain ⟨yp,yu⟩ := mem_Ioc.mp hy
        by_cases hc' : c n y = 0
        · omega
        obtain ⟨i,hi,ei⟩ := (count_pos hc).mp (Nat.pos_of_ne_zero hc')
        have hy' : Ω y ≤ K := (cardFactors_le_log yp.ne').trans
          ((Nat.log_mono_right yu).trans (Nat.log_pow (by decide : 1 < 2) K).le)
        have hu := coarse_iter hc hj hM h hm hb hp hx yp (ei ▸ hM i hi)
          (fun _ => h3) (fun _ => h4) hy'
        exact (single_le_sum (f:=c n) (fun _ _ => Nat.zero_le _)
          (Nat.mem_divisors_self y yp.ne')).trans hu
      _ ≤ _ := by
        rw [sum_const,Nat.card_Ioc,Nat.sub_zero,smul_eq_mul,mul_left_comm,←pow_add]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hd')
  exact out.trans ((sum_next_le hc _ _).trans (Nat.add_le_add_right small 1))

end Counts

lemma half_cover (H : ℕ) :
    2 * #((Ioc 0 H).filter (fun x => 3 ∣ x ∨ 4 ∣ x)) ≤ H + 2 := by
  let T (k : ℕ) := (range H).filter (fun i => k ∣ i+1)
  have he : T 3 ∩ T 4 = T 12 := by
    ext x; simp [T];omega
  have hc : #((Ioc 0 H).filter (fun x => 3 ∣ x ∨ 4 ∣ x)) ≤ #(T 3 ∪ T 4) := by
    apply card_le_card_of_injOn (fun x => x-1)
    · intro x hx
      simp only [mem_coe,mem_filter,mem_Ioc] at hx
      simp only [mem_coe,mem_union,T,mem_filter,mem_range]
      omega
    · intro x hx y hy he
      simp only [mem_coe,mem_filter,mem_Ioc] at hx hy
      change x-1 = y-1 at he
      omega
  have hu := card_union_add_card_inter (T 3) (T 4)
  rw [he,show #(T 12) = H / 12 from Nat.card_multiples H 12,
      show #(T 3) = H / 3 from Nat.card_multiples H 3,
      show #(T 4) = H / 4 from Nat.card_multiples H 4] at hu
  omega

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma contraction {M m n b j d X : ℕ} (hj : 10 ≤ j)
    (hM : ∀ i < n, a i ≤ M) (h : M ≤ 2^m) (hm : m+1 ≤ 2^(2*j+2))
    (hb : b+2 ≤ 2^j)
    (hp : ∀ v, 4 < v → ∀ i, a i = v → Nat.Prime (a (i+1)) → a (i+1) < b)
    (hd : 200000*(j+1)^4 ≤ d)
    (hx : 0 < X) (h3 : c n 3 ≤ X) (h4 : c n 4 ≤ X) (v : ℕ) (hv : 0 < v) :
    100 * c n v ≤ 2000 * (X*2^d) + 102 * ∑ u ∈ v.divisors.erase v, c n u := by
  have hx' : 0 < X*2^d := by positivity
  by_cases hv' : v ≤ 2
  · have := at_most_three hc hv hv' n;omega
  let D := ∑ u ∈ v.divisors, c n u
  let H := min M D
  obtain ⟨S,hS,hs,hs'⟩ := output_set hc (show 2 < v by omega) hM
  have hH : H ≤ M := min_le_left _ _
  have hD : H ≤ D := min_le_right _ _
  obtain ⟨B,hB,he⟩ := typical_small hj (hH.trans h) hm
  let T := (Ioc 0 H).filter (fun x => 3 ∣ x ∨ 4 ∣ x)
  let F := S \ (T ∪ B ∪ Ioc 0 2)
  have hF : F.card ≤ X * 2^d + 1 := by
    apply few_small hc hj hM h hm hb hp hd hx h3 h4 F
    · exact fun _ hx => hs' _ (mem_sdiff.mp hx).1
    intro x hfx
    obtain ⟨hsx,hout⟩ := mem_sdiff.mp hfx
    have hh : x ∈ Ioc 0 H := hs hsx
    simp only [mem_union,mem_filter,T,hh,true_and,not_or] at hout
    exact ⟨by have := (mem_Ioc.mp hh).1; have := hout.2; simp only [mem_Ioc] at this;omega,
      hout.1.1.1,hout.1.1.2,he _ hh hout.1.2⟩
  have hc' : S.card ≤ T.card + B.card + 2 + F.card := by
    have hsub : S ⊆ T ∪ B ∪ Ioc 0 2 ∪ F := by
      intro x hx
      by_cases ex : x ∈ T ∪ B ∪ Ioc 0 2
      · exact mem_union_left _ ex
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,ex⟩)
    have h1 := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le (T ∪ B) (Ioc 0 2)
    rw [Nat.card_Ioc] at h2
    have := card_union_le T B
    omega
  have : 2 * T.card ≤ H + 2 := half_cover H
  have es : D = c n v + ∑ u ∈ v.divisors.erase v, c n u :=
    (add_sum_erase _ _ (Nat.mem_divisors_self v hv.ne')).symm
  omega

end Counts

/-! ### A power strictly below two

The contraction is strong enough for a power 1.9 in the unrestricted part
of the label. Each additional prime factor can instead be charged a
logarithmic cost. -/
section Weights

lemma tenth_root_two : (2:ℝ)^(1/10:ℝ) ≤ 11/10 := by
  by_contra! h
  have he := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 11/10) (by decide : (10:ℕ) ≠ 0)
  rw [←Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)] at he
  norm_num at he

lemma series_weight {b : ℕ} (hb : 2 ≤ b) :
    ∑ i ∈ Ico 2 (b+1), (i:ℝ)^(-(19/10):ℝ) ≤ 9/10 := by
  have anti : AntitoneOn (fun x : ℝ => x ^ (-(19/10):ℝ)) (Set.Icc (↑(2:ℕ)) (b:ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (by have := hx.1; norm_num at this;linarith) hxy
      (by norm_num)
  have he := anti.sum_le_integral_Ico hb
  change ∑ i ∈ Ico 2 b, ((↑(i+1 : ℕ):ℝ)^(-(19/10):ℝ)) ≤ _ at he
  rw [sum_Ico_add' (fun i : ℕ => (i:ℝ)^(-(19/10):ℝ)) 2 b 1] at he
  have hu : (↑(2:ℕ):ℝ) ≤ b := by exact_mod_cast hb
  rw [integral_rpow (Or.inr ⟨by norm_num,by rw [Set.uIcc_of_le hu];norm_num⟩),
    show (↑(2:ℕ):ℝ) = 2 by norm_num] at he
  rw [←add_sum_erase _ _
    (show (2:ℕ) ∈ Ico 2 (b+1) by simp;omega)]
  have hs : (Ico 2 (b+1)).erase 2 = Ico (2+1) (b+1) := by
    ext x; simp;omega
  rw [hs,show (↑(2:ℕ):ℝ) = 2 by norm_num]
  have h1 : (2:ℝ)^(-(19/10):ℝ) ≤ 11/40 := by
    rw [show (-(19/10):ℝ) = 1/10 + (-1) + (-1) by norm_num,
      Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_neg_one]
    linarith [tenth_root_two]
  have h2 : (2:ℝ)^(-(19/10)+1:ℝ) ≤ 11/20 := by
    rw [show (-(19/10)+1:ℝ) = 1/10 + (-1) by norm_num,
      Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_neg_one]
    linarith [tenth_root_two]
  have hp := Real.rpow_nonneg (Nat.cast_nonneg (α:=ℝ) b) (-(19/10)+1)
  rw [le_div_iff_of_neg (by norm_num : -(19/10)+1 < (0:ℝ))] at he
  linarith

lemma divisor_weight {z : ℕ} (hz : 0 < z) :
    ∑ d ∈ z.divisors.erase z, (d:ℝ)^(19/10:ℝ) ≤ (z:ℝ)^(19/10:ℝ) * (9/10) := by
  let S := z.divisors.erase z
  have ed (d : ℕ) (hd : d ∈ S) : d * (z/d) = z :=
    Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (mem_erase.mp hd).2)
  have pd (d : ℕ) (hd : d ∈ S) : 1 < z/d := by
    have := ed d hd
    by_contra! h
    rcases (show z/d = 0 ∨ z/d = 1 by have := Nat.zero_le (z/d);omega) with he|he
    · rw [he,mul_zero] at this;omega
    · rw [he,mul_one] at this;exact (mem_erase.mp hd).1 this
  have hin : Set.InjOn (fun d => z/d) S := by
    intro x hx y hy he
    change z/x = z/y at he
    have e := ed x hx
    rw [he] at e
    exact Nat.eq_of_mul_eq_mul_right (by have := pd y hy;omega) (e.trans (ed y hy).symm)
  have sub : S.image (fun d => z/d) ⊆ Ico 2 (z+2+1) := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    exact mem_Ico.mpr ⟨pd d hd,by have := Nat.div_le_self z d;omega⟩
  calc
    _ = ∑ d ∈ S, (z:ℝ)^(19/10:ℝ) * ((↑(z/d:ℕ):ℝ)^(-(19/10):ℝ)) := by
      apply sum_congr rfl
      intro d hd
      have e : (d:ℝ)*(↑(z/d:ℕ):ℝ) = z := by exact_mod_cast ed d hd
      have h : 0 < (↑(z/d:ℕ):ℝ) := by exact_mod_cast (show 0 < z/d by have := pd d hd;omega)
      rw [Real.rpow_neg h.le]
      conv_rhs => lhs; lhs; rw [←e]
      rw [Real.mul_rpow (by positivity) h.le,mul_assoc,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos h _).ne',mul_one]
    _ = (z:ℝ)^(19/10:ℝ) *
        ∑ r ∈ S.image (fun d => z/d), (r:ℝ)^(-(19/10):ℝ) := by
      rw [←mul_sum,sum_image hin]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => Real.rpow_nonneg (by positivity) _)).trans
        (series_weight (show 2 ≤ z+2 by omega))) (by positivity)

lemma proper_split {z w : ℕ} (hz : 0 < z) (hw : 0 < w) (f : ℕ → ℕ) :
    ∑ d ∈ (z*w).divisors.erase (z*w), f d ≤
    (∑ e ∈ z.divisors.erase z, f (e*w)) +
    ∑ p ∈ w.primeFactors, ∑ e ∈ (z*(w/p)).divisors, f e := by
  let T := w.primeFactors.sigma (fun p => (z*(w/p)).divisors)
  let A := (z.divisors.erase z).image (fun x => x*w)
  let B := T.image (fun x => x.2)
  have sub : (z*w).divisors.erase (z*w) ⊆ A ∪ B := by
    intro d hd
    obtain ⟨he,hd'⟩ := mem_erase.mp hd
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd')
    by_cases h : y = w
    · subst y
      exact mem_union_left _ (mem_image.mpr
        ⟨x,mem_erase.mpr ⟨by intro h;subst x;contradiction,
          Nat.mem_divisors.mpr ⟨hx,hz.ne'⟩⟩,rfl⟩)
    obtain ⟨a,ha⟩ := hy
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by intro e;rw [e,mul_one] at ha;omega)
    have hpd : p*y ∣ w := ⟨k,by rw [ha,hk];ring⟩
    have hpp := (dvd_mul_right _ _).trans hpd
    have dy := (Nat.dvd_div_iff_mul_dvd hpp).mpr hpd
    have hpos := Nat.div_pos (Nat.le_of_dvd hw hpp) hp.pos
    exact mem_union_right _ (mem_image.mpr ⟨⟨p,x*y⟩,mem_sigma.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp,hpp,hw.ne'⟩,
      Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hx dy,(Nat.mul_pos hz hpos).ne'⟩⟩,rfl⟩)
  have hu : ∑ d ∈ A ∪ B, f d ≤ (∑ d ∈ A, f d) + ∑ d ∈ B, f d := by
    exact (Nat.le_add_right _ _).trans sum_union_inter.le
  rw [sum_sigma' (s:=w.primeFactors)]
  exact (sum_le_sum_of_subset_of_nonneg sub (by intros;omega)).trans (hu.trans
    (Nat.add_le_add (sum_image_le_of_nonneg (by intros;omega)) (sum_image_le_of_nonneg (by intros;omega))))

lemma omega_remove {w p : ℕ} (hw : 0 < w) (hp : p ∈ w.primeFactors) :
    0 < w/p ∧ w/p < w ∧ Ω (w/p) + 1 = Ω w := by
  obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
  have hw' := Nat.div_pos (Nat.le_of_dvd hw hd) hp.pos
  refine ⟨hw',Nat.div_lt_self hw hp.one_lt,?_⟩
  have := cardFactors_mul hw'.ne' hp.ne_zero
  rw [Nat.div_mul_cancel hd,cardFactors_eq_one_iff_prime.mpr hp] at this
  exact this.symm

lemma weighted_total {A B z w : ℕ} (f : ℕ → ℕ)
    (step : ∀ v, 0 < v → 100 * f v ≤ 2000*A + 102 * ∑ u ∈ v.divisors.erase v, f u)
    (hz : 0 < z) (hw : 0 < w) (hb : 0 < B) (hB : 100*Ω w ≤ B) :
    ((∑ u ∈ (z*w).divisors, f u : ℕ) : ℝ) ≤
      2000 * A * (B:ℝ)^(Ω w) * (z:ℝ)^(19/10:ℝ) := by
  suffices hi : ∀ n z w : ℕ, z*w = n → 0 < z → 0 < w → 100*Ω w ≤ B →
      (f n : ℝ) ≤ 1000 * A * (B:ℝ)^(Ω w) * (z:ℝ)^(19/10:ℝ) ∧
      ((∑ u ∈ n.divisors, f u : ℕ) : ℝ) ≤ 2000 * A * (B:ℝ)^(Ω w) * (z:ℝ)^(19/10:ℝ)
    from (hi _ _ _ rfl hz hw hB).2
  clear hz hw hB z w
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rintro z w rfl hz hw hB
  have hv := Nat.mul_pos hz hw
  let L : ℝ := A * (B:ℝ)^(Ω w) * (z:ℝ)^(19/10:ℝ)
  have hL : (A:ℝ) ≤ L := by
    have h1 := one_le_pow₀ (show (1:ℝ) ≤ B by exact_mod_cast hb) (n:=Ω w)
    have h2 := Real.one_le_rpow (show (1:ℝ) ≤ z by exact_mod_cast hz) (by norm_num : (0:ℝ) ≤ 19/10)
    exact (le_mul_of_one_le_right (by positivity) h1).trans
      (le_mul_of_one_le_right (by positivity) h2)
  have hsmall : ((∑ e ∈ z.divisors.erase z, f (e*w) : ℕ) : ℝ) ≤ 900*L := by
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ e ∈ z.divisors.erase z, 1000 * (A:ℝ) * (B:ℝ)^(Ω w) * (e:ℝ)^(19/10:ℝ) := by
        apply sum_le_sum
        intro e he
        obtain ⟨ne,ed⟩ := mem_erase.mp he
        have eu := lt_of_le_of_ne (Nat.le_of_dvd hz (Nat.dvd_of_mem_divisors ed)) ne
        exact (ih _ (Nat.mul_lt_mul_of_pos_right eu hw) e w rfl
          (Nat.pos_of_mem_divisors ed) hw hB).1
      _ ≤ _ := by
        rw [←mul_sum]
        apply le_trans (mul_le_mul_of_nonneg_left (divisor_weight hz) (by positivity))
        unfold L
        exact le_of_eq (by ring)
  have hlarge :
      ((∑ p ∈ w.primeFactors, ∑ e ∈ (z*(w/p)).divisors, f e : ℕ) : ℝ) ≤ 20*L := by
    have hcard : 100 * w.primeFactors.card ≤ B :=
      (Nat.mul_le_mul_left 100 (show w.primeFactors.card ≤ Ω w from
        List.toFinset_card_le w.primeFactorsList)).trans hB
    have hcard' : 100 * (w.primeFactors.card:ℝ) ≤ B := by exact_mod_cast hcard
    rw [Nat.cast_sum]
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < B by exact_mod_cast hb)
    rw [sum_mul]
    calc
      _ ≤ ∑ _p ∈ w.primeFactors, 2000 * L := by
        apply sum_le_sum
        intro p hp
        obtain ⟨hw',hlt,he⟩ := omega_remove hw hp
        have hrec := (ih _ (Nat.mul_lt_mul_of_pos_left hlt hz) z (w/p) rfl hz hw' (by omega)).2
        apply le_trans (mul_le_mul_of_nonneg_right hrec (Nat.cast_nonneg _))
        unfold L
        rw [←he,pow_succ]
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_right hcard' (show 0 ≤ L by unfold L; positivity)
        linarith
  let W := ∑ d ∈ (z*w).divisors.erase (z*w), f d
  have hW : (W:ℝ) ≤ 920*L := by
    have h := Nat.cast_le (α:=ℝ) |>.mpr (proper_split hz hw f)
    rw [Nat.cast_add] at h
    exact h.trans (by linarith)
  have hstep : 100 * (f (z*w) : ℝ) ≤ 2000 * (A:ℝ) + 102 * (W:ℝ) := by
    exact_mod_cast step _ hv
  rw [←add_sum_erase _ _ (Nat.mem_divisors_self _ hv.ne'),Nat.cast_add]
  have h0 := Nat.cast_nonneg (α:=ℝ) A
  change _ ∧ (f (z*w) : ℝ) + (W:ℝ) ≤ _
  unfold L at *
  constructor <;> linarith

lemma power_ten {A v : ℕ} (f : ℕ → ℕ)
    (step : ∀ v, 0 < v → 100 * f v ≤ 2000*A + 102 * ∑ u ∈ v.divisors.erase v, f u)
    (hv : 0 < v) : (f v)^10 ≤ (2000*A)^10 * v^19 := by
  have h := weighted_total f step hv (by decide : 0 < 1) (by decide : 0 < 1) (by simp)
  simp only [mul_one,Nat.cast_one,one_pow] at h
  have hu : (f v:ℝ) ≤ 2000 * A * (v:ℝ)^(19/10:ℝ) :=
    (Nat.cast_le.mpr (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _)
      (Nat.mem_divisors_self _ hv.ne'))).trans h
  have hp := pow_le_pow_left₀ (Nat.cast_nonneg _) hu 10
  rw [mul_pow,←Real.rpow_mul_natCast (Nat.cast_nonneg v),
    show (19/10:ℝ)*(↑(10:ℕ):ℝ) = ↑(19:ℕ) by norm_num,Real.rpow_natCast] at hp
  exact_mod_cast hp

lemma typical_total {d j X u w k : ℕ} (f : ℕ → ℕ)
    (step : ∀ v, 0 < v → 100 * f v ≤ 2000*(X*2^d) + 102 * ∑ y ∈ v.divisors.erase v, f y)
    (hd : 12 ≤ d) (hu : 0 < u) (hub : u ≤ 2^d) (hw : 0 < w)
    (hk : Ω w ≤ k) (hjk : j*k ≤ 3*d) (hb : 100*Ω w ≤ 2^(4*j)) :
    ∑ y ∈ (u^2*w).divisors, f y ≤ X * 2^(20*d) := by
  have hw' := weighted_total f step (show 0 < u^2 by positivity) hw (by positivity) hb
  have hh : (↑(u^2 : ℕ):ℝ)^(19/10:ℝ) ≤ (↑(u^2 : ℕ):ℝ)^2 := by
    have := Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ ↑(u^2:ℕ) by exact_mod_cast (show 0 < u^2 by positivity))
      (show (19/10:ℝ) ≤ ↑(2:ℕ) by norm_num)
    rwa [Real.rpow_natCast] at this
  have hnat : ∑ y ∈ (u^2*w).divisors, f y ≤
      2000*(X*2^d)*(2^(4*j))^(Ω w)*(u^2)^2 := by
    exact_mod_cast (hw'.trans (mul_le_mul_of_nonneg_left hh (by positivity)))
  have he : 2000 ≤ (2:ℕ)^d :=
    le_trans (show 2000 ≤ (2:ℕ)^12 by decide) (Nat.pow_le_pow_right (by decide) hd)
  refine hnat.trans ?_
  calc
    _ ≤ 2^d*(X*2^d)*(2^(4*j))^k*((2^d)^2)^2 := by
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_right _ he)
        (Nat.pow_le_pow_right (by positivity) hk))
        (Nat.pow_le_pow_left (Nat.pow_le_pow_left hub _) _)
    _ = X * 2^(d+d+4*j*k+d*2*2) := by
      rw [←pow_mul,←pow_mul,←pow_mul,pow_add _ (d+d+_),pow_add _ (d+d),pow_add]
      ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by nlinarith))

end Weights

lemma sparse_totals {d j X M m : ℕ} (f : ℕ → ℕ)
    (step : ∀ v, 0 < v → 100 * f v ≤ 2000*(X*2^d) + 102 * ∑ y ∈ v.divisors.erase v, f y)
    (hj : 10 ≤ j) (h : M ≤ 2^m) (hm : m+1 ≤ 2^(2*j+2))
    (hd : 12 ≤ d) (hj' : (2*j+2)*2^j ≤ d) :
    ∃ S : Finset ℕ, 2^d * S.card ≤ 2 * M ∧
      ∀ v ∈ Ioc 0 M, v ∉ S → ∑ y ∈ v.divisors, f y ≤ X * 2^(20*d) := by
  let k := 2*d/j+1
  have hk : 2*d ≤ j*k ∧ j*k ≤ 3*d := by
    have hstrict := Nat.lt_mul_div_succ (2*d) (by omega : 0 < j)
    have h' := Nat.mul_div_le (2*d) j
    have := Nat.le_mul_of_pos_right (2*j+2) (show (0:ℕ) < 2^j by positivity)
    unfold k
    rw [mul_add,mul_one] at hstrict ⊢
    omega
  have hc : 2^d * (m+1)^(2^j) ≤ (2^j)^k := by
    apply le_trans (Nat.mul_le_mul_left (2^d) (Nat.pow_le_pow_left hm (2^j)))
    rw [←pow_mul,←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨S,hS,he⟩ := exceptional_set (by positivity) h (by positivity) hc
  refine ⟨S,hS,?_⟩
  intro v hv hn
  obtain ⟨ha,u,w,up,ub,wp,hsf,e⟩ := he v hv hn
  have hcard : Ω w ≤ v.primeFactors.card := by
    rw [omega_squarefree hsf]
    exact card_le_card (Nat.primeFactors_mono (e ▸ dvd_mul_left _ _) (mem_Ioc.mp hv).1.ne')
  have hov : Ω w ≤ m := by
    have hle : w ≤ M := (Nat.le_of_dvd (mem_Ioc.mp hv).1
      (e ▸ dvd_mul_left _ _)).trans (mem_Ioc.mp hv).2
    exact (cardFactors_le_log wp.ne').trans ((Nat.log_mono_right
      (hle.trans h)).trans (Nat.log_pow (by decide : 1 < 2) m).le)
  have hb : 100*Ω w ≤ 2^(4*j) := by
    apply le_trans (Nat.mul_le_mul (by decide : 100 ≤ 2^7)
      ((Nat.le_succ_of_le hov).trans hm))
    rw [←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [←e]
  exact typical_total f step hd up ub wp (hcard.trans ha.le) hk.2 hb

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma maximum_count {M n B : ℕ} (hM : ∀ i < n, a i ≤ M) (hm : 2 < M)
    (hex : ∃ i < n, a i = M) (hb : ∀ v ≤ M, v.divisors.card ≤ B) :
    ∃ v, 0 < v ∧ M ≤ B * c n v := by
  obtain ⟨i,hi,em⟩ := hex
  have hi5 := later_index hm em
  have he : a ((i-1)+1) = M := by rwa [Nat.sub_add_cancel (by omega)]
  let r := a (i-1)
  have hr : r ≤ M := hM _ (by omega)
  have hpos : 0 < r := pos_a _
  obtain ⟨v,hv,hv'⟩ := exists_max_image r.divisors (c n)
    ⟨r,Nat.mem_divisors_self r hpos.ne'⟩
  refine ⟨v,Nat.pos_of_mem_divisors hv,?_⟩
  calc
    M = ∑ d ∈ r.divisors, c (i-1) d := he.symm.trans
      (outcome hc (by omega : 0 < i-1) (rfl : a (i-1) = r))
    _ ≤ ∑ _d ∈ r.divisors, c n v :=
      sum_le_sum fun d hd => (count_mono hc (by omega : i-1 ≤ n) d).trans (hv' d hd)
    _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ (hb r hr)

lemma predecessor_budget {M n T v : ℕ} (hM : ∀ i < n, a i ≤ M) (hT : 2 ≤ T)
    (S : Finset ℕ) (he : ∀ r ∈ Ioc 0 M, r ∉ S → ∑ u ∈ r.divisors, c n u ≤ T)
    (hv : T < v) : c n v ≤ S.card := by
  rw [hits hc]
  apply card_le_card_of_injOn (fun i => a (i-1))
  · intro i hi
    obtain ⟨hhi,ei⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hhi
    have h5 := later_index (by omega : 2 < v) ei
    by_contra hn
    have h := he (a (i-1)) (mem_Ioc.mpr ⟨pos_a _,hM _ (by omega)⟩) hn
    apply hv.not_ge
    have eq : a ((i-1)+1) = v := by rwa [Nat.sub_add_cancel (by omega)]
    rw [←eq,outcome hc (by omega : 0 < i-1) rfl]
    exact (sum_le_sum fun u _ => count_mono hc (by omega : i-1 ≤ n) u).trans h
  · intro i hi j hj heq
    have ei := (mem_filter.mp hi).2
    have ej := (mem_filter.mp hj).2
    have hi5 := later_index (by omega : 2 < v) ei
    have hj5 := later_index (by omega : 2 < v) ej
    change a (i-1) = a (j-1) at heq
    have ex : a (i-1+1) = a (j-1+1) := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i),Nat.sub_add_cancel (by omega : 1 ≤ j),ei,ej]
    rcases lt_trichotomy (i-1) (j-1) with l|l|l
    · exact False.elim ((out_strict hc (by omega) l heq).ne ex)
    · omega
    · exact False.elim ((out_strict hc (by omega) l heq.symm).ne ex.symm)

end Counts

lemma tiny_divisors :
    ∀ᶠ m : ℕ in atTop, ∀ v ≤ 2^(m+1),
      v.divisors.card ≤ 2^(m/1000000-3) := by
  obtain ⟨C,_,hc⟩ := exists_card_divisors_pow_le (by decide : 1 ≤ 4000000)
  filter_upwards [eventually_ge_atTop C,eventually_ge_atTop 12000000] with m hm hlarge v hv
  have hc' : C ≤ (2:ℕ)^m := hm.trans Nat.lt_two_pow_self.le
  have hl : v.divisors.card^4000000 ≤ (2^(m/1000000-3))^4000000 := by
    refine (hc v).trans ((Nat.mul_le_mul hc' hv).trans ?_)
    rw [←pow_add,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  by_contra! h
  exact hl.not_gt (Nat.pow_lt_pow_left h (by decide))

lemma scale_param {b : ℕ} :
    ∀ᶠ m : ℕ in atTop, ∃ j, 10 ≤ j ∧ m+1+1 ≤ 2^(2*j+2) ∧
      b+2 ≤ 2^j ∧ 200000*(j+1)^4 ≤ m/1000000 ∧ (2*j+2)*2^j ≤ m/1000000 := by
  obtain ⟨J,hJ⟩ := eventually_mul_poly_le_two_pow 1000000000000 4
  filter_upwards [eventually_ge_atTop (4^(J+b+10))] with m hlarge
  let j := Nat.log 4 (m+1)
  have hj : J+b+10 ≤ j := Nat.le_log_of_pow_le (by decide) (by omega)
  have h1 : 2^j * 2^j ≤ m+1 := by
    rw [←pow_add,←two_mul, pow_mul];exact Nat.pow_log_le_self _ (by omega)
  have h2 : m+1+1 ≤ 2^(2*j+2) := by
    rw [show 2*j+2 = 2*(j+1) by omega,pow_mul]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 4) _
  have hp := hJ j (by omega)
  have hx := Nat.lt_two_pow_self (n:=j)
  have h3 : 200000*(j+1)^4 ≤ m/1000000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000000)).mpr
    have := Nat.le_mul_of_pos_left (2^j) (show (0:ℕ) < 2^j by positivity)
    omega
  have h4 : (2*j+2)*2^j ≤ m/1000000 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 1000000)).mpr
    have hh : (2*j+2)*1000000 < 2^j := by
      have hh := Nat.pow_le_pow_right (by omega : 0 < j+1) (by decide : 1 ≤ 4)
      rw [pow_one] at hh
      omega
    rw [mul_right_comm]
    have := Nat.mul_lt_mul_of_pos_right hh (show (0:ℕ) < 2^j by positivity)
    omega
  exact ⟨j,by omega,h2,by omega,h3,h4⟩

lemma numerical_clash {M m t d v C : ℕ}
    (hm : 2^m ≤ M) (ht : 0 < t) (hd : 12 ≤ d) (hd' : 1000000*d ≤ m)
    (ht' : 2950*t ≤ m)
    (hC : M ≤ 2^(d-3) * C) (hv : v ≤ 2^(1000*t) * 2^(20*d))
    (hpow : C^10 ≤ (2000*(2^(1000*t)*2^d))^10 * v^19) : False := by
  have h2000 : 2000 ≤ (2:ℕ)^d :=
    le_trans (show 2000 ≤ (2:ℕ)^12 by decide) (Nat.pow_le_pow_right (by decide) hd)
  have he : 2^(m*10) ≤ (2:ℕ)^(410*d+29000*t) := by
    calc
      _ = (2^m)^10 := pow_mul _ _ _
      _ ≤ (2^d * C)^10 := Nat.pow_le_pow_left
        (hm.trans (hC.trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))))) _
      _ ≤ (2^d)^10 * ((2^d*(2^(1000*t)*2^d))^10 * (2^(1000*t)*2^(20*d))^19) := by
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (hpow.trans (Nat.mul_le_mul
          (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h2000) _) (Nat.pow_le_pow_left hv _)))
      _ = _ := by
        simp only [← pow_add,←pow_mul]
        congr 1
        ring
  have := Nat.pow_le_pow_iff_right (by decide : 1 < 2) |>.mp he
  omega

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma five_recurs (hr : ∀ d, 3 ≤ d → d ≤ 4 → {i : ℕ | a i = d}.Infinite) :
    {i : ℕ | a i = 5}.Infinite := by
  intro hf
  obtain ⟨b,hb⟩ := forbid_primes hc (by decide : 2 ≤ 3) hr hf
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (scale_param (b:=b))
  obtain ⟨L,hL⟩ := eventually_atTop.1 tiny_divisors
  obtain ⟨t,ht,hex⟩ := ((eventually_ge_atTop (J+L+12000000)).and
    (records_forced hc hr hf)).exists
  obtain ⟨n,h3,h4,i,hi,hu⟩ := hex
  obtain ⟨k,hk,hmax⟩ := exists_max_image (range n) a ⟨i,mem_range.mpr hi⟩
  let M := a k
  let m := Nat.log 2 M
  let d := m/1000000
  let X := 2^(1000*t)
  have hM : ∀ u < n, a u ≤ M := fun u h => hmax _ (mem_range.mpr h)
  have hbig : 2^(2950*t) < M := hu.trans_le (hM i hi)
  have ht' : 2950*t ≤ m := Nat.le_log_of_pow_le (by decide) hbig.le
  have hmp : (2:ℕ)^m ≤ M := Nat.pow_log_le_self _ (pos_a k).ne'
  have hm : M ≤ 2^(m+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) M).le
  have hd : 12 ≤ d := by unfold d;omega
  obtain ⟨j,hj,hjm,hjb,hjd,hjd'⟩ := hJ m (by omega)
  have hx : 0 < X := by unfold X; positivity
  have hx' : c n 4 ≤ X := h4.trans h3.le
  have step := contraction hc hj hM hm hjm hjb hb hjd hx h3.le hx'
  obtain ⟨S,hs,he⟩ := sparse_totals (c n) step hj hm hjm hd hjd'
  obtain ⟨v,hv,hv'⟩ := maximum_count hc hM
    (by have := Nat.lt_two_pow_self (n:=2950*t);omega)
    ⟨k,mem_range.mp hk,rfl⟩ (fun u hv => hL m (by omega) u (hv.trans hm))
  have hs' : v ≤ X * 2^(20*d) := by
    by_contra! hlarge
    have hT : 2 ≤ X * 2^(20*d) :=
      (show 2 ≤ 2^(20*d) by have := Nat.lt_two_pow_self (n:=20*d);omega).trans
        (Nat.le_mul_of_pos_left _ hx)
    have hsmall := predecessor_budget hc hM hT S he hlarge
    have hlt : 8*M ≤ 2^d * S.card := by
      have hh := Nat.mul_le_mul_left 8 (hv'.trans (Nat.mul_le_mul_left _ hsmall))
      change 8*M ≤ 8*(2^(d-3)*S.card) at hh
      rwa [←mul_assoc,show 8 = (2:ℕ)^3 by decide,←pow_add,Nat.add_sub_cancel' (by omega : 3 ≤ d)] at hh
    have := hlt.trans hs
    have hpos : 0 < M := pos_a k
    omega
  exact numerical_clash hmp (by omega : 0 < t) hd (Nat.mul_div_le _ _) ht' hv' hs'
    (power_ten (c n) step hv)

end Counts
end DividendVisits

theorem DividendVisits.through_six (h : OMA.R_oeis_a384336_R1.H1) :
    ∀ d, 3 ≤ d → d ≤ 6 → {i : ℕ | a i = d}.Infinite := by
  obtain ⟨h3,h4⟩ := three_and_four_recur h
  let c (n v : ℕ) := ((List.range n).map a).count v
  have hc : ∀ n v, c n v = ((List.range n).map a).count v := fun _ _ => rfl
  have h34 : ∀ d, 3 ≤ d → d ≤ 4 → {i : ℕ | a i = d}.Infinite := by
    intro d hl hu
    interval_cases d
    · exact h3
    · exact h4
  have h5 := DividendVisits.five_recurs hc h34
  have h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite := by
    intro d hl hu
    rcases hu.eq_or_lt with rfl|hlt
    · exact h5
    · exact h34 d hl (by omega)
  have h6 := DividendVisits.six_recurs hc h35
  intro d hl hu
  rcases hu.eq_or_lt with rfl|hlt
  · exact h6
  · exact h35 d hl (by omega)

/-! ### Recurrence of seven

A product of primes can avoid an output of eleven at its first three
visits by delaying a fourth prime visit. Three distinct time intervals,
corresponding to two sizes of prime, force these delays to conflict.
-/
namespace DividendVisits
section Counts

variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma common_gaps {n v r y : ℕ} (hr : r ≤ 3) (hv : r+2 < v)
    (hy : y ≤ c n v) (lists : ∀ u, 3 ≤ u → u ≤ r+2 → y ≤ c n u) :
    y.primeCounting ≤ c n (r+3) + (∑ d ∈ v.divisors.erase v, c n d) + 7 := by
  let T := ∑ d ∈ v.divisors, c n d
  let S := (range (n-1)).filter (fun i => a i = v)
  let L := S.image (fun i => a (i+1))
  let P := y.primesLE.filter (fun p => 5 ≤ p)
  have h : 2 < v := by omega
  have hc' : L.card = c (n-1) v := by
    unfold L
    rw [hits hc, card_image_of_injOn]
    intro i hi j hj he
    have e := (mem_filter.mp hi).2
    have f := (mem_filter.mp hj).2
    rcases lt_trichotomy i j with ht|ht|ht
    · exact False.elim ((out_strict hc (by have := later_index h e; omega) ht
        (e.trans f.symm)).ne he)
    · exact ht
    · exact False.elim ((out_strict hc (by have := later_index h f; omega) ht
        (f.trans e.symm)).ne he.symm)
  have et : T = c n v + ∑ d ∈ v.divisors.erase v, c n d :=
    (add_sum_erase _ _ (Nat.mem_divisors_self _ (by omega))).symm
  have small : P ∪ L ⊆ Ioc 0 T := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp (mem_filter.mp hx).1
      exact mem_Ioc.mpr ⟨hp.pos,by omega⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    refine mem_Ioc.mpr ⟨pos_a _,?_⟩
    rw [outcome hc (by have := later_index h e;omega : 0 < i) e]
    exact sum_le_sum fun d _ => count_mono hc (by omega : i ≤ n) d
  have overlap : #(P ∩ L) ≤ c (n+1) (r+3) := by
    rw [←sum_singleton (f:=c (n+1)) (r+3)]
    apply through hc
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_inter.mp hp
    obtain ⟨hpp,h5⟩ := mem_filter.mp hp
    obtain ⟨hp1,hp2⟩ := Nat.mem_primesLE.mp hpp
    obtain ⟨i,hi,ei⟩ := mem_image.mp hp'
    obtain ⟨hi,e⟩ := mem_filter.mp hi
    have hin := mem_range.mp hi
    have hu : r < c n p := by
      by_contra! hle
      have hh := lists_count hc (v:=p) (n:=n) hr h5
        (fun u hl hu => (hp1.trans (lists u hl hu)).trans (Nat.le_succ _))
      have := (hh.2 hle i (by omega) ei).2
      omega
    obtain ⟨j,hj,ej,hj'⟩ := visit hc hu
    exact ⟨j,hj,ej,mem_singleton.mpr (by rw [prime_out hc hp2 (by omega) ej,hj',add_comm])⟩
  have hsmall := card_le_card small
  rw [Nat.card_Ioc] at hsmall
  have := card_union_add_card_inter P L
  have hp : y.primeCounting ≤ P.card + 5 := discard_small _ _
  have hx := count_mono hc (by omega : n ≤ n-1+1) v
  rw [add_visit hc] at hx overlap
  split at hx <;> split at overlap <;> omega

lemma fixed_upper {s n t : ℕ} (ht : 10000 ≤ t) (hs : 1 ≤ s) (hs' : s ≤ 2000)
    (hx : c n 3 ≤ 2^(s*t)) :
    ∀ v, 1 ≤ v → v ≤ 11 → c n v ≤ 2^((s+44)*t) := by
  suffices hh : ∀ r ≤ 11, ∀ v, 1 ≤ v → v ≤ r → c n v ≤ 2^((s+4*r)*t) from hh 11 le_rfl
  intro r
  induction r with
  | zero => intros;omega
  | succ r ih =>
    intro hr v hv hv'
    let Y := 2^((s+4*r)*t)
    have hxy : c n 3 ≤ Y := hx.trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))
    have hd : (∑ d ∈ v.divisors.erase v, c n d) ≤ 11*Y := by
      have sub : v.divisors.erase v ⊆ Ioc 0 r := by
        intro d hd
        obtain ⟨ene,hd⟩ := mem_erase.mp hd
        have := Nat.le_of_dvd hv (Nat.dvd_of_mem_divisors hd)
        exact mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd,by omega⟩
      have := card_le_card sub
      rw [Nat.card_Ioc] at this
      calc
        _ ≤ ∑ _d ∈ v.divisors.erase v, Y := by
          exact sum_le_sum fun d he => ih (by omega) d (mem_Ioc.mp (sub he)).1 (mem_Ioc.mp (sub he)).2
        _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (by omega)
    by_cases h : v ≤ 2
    · have h' := at_most_three hc hv h n
      have := Nat.lt_two_pow_self (n:=(s+4*(r+1))*t)
      nlinarith
    have hg := common_gaps hc (r:=0) (by decide) (by omega : 0+2 < v)
      (n:=n) le_rfl (by intros;omega)
    have hy : 256 * Y ≤ 2^((s+4*r+1)*t) := scale_grow (by omega) (by omega)
    have hu := reduce_count (by omega : 8 ≤ t) (by omega : 2*(s+4*r+1)+5 ≤ t)
      (Nat.zero_le (2^t)) (by omega) (n:=c n v)
      (by change (c n v).primeCounting ≤ c n 3 + _ + 7 at hg
          have : 0 < Y := by unfold Y; positivity
          omega)
    exact hu.le.trans (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega)))

/-- Charge primes that hit the next visit rank to its output, and the
others to a bounded output at the product by a fixed prime. -/
lemma two_charges {n r y b p : ℕ} (hb : 5 ≤ b) (hp : 0 < p) (S : Finset ℕ)
    (he : ∀ q ≥ b, q ≤ y → Nat.Prime q → c n q ≤ r →
      ∃ i < n, a i = p*q ∧ a (i+1) ∈ S) :
    y.primeCounting ≤ c n (r+3) + (∑ d ∈ S, c n d) + b+2 := by
  let P := y.primesLE.filter fun q => b ≤ q
  let Q := P.filter (fun q => c n q ≤ r)
  have cq : Q.card ≤ ∑ d ∈ S, c (n+1) d := by
    have eq : #(Q.image (fun q => p*q)) = Q.card :=
      card_image_of_injOn (fun _ _ _ _ e => Nat.eq_of_mul_eq_mul_left hp e)
    rw [←eq]
    apply through hc
    intro x hx
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hx
    obtain ⟨hq,hc⟩ := mem_filter.mp hq
    obtain ⟨hq,hb⟩ := mem_filter.mp hq
    exact he q hb (Nat.mem_primesLE.mp hq).1 (Nat.mem_primesLE.mp hq).2 hc
  have cr : #(P \ Q) ≤ c (n+1) (r+3) := by
    rw [←sum_singleton (f:=c (n+1)) (r+3)]
    apply through hc
    intro q hq
    obtain ⟨hq,he⟩ := mem_sdiff.mp hq
    obtain ⟨i,hi,ei,hi'⟩ := visit hc (lt_of_not_ge
      (show ¬c n q ≤ r from fun h => he (mem_filter.mpr ⟨hq,h⟩)))
    obtain ⟨hq,hb'⟩ := mem_filter.mp hq
    exact ⟨i,hi,ei,mem_singleton.mpr (by rw [prime_out hc (Nat.mem_primesLE.mp hq).2
      (by omega) ei,hi',add_comm])⟩
  have := card_sdiff_add_card_eq_card (show Q ⊆ P from filter_subset _ _)
  have : y.primeCounting ≤ P.card+b := discard_small _ _
  have := sum_next_le hc n S
  rw [add_visit hc] at cr
  split at cr <;> omega

lemma finish_in {r v n : ℕ} (hl : 1 ≤ r) (hu : r ≤ 3) (hv : 5 ≤ v)
    (hr : ∀ d, 3 ≤ d → d ≤ r+2 → v ≤ c n d) :
    ∃ i < n, a i = v ∧ r ≤ c i v + 1 ∧ ∀ u, 5 ≤ u → u < v → r ≤ c i u := by
  have ex (d : ℕ) (hd : d ∈ Icc 3 (r+2)) : ∃ j, j+1 < n ∧ a j = d ∧ a (j+1) = v := by
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    exact list_hit hc h1 (by omega) hv ((hr d h1 h2).trans (Nat.le_succ _))
  choose! f hf using ex
  have hn : (Icc 3 (r+2)).Nonempty := ⟨3,mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨b,hb,hb'⟩ := exists_max_image _ f hn
  let i := f b + 1
  have he : a i = v := (hf b hb).2.2
  have hs : ∀ d ∈ Icc 3 (r+2), ∃ j, j+1 ≤ i ∧ a j = d ∧ a (j+1) = v :=
    fun d hd => ⟨f d, Nat.succ_le_succ (hb' d hd),(hf d hd).2⟩
  have hc' := sources hc (n := i+1) (r:=r) (v:=v) (by
    intro d hd
    obtain ⟨j,hj,hj'⟩ := hs d hd
    exact ⟨j, Nat.lt_succ_iff.mpr hj,hj'⟩)
  rw [add_visit hc, if_pos he] at hc'
  refine ⟨i,(hf b hb).1,he,hc'.1,?_⟩
  intro u hu' huv
  apply (sources hc (n := i) (v := u) (r := r) ?_).1
  intro d hd
  obtain ⟨h1,h2⟩ := mem_Icc.mp hd
  obtain ⟨j,hj,e,e'⟩ := hs d hd
  obtain ⟨k,hk,hk'⟩ := earlier_in_list hc h1 (by omega) e e' hu' huv
  exact ⟨k,by omega,hk'⟩

lemma fixed_charge {p q n r s : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hq5 : 5 ≤ q) (hl : p < q) (hs : (r = 1 ∧ 3 ≤ s ∧ s ≤ 4) ∨ (r = 2 ∧ s = 4))
    (hf : ∀ i, a i = p*q → c i p = s ∧ a (i+1) ≠ 7)
    (hr : ∀ d, 3 ≤ d → d ≤ r+2 → p*q ≤ c n d) (hu : c n q ≤ r) :
    ∃ i < n, a i = p*q ∧
      (r = 1 ∧ a (i+1) = 8 ∨ r = 2 ∧ (a (i+1) = 10 ∨ a (i+1) = 11)) := by
  have hlt : q < p*q := by have := hp.two_le; nlinarith
  obtain ⟨i,hi,ei,hsu,hh⟩ := finish_in hc (by omega) (by omega) (by omega : 5 ≤ p*q) hr
  have hq' := hh q hq5 hlt
  have hq'' := count_mono hc hi.le q
  have eq (j : ℕ) (hj : a j = p*q) := pair_out hc hp hq hl.ne hj
  have := eq i ei
  have := hf i ei
  by_cases h : c i (p*q) < r
  · exact ⟨i,hi,ei,by omega⟩
  have hr0 : 0 < c n (p*q) := by have := after_visit hc ei hi; omega
  obtain ⟨j,hj,ej,hj'⟩ := visit hc hr0
  have he := eq j ej
  have hf' := hf j ej
  have hqj := count_mono hc hj.le q
  by_cases h8 : r = 1 ∧ a (j+1) = 8
  · exact ⟨j,hj,ej,Or.inl h8⟩
  obtain ⟨k,hk,ek,hk'⟩ := visit hc (show r < c n (p*q) by have := after_visit hc ei hi;omega)
  have hjk : j ≤ k := by
    by_contra! hkj
    have := after_visit hc ek hkj
    omega
  have := count_mono hc hjk q
  have := count_mono hc hk.le q
  have := eq k ek
  have := hf k ek
  exact ⟨k,hk,ek,by omega⟩

lemma charge_bound {r n t u v : ℕ} (ht : 10000 ≤ t) (hu : 1 ≤ u) (hu' : u ≤ 2000)
    (hv : (r = 1 ∧ v = 8) ∨ (r = 2 ∧ (v = 10 ∨ v = 11)))
    (hs : ∀ d, 3 ≤ d → d ≤ r+2 → 2^((u+10)*t) ≤ c n d)
    (hy : c n (r+3) < 2^(u*t)) : c n v < 2^((u+4)*t) := by
  by_contra! h
  have ht' := common_gaps hc (by omega : r ≤ 3) (by omega : r+2 < v) h
    (fun d hd he => le_trans
      (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : u+4 ≤ u+10)))
      (hs d hd he))
  have hs' : ∑ d ∈ v.divisors.erase v, c n d ≤ c n (r+3)+6 := by
    have := at_most_three hc (v:=1) (by decide) (by decide) n
    have := at_most_three hc (v:=2) (by decide) le_rfl n
    rcases hv with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩
    · rw [show (8:ℕ).divisors.erase 8 = {1,2,4} by decide]
      simp;omega
    · rw [show (10:ℕ).divisors.erase 10 = {1,2,5} by decide]
      simp;omega
    · rw [show (11:ℕ).divisors.erase 11 = {1} by decide]
      simp;omega
  have hpi : 2^((u+3)*t) ≤ (2^((u+4)*t):ℕ).primeCounting :=
    pi_scale (s:=u+3) (by omega) (by omega)
  have := scale_grow (by omega : 8 ≤ t) (show u < u+3 by omega)
  omega

lemma no_lag {r s p : ℕ} (hp : Nat.Prime p)
    (h7 : {i : ℕ | a i = 7}.Finite) (hst : ∀ᶠ n in atTop, c n p = s)
    (hrs : (r = 1 ∧ 3 ≤ s ∧ s ≤ 4) ∨ (r = 2 ∧ s = 4)) :
    ∀ᶠ t : ℕ in atTop, ∀ u, 1 ≤ u → u ≤ 2000 → ∀ n,
      (∀ d, 3 ≤ d → d ≤ r+2 → 2^((u+10)*t) ≤ c n d) → 2^(u*t) ≤ c n (r+3) := by
  obtain ⟨B,hB⟩ := h7.bddAbove
  obtain ⟨K,hK⟩ := eventually_atTop.1 hst
  obtain ⟨L,hL⟩ := eventually_atTop.1 (beyond_indices (B+K))
  let b := L+p+5
  filter_upwards [eventually_ge_atTop b,eventually_ge_atTop 10000] with t hb ht
  intro u hu hu' n hreach
  by_contra! hbad
  let y := 2^((u+8)*t)
  have hq (q : ℕ) (hq : b ≤ q) (hqy : q ≤ y) (hprime : Nat.Prime q) (hcnt : c n q ≤ r) :
      ∃ i < n, a i = p*q ∧
        (r = 1 ∧ a (i+1) = 8 ∨ r = 2 ∧ (a (i+1) = 10 ∨ a (i+1) = 11)) := by
    have hqq : q ≤ p*q := Nat.le_mul_of_pos_left _ hp.pos
    have pq : p*q ≤ 2^((u+10)*t) := by
      have := Nat.lt_two_pow_self (n:=t)
      have hp' : p ≤ 2^t := by unfold b at hb;omega
      refine le_trans (Nat.mul_le_mul hp' hqy) ?_
      unfold y
      rw [←pow_add]
      exact Nat.pow_le_pow_right (by decide) (by nlinarith)
    apply fixed_charge hc hp hprime (by unfold b at hq;omega) (by unfold b at hq;omega) hrs
      _ (fun d hd he => pq.trans (hreach d hd he)) hcnt
    intro i ei
    have := hL _ (by unfold b at hq;omega : L ≤ p*q) i ei
    exact ⟨hK i (by omega),fun e => by have := hB (show i+1 ∈ {j : ℕ | a j = 7} from e);omega⟩
  have hpi : 2^((u+7)*t) ≤ y.primeCounting := pi_scale (s:=u+7) (by omega) (by omega)
  have h1 := scale_grow (by omega : 8 ≤ t) (show u+4 < u+7 by omega)
  have h2 := scale_grow (by omega : 8 ≤ t) (show u < u+4 by omega)
  have h3 := Nat.lt_two_pow_self (n:=u*t)
  have h4 : b ≤ u*t := hb.trans (Nat.le_mul_of_pos_left _ hu)
  have hb' : 5 ≤ b := by unfold b;omega
  rcases (show r = 1 ∨ r = 2 by omega) with rfl|rfl
  · have hh := two_charges hc (n:=n) (r:=1) (y:=y) hb' hp.pos {8} (by
      intro q hq' hqy hprime hcnt
      obtain ⟨i,hi,ei,he⟩ := hq q hq' hqy hprime hcnt
      exact ⟨i,hi,ei,mem_singleton.mpr (by omega)⟩)
    rw [sum_singleton] at hh
    have := charge_bound hc ht hu hu' (v:=8) (by decide) hreach hbad
    omega
  · have hh := two_charges hc (n:=n) (r:=2) (y:=y) hb' hp.pos {10,11} (by
      intro q hq' hqy hprime hcnt
      obtain ⟨i,hi,ei,he⟩ := hq q hq' hqy hprime hcnt
      exact ⟨i,hi,ei,by simp;omega⟩)
    rw [sum_insert (by decide),sum_singleton] at hh
    have := charge_bound hc ht hu hu' (v:=10) (by decide) hreach hbad
    have := charge_bound hc ht hu hu' (v:=11) (by decide) hreach hbad
    omega

lemma fourth_fast (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Finite) :
    ∀ᶠ t : ℕ in atTop, ∀ u, 1 ≤ u → u ≤ 2000 → ∀ n,
      2^((u+10)*t) ≤ c n 3 → 2^(u*t) ≤ c n 4 := by
  obtain ⟨B,hB⟩ := eventually_atTop.1 (prime_cap hc (r:=4) h7)
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (B+5)
  have he : ∃ s, (∀ᶠ n in atTop, c n p = s) ∧ 3 ≤ s ∧ s ≤ 4 := by
    have hu := hB p (by omega) hpr
    by_cases h : ∃ n, 4 ≤ c n p
    · obtain ⟨n,hn⟩ := h
      exact ⟨4,eventually_atTop.2 ⟨n,fun j hj => le_antisymm (hu _)
        (hn.trans (count_mono hc hj p))⟩,by decide,le_rfl⟩
    refine ⟨3,?_,le_rfl,by decide⟩
    filter_upwards [lists_all hc le_rfl (by omega : 5 ≤ p) h35] with n hn
    have := hn.1
    have : ¬4 ≤ c n p := fun hh => h ⟨n,hh⟩
    omega
  obtain ⟨s,hst,hs⟩ := he
  filter_upwards [no_lag hc hpr h7 hst (r:=1) (Or.inl ⟨rfl,hs⟩)] with t ht u hu hu' n hn
  exact ht _ hu hu' n (by intro d hl h;rw [show d = 3 by omega];exact hn)

lemma clock_exact {v : ℕ} (h : {i : ℕ | a i = v}.Infinite) (r : ℕ) :
    ∃ n, c n v = r := by
  obtain ⟨i,hi⟩ := (high hc h (r+1)).exists
  obtain ⟨j,_,_,hj⟩ := visit hc (show r < c i v by omega)
  exact ⟨j,hj⟩

lemma prime_supply {p y n : ℕ} (hp : Nat.Prime p) (h : 2 < p)
    (hy : 5 ≤ y) (hu : y ≤ c n p) :
    ∃ i, i+1 < n ∧ a i = p ∧ a (i+1) = y := by
  obtain ⟨i,hi,e,ei⟩ := visit hc (show y-3 < c n p by omega)
  have hin : i+1 < n := by
    by_contra! h'
    have he : n = i+1 := by omega
    rw [he,add_visit hc, if_pos e] at hu
    omega
  exact ⟨i,hin,e,by rw [prime_out hc hp h e,ei];omega⟩

lemma from_three {v n : ℕ} (hv : 5 ≤ v)
    (h : ∀ d, 3 ≤ d → d ≤ 5 → v ≤ c n d) :
    ({3,4,5} : Finset ℕ) ⊆ ((range n).filter (fun i => a i = v)).image (fun i => a (i-1)) := by
  intro d hd
  simp at hd
  obtain ⟨i,hi,e,f⟩ := list_hit hc (by omega : 3 ≤ d) (by omega) hv
    ((h d (by omega) (by omega)).trans (Nat.le_succ _))
  exact mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_range.mpr hi,f⟩,by simpa using e⟩

lemma four_count {v n : ℕ} (hv : 5 ≤ v) (h : ∀ d, 3 ≤ d → d ≤ 5 → v ≤ c n d)
    (he : v ≤ c n 11) :
    4 ≤ c n v ∧ (c n v ≤ 4 → ∀ i, i+1 < n → a (i+1) = v →
      a i = 3 ∨ a i = 4 ∨ a i = 5 ∨ a i = 11) := by
  let S := ((range n).filter (fun i => a i = v)).image (fun i => a (i-1))
  have hs : S.card ≤ c n v := by rw [hits hc]; exact card_image_le
  obtain ⟨i,hi,e,f⟩ := prime_supply hc (by decide : Nat.Prime 11) (by decide) hv he
  have he' : 11 ∈ S := mem_image.mpr ⟨i+1,mem_filter.mpr ⟨mem_range.mpr hi,f⟩,by simpa using e⟩
  have sub : ({11,3,4,5}:Finset ℕ) ⊆ S := insert_subset he' (from_three hc hv h)
  have hc' : #({11,3,4,5}:Finset ℕ) = 4 := by decide
  refine ⟨by have := card_le_card sub;omega,?_⟩
  intro hl j hj ej
  have eq := eq_of_subset_of_card_le sub (by omega)
  have : a j ∈ S := mem_image.mpr ⟨j+1,mem_filter.mpr ⟨mem_range.mpr hj,ej⟩,rfl⟩
  rw [←eq] at this
  simp at this
  tauto

lemma stopped {v b : ℕ} (h : 0 < v) (hp : ∀ i, a i = v → Nat.Prime (a (i+1)) → a (i+1) < b)
    (hs : ∀ d ∈ v.divisors.erase v, {i : ℕ | a i = d}.Finite) :
    {i : ℕ | a i = v}.Finite := by
  by_contra hi
  obtain ⟨B,hB⟩ := eventually_atTop.1 (all_out hc h hi hs)
  obtain ⟨p,hp',hpr⟩ := Nat.exists_infinite_primes (B+b)
  obtain ⟨i,ei,he⟩ := hB p (by omega)
  exact (hp i ei (he.symm ▸ hpr)).not_ge (by omega)

lemma first_two_stop {v : ℕ} (h : 0 < v) (hv : v ≤ 2) : {i : ℕ | a i = v}.Finite := by
  by_contra hi
  obtain ⟨n,hn⟩ := (high hc hi 4).exists
  have := at_most_three hc h hv n
  omega

omit hc in
lemma after_last {v : ℕ} (hf : {i : ℕ | a i = v}.Finite) :
    ∀ᶠ u in atTop, ∀ i, a i = u → a (i+1) ≠ v := by
  obtain ⟨B,hB⟩ := hf.bddAbove
  filter_upwards [beyond_indices B] with u hu i ei he
  have := hB (show i+1 ∈ {j : ℕ | a j = v} from he)
  have := hu i ei
  omega

lemma cap_three_block (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (cap : ∀ᶠ p in atTop, Nat.Prime p → ∀ n, c n p ≤ 3) :
    ∃ B, 5 ≤ B ∧ (∀ p ≥ B, Nat.Prime p → ∀ n, c n p ≤ 3) ∧
      (∀ n, (c n 10).primeCounting ≤ c n 5 + B+6) ∧
      ∀ v ≥ B, ∀ i, a i = v → a (i+1) ≠ 11 := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 cap
  have hforb (v : ℕ) (hv : 5 < v) (i : ℕ) (ei : a i = v)
      (hp : Nat.Prime (a (i+1))) : a (i+1) < b+5 := by
    by_contra! h
    obtain ⟨n,hn,hi⟩ := ((lists_all hc le_rfl (by omega : 5 ≤ a (i+1)) h35).and
      (eventually_gt_atTop (i+1))).exists
    have := (hn.2 (hb _ (by omega) hp n) i hi rfl).2
    omega
  have h11 := stopped hc (by decide : 0 < 11) (hforb 11 (by decide)) (by
    rw [show (11:ℕ).divisors.erase 11 = {1} by decide]
    intro d hd
    rw [mem_singleton] at hd
    exact first_two_stop hc (by omega) (by omega))
  obtain ⟨k,hk⟩ := eventually_atTop.1 (after_last h11)
  refine ⟨b+k+5,by omega,fun p hp => hb p (by omega),?_,fun v hv => hk v (by omega)⟩
  intro n
  have h := missing_primes hc (n:=n) (by decide : 2 < 10) (hforb 10 (by decide))
  have hg : ∑ d ∈ (10:ℕ).divisors, c n d = c n 1 + c n 2 + c n 5 + c n 10 := by
    rw [show (10:ℕ).divisors = {1,2,5,10} by decide]
    simp;omega
  dsimp only at h
  rw [hg] at h
  have := at_most_three hc (v:=1) (by decide) (by decide) n
  have := at_most_three hc (v:=2) (by decide) (by decide) n
  have := Nat.monotone_primeCounting (show c n 10 ≤ c n 1 + c n 2 + c n 5 + c n 10 by omega)
  omega

lemma cap_four_block (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Finite) (h11 : {i : ℕ | a i = 11}.Infinite) :
    ∀ᶠ v in atTop, ∀ i, a i = v → a (i+1) ≠ 13 ∧ a (i+1) ≠ 14 := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (prime_cap hc (r:=4) h7)
  have hforb (v : ℕ) (hv : 11 < v) (i : ℕ) (ei : a i = v)
      (hp : Nat.Prime (a (i+1))) : a (i+1) < b+5 := by
    by_contra! h
    have ha : ∀ᶠ n in atTop, ∀ d ∈ Icc 3 5, a (i+1) ≤ c n d :=
      (eventually_all_finset _).2 (fun d hd => high hc
        (h35 d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) _)
    obtain ⟨n,hn,hn',hi⟩ := (ha.and ((high hc h11 (a (i+1))).and
      (eventually_gt_atTop (i+1)))).exists
    have := (four_count hc (by omega : 5 ≤ a (i+1))
      (fun d hl hu => hn d (mem_Icc.mpr ⟨hl,hu⟩)) hn').2 (hb _ (by omega) hp n) i hi rfl
    omega
  have h13 := stopped hc (by decide : 0 < 13) (hforb 13 (by decide)) (by
    rw [show (13:ℕ).divisors.erase 13 = {1} by decide]
    intro d hd
    rw [mem_singleton] at hd
    exact first_two_stop hc (by omega) (by omega))
  have h14 := stopped hc (by decide : 0 < 14) (hforb 14 (by decide)) (by
    rw [show (14:ℕ).divisors.erase 14 = {1,2,7} by decide]
    intro d hd
    simp at hd
    by_cases h : d = 7
    · rwa [h]
    · exact first_two_stop hc (by omega) (by omega))
  filter_upwards [after_last h13,after_last h14] with v hv hv' i e
  exact ⟨hv i e,hv' i e⟩

lemma available_products {s t n B : ℕ} (ht : 10000 ≤ t) (hs : 1 ≤ s) (hs' : s ≤ 2000)
    (hx : c n 3 ≤ 2^(s*t)) (cap : ∀ p ≥ B, Nat.Prime p → ∀ i, c i p ≤ 4) :
    ∃ S : Finset ℕ, S.card ≤ 2^((s+45)*t) ∧
      ∀ p ≥ B, ∀ q > p, Nat.Prime p → Nat.Prime q → 0 < c n (p*q) → p*q ∈ S := by
  let S := ((range n).filter (fun i => a (i+1) ∈ Icc 1 11)).image a
  refine ⟨S,?_,?_⟩
  · have hh : S.card ≤ ∑ v ∈ Icc 1 11, c (n+1) v := by
      apply through hc
      intro v hv
      obtain ⟨i,hi,e⟩ := mem_image.mp hv
      exact ⟨i,mem_range.mp (mem_filter.mp hi).1,e,(mem_filter.mp hi).2⟩
    have hu : ∑ v ∈ Icc 1 11, c n v ≤ 11 * 2^((s+44)*t) := by
      calc
        _ ≤ ∑ _v ∈ Icc 1 11, 2^((s+44)*t) :=
          sum_le_sum fun v hv => fixed_upper hc ht hs hs' hx v (mem_Icc.mp hv).1 (mem_Icc.mp hv).2
        _ = _ := by rw [sum_const,Nat.card_Icc,smul_eq_mul]
    have := scale_grow (by omega : 8 ≤ t) (show s+44 < s+45 by omega)
    have := Nat.one_le_two_pow (n:=(s+44)*t)
    have := sum_next_le hc n (Icc 1 11)
    omega
  · intro p hpb q hl hp hq he
    obtain ⟨i,hi,ei,hi'⟩ := visit hc he
    have hh := pair_out hc hp hq hl.ne ei
    have := cap p hpb hp i
    have := cap q (by omega) hq i
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,mem_Icc.mpr ⟨by omega,by omega⟩⟩,ei⟩

lemma force_ten {p q n m : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h5 : 5 ≤ p) (hl : p < q) (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (hn : ∀ d, 3 ≤ d → d ≤ 4 → q ≤ c n d) (hm : q ≤ c m 5)
    (h0 : c n (p*q) = 0)
    (hcap : ∀ j, c j p ≤ 3) (hcap' : ∀ j, c j q ≤ 3)
    (hbad : ∀ i, a i = p*q → a (i+1) ≠ 7 ∧ a (i+1) ≠ 11) :
    ∃ i < m, a i = p*q ∧ a (i+1) = 10 := by
  have hpq : 5 ≤ p*q := h5.trans (Nat.le_mul_of_pos_right _ hq.pos)
  obtain ⟨N,hN⟩ := (lists_all hc le_rfl hpq h35).exists
  obtain ⟨i,hi,ei,hi'⟩ := visit hc (show 2 < c N (p*q) from hN.1)
  obtain ⟨j,hj,ej,hj'⟩ := visit hc (show 0 < c i (p*q) by omega)
  have hnj : n ≤ j := by by_contra! h; exact nvis hc h0 h ej
  have hpe (v : ℕ) (hv : 5 ≤ v) (hv' : v ≤ q) : 2 ≤ c j v :=
    (lists_count hc (r:=2) (n:=n) (by decide) hv (fun d hd hu =>
      le_trans (hv'.trans (hn d hd hu)) (Nat.le_succ _))).1.trans (count_mono hc hnj v)
  have hpp := hpe p h5 hl.le
  have hqq := hpe q (by omega) le_rfl
  have := pair_out hc hp hq hl.ne ej
  have := pair_out hc hp hq hl.ne ei
  have := hbad j ej
  have := hbad i ei
  have := count_mono hc hj.le p
  have := count_mono hc hj.le q
  have := hcap i
  have := hcap' i
  refine ⟨i,?_,ei,by omega⟩
  by_contra! hmi
  have hall (v : ℕ) (hv : 5 ≤ v) (hv' : v ≤ q) : 3 ≤ c i v := by
    refine (lists_count hc (n:=i) le_rfl hv (fun d hd hu => ?_)).1
    by_cases h5 : d = 5
    · subst d
      have := count_mono hc hmi 5;omega
    exact (hv'.trans ((hn d hd (by omega)).trans
      (count_mono hc (hnj.trans hj.le) d))).trans (Nat.le_succ _)
  have hp3 := hall p h5 hl.le
  have hq3 := hall q (by omega) le_rfl
  omega

lemma force_eleven {p q n m : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h5 : 5 ≤ p) (hl : p < q) (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h11 : {i : ℕ | a i = 11}.Infinite)
    (hn : ∀ d, 3 ≤ d → d ≤ 5 → q ≤ c n d) (hm : q ≤ c m 11)
    (h0 : c n (p*q) = 0)
    (hcap : ∀ j, c j p ≤ 4) (hcap' : ∀ j, c j q ≤ 4)
    (hbad : ∀ i, a i = p*q → a (i+1) ≠ 13 ∧ a (i+1) ≠ 14) :
    ∃ i < m, a i = p*q ∧ a (i+1) = 11 := by
  have hpq : 5 ≤ p*q := h5.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have he : ∀ᶠ n in atTop, ∀ d ∈ Icc 3 5, p*q ≤ c n d :=
    (eventually_all_finset _).2 (fun d hd => high hc
      (h35 d (mem_Icc.mp hd).1 (mem_Icc.mp hd).2) _)
  obtain ⟨N,hN,hN'⟩ := (he.and (high hc h11 (p*q))).exists
  obtain ⟨i,hi,ei,hi'⟩ := visit hc (show 3 < c N (p*q) from
    (four_count hc hpq (fun d h1 h2 => hN d (mem_Icc.mpr ⟨h1,h2⟩)) hN').1)
  obtain ⟨j,hj,ej,hj'⟩ := visit hc (show 2 < c i (p*q) by omega)
  have hnj : n ≤ j := by by_contra! h; exact nvis hc h0 h ej
  have hpe (v : ℕ) (hv : 5 ≤ v) (hv' : v ≤ q) : 3 ≤ c j v :=
    (lists_count hc (n:=n) le_rfl hv (fun d hd hu =>
      le_trans (hv'.trans (hn d hd hu)) (Nat.le_succ _))).1.trans (count_mono hc hnj v)
  have hpp := hpe p h5 hl.le
  have hqq := hpe q (by omega) le_rfl
  have := pair_out hc hp hq hl.ne ej
  have := pair_out hc hp hq hl.ne ei
  have := hbad i ei
  have := count_mono hc hj.le p
  have := count_mono hc hj.le q
  have := hcap i
  have := hcap' i
  refine ⟨j,?_,ej,by omega⟩
  by_contra! hmj
  have := (four_count hc (by omega : 5 ≤ q)
    (n:=j) (fun d hd hu => (hn d hd hu).trans (count_mono hc hnj _))
      (hm.trans (count_mono hc hmj _))).1
  omega

end Counts

lemma prime_pool {t k B : ℕ} (ht : 10000 ≤ t) (hk : k ≤ 2000)
    (hb : B ≤ 2^(k*t)) :
    ∃ P : Finset ℕ, 2 * 2^(k*t) ≤ P.card ∧
      ∀ p ∈ P, B ≤ p ∧ p ≤ 2^((k+2)*t) ∧ Nat.Prime p := by
  let y := (2:ℕ)^((k+2)*t)
  refine ⟨y.primesLE.filter (fun p => B ≤ p),?_,?_⟩
  · have := discard_small B y
    have hh : 2^((k+1)*t) ≤ y.primeCounting := pi_scale (s:=k+1) (by omega) (by omega)
    have := scale_grow (by omega : 8 ≤ t) (show k < k+1 by omega)
    omega
  · intro p hp
    obtain ⟨h,h'⟩ := mem_filter.mp hp
    exact ⟨h',Nat.mem_primesLE.mp h⟩

lemma fresh_product {P A : Finset ℕ} {t k s : ℕ} (ht : 10000 ≤ t)
    (hk : 1 ≤ k) (hs : s < k+k) (hp : ∀ p ∈ P, Nat.Prime p)
    (hP : 2^(k*t) ≤ P.card) (hA : A.card ≤ 2^(s*t)) :
    ∃ p ∈ P, ∃ q ∈ P, p < q ∧ p*q ∉ A := by
  by_contra! h
  have sub : (((P ×ˢ P).filter (fun x => x.1 < x.2)).image (fun x => x.1 * x.2)) ⊆ A := by
    intro x hx
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := mem_image.mp hx
    obtain ⟨hpq,hl⟩ := mem_filter.mp hpq
    exact h p (mem_product.mp hpq).1 q (mem_product.mp hpq).2 hl
  have he := prime_pairs P hp
  have hu := card_le_card sub
  have h1 := scale_grow (by omega : 8 ≤ t) hs
  rw [add_mul,pow_add] at h1
  have hx := Nat.lt_two_pow_self (n:=k*t)
  have := Nat.le_mul_of_pos_left t hk
  have h2 := Nat.mul_le_mul hP hP
  have h3 := Nat.mul_le_mul_left P.card (show 2 ≤ P.card by omega)
  omega

lemma fresh_cross {P Q A : Finset ℕ} {t k l s : ℕ} (ht : 10000 ≤ t) (hs : s < k+l)
    (hp : ∀ p ∈ P, Nat.Prime p) (hq : ∀ q ∈ Q, Nat.Prime q)
    (hlt : ∀ p ∈ P, ∀ q ∈ Q, p < q) (hP : 2^(k*t) ≤ P.card)
    (hQ : 2^(l*t) ≤ Q.card) (hA : A.card ≤ 2^(s*t)) :
    ∃ p ∈ P, ∃ q ∈ Q, p*q ∉ A := by
  by_contra! h
  have hle : #(P ×ˢ Q) ≤ A.card := by
    apply card_le_card_of_injOn (fun x : ℕ × ℕ => x.1*x.2)
    · intro x hx
      exact h x.1 (mem_product.mp hx).1 x.2 (mem_product.mp hx).2
    · rintro ⟨p,q⟩ h1 ⟨r,u⟩ h2 he
      obtain ⟨h1,h1'⟩ := mem_product.mp h1
      obtain ⟨h2,h2'⟩ := mem_product.mp h2
      have hh := ordered_product (hp p h1) (hp r h2) (hq u h2')
        (hlt p h1 q h1') (hlt r h2 u h2') he
      exact Prod.ext hh.1 hh.2
  rw [card_product] at hle
  have hh := scale_grow (by omega : 8 ≤ t) hs
  rw [add_mul,pow_add] at hh
  have := Nat.mul_le_mul hP hQ
  have := Nat.one_le_two_pow (n:=s*t)
  omega

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma single_cost (n v : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ c n v+1 ∧ ∀ i < n, a (i+1) = v → a i ∈ S := by
  let S := ((range n).filter (fun i => a (i+1) = v)).image a
  refine ⟨S,?_,fun i hi ei => mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,ei⟩,rfl⟩⟩
  have h : S.card ≤ c (n+1) v := by
    rw [←sum_singleton (f:=c (n+1)) v]
    apply through hc
    intro x hx
    obtain ⟨i,hi,ei⟩ := mem_image.mp hx
    exact ⟨i,mem_range.mp (mem_filter.mp hi).1,ei,mem_singleton.mpr (mem_filter.mp hi).2⟩
  rw [add_visit hc] at h
  split at h <;> omega

lemma many_forced {t n m B v : ℕ} (ht : 10000 ≤ t) (hb : B ≤ t)
    (hx : c n 3 = 2^(600*t)) (cap : ∀ p ≥ B, Nat.Prime p → ∀ i, c i p ≤ 4)
    (h : ∀ p ≥ B, ∀ q > p, q ≤ 2^(400*t) → Nat.Prime p → Nat.Prime q →
      c n (p*q) = 0 → ∃ i < m, a i = p*q ∧ a (i+1) = v) :
    2^(650*t) ≤ c m v := by
  by_contra! hsmall
  obtain ⟨P,hP,hp⟩ := prime_pool ht (by decide : 398 ≤ 2000)
    (by have := Nat.lt_two_pow_self (n:=398*t);omega : B ≤ 2^(398*t))
  obtain ⟨A,hA,hA'⟩ := available_products hc ht (by decide : 1 ≤ 600)
    (by decide) hx.le cap
  obtain ⟨S,hS,hS'⟩ := single_cost hc m v
  have hc' : #(A ∪ S) ≤ 2^(651*t) := by
    have := scale_grow (by omega : 8 ≤ t) (by decide : 645 < 650)
    have := scale_grow (by omega : 8 ≤ t) (by decide : 650 < 651)
    change A.card ≤ 2^(645*t) at hA
    have := card_union_le A S
    omega
  obtain ⟨p,h1,q,h2,hl,hno⟩ := fresh_product ht (by decide : 1 ≤ 398) (by decide : 651 < 398+398)
    (fun p h => (hp p h).2.2) (show 2^(398*t) ≤ P.card by omega) hc'
  obtain ⟨hpb,_,hpp⟩ := hp p h1
  obtain ⟨_,hql,hqp⟩ := hp q h2
  have hn : c n (p*q) = 0 := by
    by_contra! hn
    exact hno (mem_union_left _ (hA' p hpb q hl hpp hqp (Nat.pos_of_ne_zero hn)))
  obtain ⟨i,hi,ei,he⟩ := h p hpb q hl hql hpp hqp hn
  exact hno (mem_union_right _ (ei ▸ hS' i hi he))

lemma fourth_prime (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Finite) :
    ∃ p, Nat.Prime p ∧ (∀ᶠ n in atTop, c n p = 4) := by
  by_contra h
  have cap : ∀ᶠ p in atTop, Nat.Prime p → ∀ n, c n p ≤ 3 := by
    filter_upwards [prime_cap hc (r:=4) h7] with p hp hpr n
    by_contra! h4
    have hh : ∀ᶠ m in atTop, c m p = 4 :=
      eventually_atTop.2 ⟨n,fun m hn => le_antisymm (hp hpr _) ((show 4 ≤ c n p from h4).trans (count_mono hc hn _))⟩
    exact h ⟨p,hpr,hh⟩
  obtain ⟨B,hB,hcap,h10,h11⟩ := cap_three_block hc h35 cap
  obtain ⟨K,hK⟩ := eventually_atTop.1 (after_last h7)
  let b := B+K
  obtain ⟨t,ht,ht'⟩ := ((fourth_fast hc h35 h7).and (eventually_ge_atTop (b+10000))).exists
  obtain ⟨n,hn⟩ := clock_exact hc (h35 3 le_rfl (by decide)) (2^(600*t))
  obtain ⟨m,hm⟩ := clock_exact hc (h35 5 (by decide) le_rfl) (2^(400*t))
  have hl : 2^(590*t) ≤ c n 4 := ht 590 (by decide) (by decide) n hn.ge
  have hcnt : 2^(650*t) ≤ c m 10 := by
    apply many_forced hc (by omega) (by omega : b ≤ t) hn
      (fun p hp hpr i => (hcap p (by unfold b at hp;omega) hpr i).trans (by decide))
    intro p hpb q hpq hql hp hq he
    unfold b at hpb
    refine force_ten hc hp hq (by omega) hpq h35 ?_ (hql.trans hm.ge) he
      (hcap p (by omega) hp) (hcap q (by omega) hq) ?_
    · intro d hd hu
      interval_cases d
      · exact hql.trans ((Nat.pow_le_pow_right (by decide) (by omega : 400*t ≤ 600*t)).trans hn.ge)
      · exact hql.trans ((Nat.pow_le_pow_right (by decide) (by omega : 400*t ≤ 590*t)).trans hl)
    · intro i ei
      have := Nat.le_mul_of_pos_right p hq.pos
      exact ⟨hK _ (by omega) i ei,h11 _ (by omega) i ei⟩
  have hb' : B+6 ≤ 2^t := by unfold b at ht';have := Nat.lt_two_pow_self (n:=t);omega
  have hr := reduce_count (by omega : 8 ≤ t) (by omega : 2*400+5 ≤ t)
    hb' (by decide) (n:=c m 10) (by rw [←hm,←add_assoc];exact h10 m)
  have := scale_grow (by omega : 8 ≤ t) (by decide : 402 < 650)
  change c m 10 < 2^(402*t) at hr
  omega

lemma three_fast (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Finite) :
    ∀ᶠ t : ℕ in atTop, ∀ u, 1 ≤ u → u ≤ 1900 → ∀ n,
      2^((u+20)*t) ≤ c n 3 → ∀ d, 3 ≤ d → d ≤ 5 → 2^(u*t) ≤ c n d := by
  obtain ⟨p,hp,hst⟩ := fourth_prime hc h35 h7
  filter_upwards [fourth_fast hc h35 h7,no_lag hc hp h7 hst (r:=2)
    (Or.inr ⟨rfl,rfl⟩)] with t h4 h5 u hu hu' n hn
  have hc' : 2^((u+10)*t) ≤ c n 3 :=
    (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (by omega : u+10 ≤ u+20))).trans hn
  have h4' : 2^((u+10)*t) ≤ c n 4 := h4 (u+10) (by omega) (by omega) n hn
  intro d hd hu''
  interval_cases d
  · exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : u ≤ u+10))).trans hc'
  · exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega : u ≤ u+10))).trans h4'
  · exact h5 u hu (by omega) n (by intro d hl hu;interval_cases d <;> assumption)

lemma fourth_between {n m p q : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hl : p < q) (h0 : c n (p*q) = 0) (h3 : 3 ≤ c m (p*q))
    (h1 : 3 ≤ c n p) (h2 : 3 ≤ c n q)
    (hp4 : c m p ≤ 4) (hq4 : c m q ≤ 4)
    (h11 : ∀ i, a i = p*q → a (i+1) ≠ 11) :
    c n p < c m p ∨ c n q < c m q := by
  by_contra! h
  have h1' : n ≤ m := by by_contra! h; have := count_mono hc h.le (p*q);omega
  have := count_mono hc h1' p
  have := count_mono hc h1' q
  let r := 8 - (c n p + c n q)
  have hr : r < c m (p*q) := by unfold r;omega
  obtain ⟨i,hi,ei,hi'⟩ := visit hc hr
  have hni : n ≤ i := by by_contra! h;exact nvis hc h0 h ei
  have := count_mono hc hni p
  have := count_mono hc hni q
  have := count_mono hc hi.le p
  have := count_mono hc hi.le q
  have := pair_out hc hp hq hl.ne ei
  have := h11 i ei
  unfold r at hi'
  omega

lemma prime_interval {t s B n m : ℕ} (ht : 10000 ≤ t)
    (hs : 700 ≤ s) (hs' : s ≤ 1100)
    (fast : ∀ u, 1 ≤ u → u ≤ 1900 → ∀ n,
      2^((u+20)*t) ≤ c n 3 → ∀ d, 3 ≤ d → d ≤ 5 → 2^(u*t) ≤ c n d)
    (hb : 5 ≤ B) (cap : ∀ p ≥ B, Nat.Prime p → ∀ i, c i p ≤ 4)
    (h11 : ∀ v ≥ B, ∀ i, a i = v → a (i+1) ≠ 11)
    (hn : c n 3 = 2^(s*t)) (hm : c m 3 = 2^((s+200)*t)) :
    ∃ S : Finset ℕ, S.card ≤ 2^((s+45)*t) ∧
      ∀ p ≥ B, ∀ q > p, Nat.Prime p → Nat.Prime q →
        q ≤ 2^(600*t) → p*q ≤ 2^((s+180)*t) → p*q ∉ S →
        (c n p < 4 ∧ 4 ≤ c m p) ∨ (c n q < 4 ∧ 4 ≤ c m q) := by
  obtain ⟨S,hS,he⟩ := available_products hc ht (by omega) (by omega) hn.le cap
  refine ⟨S,hS,?_⟩
  intro p hpb q hl hp hq hu hu' hno
  have hn' := fast 600 (by decide) (by decide) n
    ((Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by omega))).trans hn.ge)
  have hm' := fast (s+180) (by omega) (by omega) m hm.ge
  have h3 (v : ℕ) (vl : 5 ≤ v) (vu : v ≤ q) : 3 ≤ c n v :=
    (lists_count hc (n:=n) le_rfl vl
      (fun d hd he => ((vu.trans hu).trans (hn' _ hd he)).trans (Nat.le_succ _))).1
  have hv := hpb.trans (Nat.le_mul_of_pos_right _ hq.pos)
  have hp3 : 3 ≤ c m (p*q) :=
    (lists_count hc (n:=m) le_rfl (hb.trans hv)
      (fun d hd he => (hu'.trans (hm' _ hd he)).trans (Nat.le_succ _))).1
  have h0 : c n (p*q) = 0 := Nat.eq_zero_of_not_pos
    (fun h => hno (he p hpb q hl hp hq h))
  have h1 := h3 p (by omega) hl.le
  have h2 := h3 q (by omega) le_rfl
  have h4 := cap p hpb hp m
  have h4' := cap q (by omega) hq m
  have := fourth_between hc hp hq hl h0 hp3 h1 h2 h4 h4' (h11 _ hv)
  omega

end Counts

lemma large_class {P : Finset ℕ} {t k s : ℕ} (ht : 10000 ≤ t)
    (hk : 1 ≤ k) (hs : s < k+k) (hp : ∀ p ∈ P, Nat.Prime p)
    (hP : 2*2^(k*t) ≤ P.card) {A : Finset ℕ} (hA : A.card ≤ 2^(s*t))
    (W : ℕ → Prop) [DecidablePred W]
    (he : ∀ p ∈ P, ∀ q ∈ P, p < q → p*q ∉ A → W p ∨ W q) :
    2^(k*t) ≤ #(P.filter W) := by
  by_contra! hsmall
  have := card_filter_add_card_filter_not W (s:=P)
  obtain ⟨p,hp',q,hq',hl,hno⟩ := fresh_product ht hk hs
    (fun p h => hp p (mem_filter.mp h).1)
    (show 2^(k*t) ≤ #(P.filter fun p => ¬W p) by omega) hA
  exact (he p (mem_filter.mp hp').1 q (mem_filter.mp hq').1 hl hno).elim
    (mem_filter.mp hp').2 (mem_filter.mp hq').2

lemma multiply_scale {x y t s r u : ℕ} (hx : x ≤ 2^(s*t)) (hy : y ≤ 2^(r*t))
    (hs : s+r ≤ u) : x*y ≤ 2^(u*t) := by
  refine (Nat.mul_le_mul hx hy).trans ?_
  rw [←pow_add,←add_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hs)

section Counts
variable {c : ℕ → ℕ → ℕ} (hc : ∀ n v, c n v = ((List.range n).map a).count v)
include hc

lemma eleven_unavoidable (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite)
    (h7 : {i : ℕ | a i = 7}.Finite) : {i : ℕ | a i = 11}.Infinite := by
  intro h11
  obtain ⟨b,hb⟩ := eventually_atTop.1 (prime_cap hc (r:=4) h7)
  obtain ⟨z,hz⟩ := eventually_atTop.1 (after_last h11)
  let B := b+z+5
  have B5 : 5 ≤ B := by unfold B;omega
  have cap (p : ℕ) (h : B ≤ p) := hb p (by unfold B at h;omega)
  have he (v : ℕ) (h : B ≤ v) := hz v (by unfold B at h;omega)
  obtain ⟨t,hf,ht'⟩ := ((three_fast hc h35 h7).and (eventually_ge_atTop (B+10000))).exists
  have ht : 10000 ≤ t := by omega
  have h3 := h35 3 le_rfl (by decide)
  obtain ⟨n0,h0⟩ := clock_exact hc h3 (2^(700*t))
  obtain ⟨n1,h1⟩ := clock_exact hc h3 (2^(900*t))
  obtain ⟨n2,h2⟩ := clock_exact hc h3 (2^(1100*t))
  obtain ⟨n3,h3⟩ := clock_exact hc h3 (2^(1300*t))
  obtain ⟨S,hS,H⟩ := prime_interval hc ht le_rfl (by decide) hf B5 cap he h0 h1
  obtain ⟨T,hT,G⟩ := prime_interval hc ht (by decide : 700 ≤ 900) (by decide) hf B5 cap he h1 h2
  obtain ⟨U,hU,F⟩ := prime_interval hc ht (by decide : 700 ≤ 1100) le_rfl hf B5 cap he h2 h3
  have hB : B ≤ 2^(398*t) := by have := Nat.lt_two_pow_self (n:=398*t);omega
  have hB' : 2^(400*t)+1 ≤ (2:ℕ)^(598*t) :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  obtain ⟨P,hP,hp⟩ := prime_pool ht (by decide : 398 ≤ 2000) hB
  obtain ⟨Q,hQ,hq⟩ := prime_pool ht (by decide : 598 ≤ 2000) hB'
  have hu : 2^(400*t) ≤ (2:ℕ)^(600*t) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb' : B ≤ 2^(400*t) := hB.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have A : 2^(398*t) ≤ #(P.filter fun p => 4 ≤ c n1 p) := by
    refine large_class ht (by decide : 1 ≤ 398) (by decide : 700+45 < 398+398)
      (fun p h => (hp p h).2.2) hP hS _ ?_
    intro p h q k hl hn
    obtain ⟨pb,pu,pp⟩ := hp p h
    obtain ⟨_,qu,qp⟩ := hp q k
    exact (H p pb q hl pp qp (qu.trans hu)
      (multiply_scale pu qu (by decide)) hn).imp And.right And.right
  have D : 2^(598*t) ≤ #(Q.filter fun q => c n2 q < 4) := by
    refine large_class ht (by decide : 1 ≤ 598) (by decide : 1100+45 < 598+598)
      (fun p h => (hq p h).2.2) hQ hU _ ?_
    intro p h q k hl hn
    obtain ⟨pb,pu,pp⟩ := hq p h
    obtain ⟨_,qu,qp⟩ := hq q k
    exact (F p (by omega) q hl pp qp qu
      (multiply_scale pu qu (by decide)) hn).imp And.left And.left
  have cross (p : ℕ) (h : p ∈ P.filter (fun p => 4 ≤ c n1 p))
      (q : ℕ) (k : q ∈ Q.filter (fun q => c n2 q < 4)) : p < q :=
    lt_of_le_of_lt (hp p (mem_filter.mp h).1).2.1 (hq q (mem_filter.mp k).1).1
  obtain ⟨p,h,q,k,hn⟩ := fresh_cross ht (by decide : 900+45 < 398+598)
    (fun p h => (hp p (mem_filter.mp h).1).2.2)
    (fun q k => (hq q (mem_filter.mp k).1).2.2) cross A D hT
  have hl := cross p h q k
  obtain ⟨h,hc1⟩ := mem_filter.mp h
  obtain ⟨k,hc2⟩ := mem_filter.mp k
  obtain ⟨pb,pu,pp⟩ := hp p h
  obtain ⟨_,qu,qp⟩ := hq q k
  have := G p pb q hl pp qp qu (multiply_scale pu qu (by decide)) hn
  omega

theorem seven_recurs (h35 : ∀ d, 3 ≤ d → d ≤ 5 → {i : ℕ | a i = d}.Infinite) :
    {i : ℕ | a i = 7}.Infinite := by
  intro h7
  have h11 := eleven_unavoidable hc h35 h7
  obtain ⟨b,hb⟩ := eventually_atTop.1 (prime_cap hc (r:=4) h7)
  obtain ⟨z,hz⟩ := eventually_atTop.1 (cap_four_block hc h35 h7 h11)
  let B := b+z+5
  obtain ⟨t,hf,ht'⟩ := ((three_fast hc h35 h7).and (eventually_ge_atTop (B+10000))).exists
  obtain ⟨n,hn⟩ := clock_exact hc (h35 3 le_rfl (by decide)) (2^(600*t))
  obtain ⟨m,hm⟩ := clock_exact hc h11 (2^(400*t))
  have cap (p : ℕ) (h : B ≤ p) := hb p (by unfold B at h;omega)
  have hcnt : 2^(650*t) ≤ c m 11 := by
    apply many_forced hc (by omega) (by omega : B ≤ t) hn cap
    intro p hpb q hl hu hp hq he
    have := Nat.le_mul_of_pos_right p hq.pos
    have hs := hf 580 (by decide) (by decide) n hn.ge
    refine force_eleven hc hp hq (by unfold B at hpb;omega) hl h35 h11 ?_
      (hu.trans hm.ge) he (cap p hpb hp) (cap q (by omega) hq)
      (hz _ (by unfold B at hpb;omega))
    intro d hd hu'
    exact hu.trans ((Nat.pow_le_pow_right (by decide) (by omega : 400*t ≤ 580*t)).trans
      (hs d hd hu'))
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2)
    (show 400*t < 650*t by omega)).not_ge (hcnt.trans hm.le)

end Counts
end DividendVisits

theorem DividendVisits.through_seven (h : OMA.R_oeis_a384336_R1.H1) :
    ∀ d, 3 ≤ d → d ≤ 7 → {i : ℕ | a i = d}.Infinite := by
  have hr := DividendVisits.through_six h
  have h7 := DividendVisits.seven_recurs
    (c:=fun n v => ((List.range n).map a).count v) (fun _ _ => rfl)
    (fun d hl hu => hr d hl (by omega))
  intro d hl hu
  rcases hu.eq_or_lt with rfl|hlt
  · exact h7
  · exact hr d hl (by omega)

namespace OMA.R_oeis_a384336_R1_H2_R2

/-- Beyond each recurring prime from seven on, escape the multiples of
all labels between three and that prime. The witness can be composite. -/
def H1 : Prop := ∀ p : ℕ, Nat.Prime p → 7 ≤ p → {i : ℕ | a i = p}.Infinite →
    ∃ v : ℕ, p < v ∧ {i : ℕ | a i = v}.Infinite ∧
      ∀ d : ℕ, 3 ≤ d → d ≤ p → ¬ d ∣ v

/-- A recurring composite with no divisor between three and seven has
a smaller recurring divisor. This rules out a composite with only
transient proper divisors as a new independent list. -/
def H2 : Prop := ∀ v : ℕ, 7 < v → ¬Nat.Prime v →
    (∀ d : ℕ, 3 ≤ d → d ≤ 7 → ¬ d ∣ v) → {i : ℕ | a i = v}.Infinite →
    ∃ d : ℕ, d ∣ v ∧ 3 ≤ d ∧ d < v ∧ {i : ℕ | a i = d}.Infinite

theorem next_prime (escape : H1) (descent : H2)
    {p : ℕ} (hp : Nat.Prime p) (h7 : 7 ≤ p) (hr : {i : ℕ | a i = p}.Infinite) :
    ∃ q : ℕ, p < q ∧ Nat.Prime q ∧ {i : ℕ | a i = q}.Infinite := by
  classical
  have he := escape p hp h7 hr
  let v := Nat.find he
  obtain ⟨hl,hu,hd⟩ := Nat.find_spec he
  refine ⟨v,hl,?_,hu⟩
  by_contra hn
  obtain ⟨d,hvd,h3,hlt,hrec⟩ := descent v (h7.trans_lt hl) hn
    (fun d hd' h => hd d hd' (h.trans h7)) hu
  have hp' : p < d := lt_of_not_ge (fun h => hd d h3 h hvd)
  exact (Nat.find_min he hlt) ⟨hp',hrec,fun u hu hpu h => hd u hu hpu (h.trans hvd)⟩

theorem main : H1 → H2 → OMA.R_oeis_a384336_R1.H2 := by
  intro escape descent r hr
  by_contra bad
  have h3 : {i : ℕ | a i = 3}.Infinite := by
    refine ranked_successor 0 ?_
    apply Set.Infinite.mono _ bad
    rintro p ⟨hp,ho,⟨n,hn⟩,_⟩
    exact ⟨hp,ho,n,by omega⟩
  have h7 := DividendVisits.through_seven ⟨3,h3⟩ 7 (by decide) le_rfl
  have unb (L : ℕ) : ∃ p : ℕ, L+7 ≤ p ∧ Nat.Prime p ∧ {i : ℕ | a i = p}.Infinite := by
    induction L with
    | zero => exact ⟨7,by decide,by decide,h7⟩
    | succ k ih =>
      obtain ⟨p,hp,pr,rec⟩ := ih
      obtain ⟨q,hq,qr,qrec⟩ := next_prime escape descent pr (by omega) rec
      exact ⟨q,by omega,qr,qrec⟩
  have all (v : ℕ) (hv : 3 ≤ v) : {i : ℕ | a i = v}.Infinite := by
    have hh : {p : ℕ | Nat.Prime p ∧ 2 < p ∧
        ∃ n, v-3 < ((List.range n).map a).count p}.Infinite := by
      apply Set.infinite_of_forall_exists_gt
      intro L
      obtain ⟨p,hp,pr,rec⟩ := unb L
      obtain ⟨n,hn⟩ := DividendVisits.clock_exact
        (c:=fun n v => ((List.range n).map a).count v) (fun _ _ => rfl) rec v
      exact ⟨p,⟨pr,by omega,n,by omega⟩,by omega⟩
    have := ranked_successor (v-3) hh
    rwa [Nat.sub_add_cancel hv] at this
  obtain ⟨p,_,ho,_,hcap⟩ := Set.Infinite.nonempty bad
  obtain ⟨n,hn⟩ := DividendVisits.clock_exact
    (c:=fun n v => ((List.range n).map a).count v) (fun _ _ => rfl) (all p (by omega)) (r+1)
  have := hcap n
  omega

/-- Both new requirements are necessary as well. -/
theorem converse (h : OMA.R_oeis_a384336_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro p _ h7 hp
    obtain ⟨q,hq,pr⟩ := Nat.exists_infinite_primes (p+1)
    refine ⟨q,by omega,OMA.R_oeis_a384336_R1.main ⟨p,hp⟩ h q (by omega),?_⟩
    intro d hd hu he
    rcases (Nat.dvd_prime pr).mp he with he|he <;> omega
  · intro v hv hnp _ rec
    have all := OMA.R_oeis_a384336_R1.main ⟨v,rec⟩ h
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
    have h1 := hp.two_le
    have h2 : 2 ≤ k := by
      by_contra! h
      interval_cases k
      · simp at hk;omega
      · rw [mul_one] at hk;exact hnp (hk.symm ▸ hp)
    by_cases h3 : 3 ≤ p
    · exact ⟨p,⟨k,hk⟩,h3,by nlinarith,all p h3⟩
    have hk3 : 3 ≤ k := by nlinarith
    exact ⟨k,⟨p,hk.trans (Nat.mul_comm _ _)⟩,hk3,by nlinarith,all k hk3⟩

end OMA.R_oeis_a384336_R1_H2_R2
