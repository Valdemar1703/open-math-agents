import Mathlib

set_option autoImplicit false

/-!
# Independent digit tests on repeated rises in a greedy decimal walk

Valdemar1703 with Codex (GPT-6.3 Astra), December 2026.
The greedy decimal walk of Eric Angelini, OEIS A261725
https://oeis.org/A261725

Adj is Sudharsan Rajendiran's formulation at Left to Solve. Scan is the
finite walk from @a458312's reduction oeis-a261725.R2, specialized to a
power of ten. Two arithmetic lemmas below follow @a458312's proof of H1.
For the leading drop see also @perturbedmuffin's desk note 466805.

The main result is DecimalRises.repeated_rises. The two ingredients
DecimalGrowth.scan_growth and DecimalPatterns.projection are independent
of each other. The argument does not assume or prove surjectivity.
-/

namespace DecimalGrowth
open Finset
open scoped Classical

/-- `x` and `y` differ by a power of 10 with no carry. -/
def Adj (x y : ℕ) : Prop :=
  ∃ k : ℕ, (y = x + 10 ^ k ∧ (x / 10 ^ k) % 10 ≠ 9) ∨ (x = y + 10 ^ k ∧ (y / 10 ^ k) % 10 ≠ 9)

def Scan (d : ℕ) (u : ℕ → ℕ) (L : ℕ) : Prop :=
  (∀ i ≤ L, u i < 10^d) ∧
  (∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) ∧
  (∀ i < L, Adj (u i) (u (i+1))) ∧
  ∀ i ≤ L, ∀ y < 10^d, Adj (u i) y → (∀ j ≤ i, u j ≠ y) →
    i < L ∧ u (i+1) ≤ y

def dig (x i : ℕ) : ℕ := x / 10^i % 10

def mass (d s x : ℕ) : ℕ := ∑ i ∈ Ico s d, dig x i

def wt (d s x : ℕ) : ℚ := (10/9:ℚ)^s * 4^(mass d s x)

def Step (x y i : ℕ) : Prop := y = x + 10^i ∧ dig x i ≠ 9

variable {x y i j s r d L n m z : ℕ} {u p : ℕ → ℕ}

/- The next two digit facts are adapted from @a458312's
   proof of oeis-a261725.R2.H1. -/
lemma same_digit {j k : ℕ} (hj : j < k) (x : ℕ) :
    (10^k+x) / 10^j % 10 = x / 10^j % 10 := by
  obtain ⟨r, hr⟩ := pow_dvd_pow (10:ℕ) (show j+1 ≤ k by omega)
  rw [hr,pow_succ,mul_assoc,add_comm, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_mod_self_left]

lemma digit_bound {k j x : ℕ} (hx : x < 10^k) (hj : j < k) :
    x + 10^j < 10^k ∨ x / 10^j % 10 = 9 := by
  obtain ⟨r,hr⟩ := pow_dvd_pow (10:ℕ) (show j+1 ≤ k by omega)
  rw [hr,pow_succ,mul_assoc] at hx ⊢
  have hb : 0 < (10:ℕ)^j := by positivity
  have hdiv := (Nat.div_lt_iff_lt_mul hb).mpr (show x < (10*r)*10^j by rwa [mul_comm])
  by_cases h : x/10^j+1 < 10*r
  · left
    rw [mul_comm,← Nat.div_lt_iff_lt_mul hb, Nat.add_div_right _ hb]
    exact h
  right
  omega

lemma step_digit (h : Step x y i) : dig y i = dig x i + 1 := by
  rcases h with ⟨rfl,h⟩
  unfold dig at *
  rw [Nat.add_div_right _ (by positivity)]
  omega

lemma step_other (h : Step x y i) (hj : j ≠ i) : dig y j = dig x j := by
  rcases h with ⟨rfl,h⟩
  unfold dig at *
  rcases hj.lt_or_gt with hj|hj
  · rw [add_comm, same_digit hj]
  obtain ⟨r, hr⟩ := pow_dvd_pow (10:ℕ) (show i + 1 ≤ j by omega)
  rw [hr, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x,
    pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x, Nat.add_div_right _ (by positivity)]
  have he : (x/10^i+1)/10 = x/10^i/10 := by omega
  rw [he]

lemma step_down (h : dig x i ≠ 0) : ∃ y, Step y x i := by
  have hp : (0:ℕ) < 10^i := by positivity
  have hb : 10^i ≤ x := by
    by_contra! h'
    exact h (by rw [dig, Nat.div_eq_of_lt h'])
  let y := x-10^i
  have he : x = y+10^i := (Nat.sub_add_cancel hb).symm
  refine ⟨y, he, ?_⟩
  rw [he, dig, Nat.add_div_right _ hp] at h
  unfold dig
  omega

lemma step_small (h : Step x y i) (hy : y < 10^d) : i < d := by
  by_contra! hi
  have := Nat.pow_le_pow_right (by decide : 0 < 10) hi
  have := h.1
  omega

lemma step_lt (h : Step x y i) : x < y := h.1.symm ▸ Nat.lt_add_of_pos_right (by positivity)

lemma mass_step (h : Step x y i) (hi : i < d) (s : ℕ) :
    mass d s y = mass d s x + if s ≤ i then 1 else 0 := by
  unfold mass
  calc
    _ = ∑ j ∈ Ico s d, (dig x j + if i = j then 1 else 0) := by
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : i = j
      · subst j
        rw [if_pos rfl, step_digit h]
      rw [if_neg hj, add_zero, step_other h (Ne.symm hj)]
    _ = _ := by simp [sum_add_distrib, hi]

lemma mass_left (hs : s < d) (x : ℕ) : mass d s x = dig x s + mass d (s+1) x := by
  unfold mass
  rw [← sum_eq_sum_Ico_succ_bot hs]

lemma wt_pos (d s x : ℕ) : 0 < wt d s x := by unfold wt; positivity

lemma wt_step (h : Step x y i) (hi : i < d) (s : ℕ) :
    wt d s y = if s ≤ i then 4 * wt d s x else wt d s x := by
  unfold wt
  rw [mass_step h hi]
  split
  · rw [pow_succ]
    ring
  · rw [add_zero]

lemma smaller {x : ℕ} (h : x ≠ 0) : ∃ y < x, Adj x y := by
  let i := Nat.log 10 x
  have hh : x < 10^(i+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hp : (0:ℕ) < 10^i := by positivity
  have h1 : 1 ≤ x / 10^i := (Nat.le_div_iff_mul_le hp).mpr (by
    rw [one_mul]; exact Nat.pow_log_le_self _ h)
  have h2 : x / 10^i < 10 := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [mul_comm]; exact hh)
  obtain ⟨y,hy⟩ := step_down (show dig x i ≠ 0 by unfold dig; omega)
  exact ⟨y,step_lt hy,i,Or.inr hy⟩

lemma before_zero (hu : Scan d u L) (hn : n ≤ L) (hz : ∀ j < n, u j ≠ 0) :
    (∀ j < n, u n < u j) ∧ mass d 0 (u n) + n = mass d 0 (u 0) := by
  induction n with
  | zero => exact ⟨by simp, rfl⟩
  | succ n ih =>
    obtain ⟨down,hs⟩ := ih (by omega) fun j hj => hz j (by omega)
    obtain ⟨y,hy,hadj⟩ := smaller (hz n (by omega))
    have hav : ∀ j ≤ n, u j ≠ y := by
      intro j hj
      rcases hj.eq_or_lt with rfl|h
      · omega
      exact (hy.trans (down j h)).ne'
    have hlt : u (n+1) < u n := lt_of_le_of_lt (hu.2.2.2 n (by omega) y
      (hy.trans (hu.1 n (by omega))) hadj hav).2 hy
    refine ⟨fun j hj => ?_, ?_⟩
    · rcases (show j ≤ n by omega).eq_or_lt with rfl|hj
      · exact hlt
      exact hlt.trans (down j hj)
    obtain ⟨i,hi⟩ := hu.2.2.1 n hn
    rcases hi with h|h
    · exact (hlt.asymm (step_lt (show Step (u n) (u (n+1)) i from h))).elim
    have h' : Step (u (n+1)) (u n) i := h
    have hm := mass_step h' (step_small h' (hu.1 n (by omega))) 0
    rw [if_pos (Nat.zero_le _)] at hm
    omega

lemma scan_zero (hu : Scan d u L) :
    ∃ z ≤ L, u z = 0 ∧ ∀ j < z, u j ≠ 0 := by
  have hzero : ∃ i, i ≤ L ∧ u i = 0 := by
    by_contra! h
    obtain ⟨y,hy,ha⟩ := smaller (h L le_rfl)
    have hd := (before_zero hu le_rfl fun j hj => h j (by omega)).1
    have hu' := hu.2.2.2 L le_rfl y (hy.trans (hu.1 L le_rfl)) ha
    apply lt_irrefl L
    refine (hu' ?_).1
    intro j hj
    rcases hj.eq_or_lt with rfl|h'
    · exact hy.ne'
    exact (hy.trans (hd j h')).ne'
  obtain ⟨hz,h⟩ := Nat.find_spec hzero
  exact ⟨_,hz,h,fun j hj hj' => Nat.find_min hzero hj ⟨by omega,hj'⟩⟩

/-- A terminal vertex counts as the source of a rise in a fresh digit. -/
def Rises (u : ℕ → ℕ) (L n : ℕ) : Prop := n = L ∨ u n < u (n+1)

noncomputable def ups (u : ℕ → ℕ) (z L : ℕ) :=
  (Ico z (L+1)).filter (Rises u L)

noncomputable def downs (u : ℕ → ℕ) (z L : ℕ) :=
  (Ico z (L+1)).filter (fun n => ¬ Rises u L n)

def Moves (d : ℕ) (u : ℕ → ℕ) (L : ℕ) (p : ℕ → ℕ) : Prop :=
  p L = d ∧ ∀ n < L,
    Step (u n) (u (n+1)) (p n) ∨ Step (u (n+1)) (u n) (p n)

lemma coordinates (hu : Scan d u L) : ∃ p, Moves d u L p := by
  have h : ∀ n, ∃ i, (n = L → i = d) ∧ (n < L →
      Step (u n) (u (n+1)) i ∨ Step (u (n+1)) (u n) i) := by
    intro n
    by_cases hn : n < L
    · obtain ⟨i,hi⟩ := hu.2.2.1 n hn
      exact ⟨i,fun h => (hn.ne h).elim,fun _ => hi⟩
    exact ⟨d,fun _ => rfl,fun h => (hn h).elim⟩
  choose p hp h' using h
  exact ⟨p,hp L rfl,h'⟩

lemma rise_step (hp : Moves d u L p) (hn : n < L) (hr : Rises u L n) :
    Step (u n) (u (n+1)) (p n) := by
  rcases hp.2 n hn with h|h
  · exact h
  have := step_lt h
  unfold Rises at hr
  omega

lemma height_le (hu : Scan d u L) (hp : Moves d u L p) (hn : n ≤ L) : p n ≤ d := by
  rcases hn.eq_or_lt with rfl|h
  · exact hp.1.le
  rcases hp.2 n h with he|he
  · exact (step_small he (hu.1 _ h)).le
  exact (step_small he (hu.1 _ h.le)).le

lemma premark_unique (hu : Scan d u L) (hz : z ≤ L) (he : ∀ k < z, u k ≠ 0)
    (hi : i < z) (hj : j < z) (hm : mass d 0 (u i) = mass d 0 (u j)) : i = j := by
  have ha := (before_zero hu (n := i) (by omega) fun k hk => he k (by omega)).2
  have hb := (before_zero hu (n := j) (by omega) fun k hk => he k (by omega)).2
  omega

def pay (d : ℕ) (u p : ℕ → ℕ) (s n : ℕ) : ℚ :=
  if s ≤ p n then wt d s (u n) else 0

lemma pay_nonneg (d : ℕ) (u p : ℕ → ℕ) (s n : ℕ) : 0 ≤ pay d u p s n := by
  unfold pay
  split
  · exact (wt_pos ..).le
  exact le_rfl

lemma difference (hu : Scan d u L) (hp : Moves d u L p) (hn : n < L) (s : ℕ) :
    wt d s (u (n+1)) - wt d s (u n) =
    3 * (if Rises u L n then pay d u p s n else 0) -
    3/4 * (if ¬ Rises u L n then pay d u p s n else 0) := by
  unfold pay
  rcases hp.2 n hn with h|h
  · have hr : Rises u L n := Or.inr (step_lt h)
    rw [if_pos hr, if_neg (not_not.mpr hr), wt_step h (step_small h (hu.1 _ hn))]
    split <;> ring
  have hr : ¬ Rises u L n := not_or.mpr ⟨hn.ne, (step_lt h).not_gt⟩
  rw [if_neg hr, if_pos hr, wt_step h (step_small h (hu.1 _ hn.le))]
  split <;> ring

lemma flux (hu : Scan d u L) (hp : Moves d u L p) (hz : z ≤ L) (he : u z = 0) (s : ℕ) :
    (∑ n ∈ downs u z L, pay d u p s n) ≤ 4 * ∑ n ∈ ups u z L, pay d u p s n := by
  have hbase : wt d s (u z) ≤ wt d s (u L) := by
    rw [he]
    unfold wt
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h0 : mass d s 0 = 0 := by simp [mass, dig]
    rw [h0, pow_zero]
    exact one_le_pow₀ (by norm_num)
  have heq := sum_congr (s₁ := Ico z L) rfl fun n hn =>
    difference hu hp (mem_Ico.mp hn).2 s
  rw [sum_Ico_sub (fun n => wt d s (u n)) hz, sum_sub_distrib,
      ← mul_sum, ← mul_sum] at heq
  unfold downs ups
  rw [sum_filter, sum_filter, sum_Ico_succ_top hz, sum_Ico_succ_top hz]
  have hr : Rises u L L := Or.inl rfl
  rw [if_neg (not_not.mpr hr), if_pos hr]
  linarith only [hbase, heq, pay_nonneg d u p s L]

lemma of_up (h : n ∈ ups u z L) : z ≤ n ∧ n ≤ L ∧ Rises u L n := by
  obtain ⟨h0,h1⟩ := mem_filter.mp h
  obtain ⟨h2,h3⟩ := mem_Ico.mp h0
  exact ⟨h2, Nat.le_of_lt_succ h3, h1⟩

lemma used_before (hu : Scan d u L) (hp : Moves d u L p)
    (hn : n ∈ ups u z L) (hy : y < 10^d) (ha : Adj (u n) y)
    (hne : y ≠ u n) (hlt : y < u n + 10^(p n)) : ∃ m < n, u m = y := by
  obtain ⟨_,hb,hr⟩ := of_up hn
  by_contra! h
  have ha' : ∀ j ≤ n, u j ≠ y := by
    intro j hj
    rcases hj.eq_or_lt with rfl|hj
    · exact hne.symm
    exact h j hj
  obtain ⟨hj,hj'⟩ := hu.2.2.2 n hb y hy ha ha'
  have := (rise_step hp hj hr).1
  omega

lemma earlier_low (hu : Scan d u L) (hp : Moves d u L p)
    (hn : n ∈ ups u z L) (hy : Step y (u n) i) : ∃ m < n, u m = y := by
  have h := step_lt hy
  exact used_before hu hp hn (h.trans (hu.1 n (of_up hn).2.1))
    ⟨i,Or.inr hy⟩ h.ne (h.trans_le (Nat.le_add_right ..))

lemma earlier_high (hu : Scan d u L) (hp : Moves d u L p)
    (hn : n ∈ ups u z L) (hi : i < p n) (hz : dig (u n) i = 0) :
    ∃ m < n, Step (u n) (u m) i := by
  have hb := (of_up hn).2.1
  have hi' := hi.trans_le (height_le hu hp hb)
  have he : u n / 10^i % 10 ≠ 9 := by unfold dig at hz; omega
  have hy := (digit_bound (hu.1 _ hb) hi').resolve_right he
  have h' : Step (u n) (u n + 10^i) i := ⟨rfl,he⟩
  obtain ⟨m,hm,hm'⟩ := used_before hu hp hn hy ⟨i,Or.inl h'⟩ (step_lt h').ne'
    (Nat.add_lt_add_left (Nat.pow_lt_pow_right (by decide : 1 < 10) hi) _)
  exact ⟨m,hm,hm' ▸ h'⟩

lemma forced_drop (hu : Scan d u L) (hp : Moves d u L p) (hzn : z ≤ m)
    (hm : m < n) (hn : n ≤ L) (he : Step (u n) (u m) i) :
    m ∈ downs u z L ∧ i ≤ p m := by
  have hb : m < L := by omega
  have ha : ∀ k ≤ m, u k ≠ u n := by
    intro k hk hk'
    have := hu.2.1 k (by omega) n hn hk'
    omega
  have hnext := (hu.2.2.2 m hb.le (u n) (hu.1 _ hn) ⟨i,Or.inr he⟩ ha).2
  have hlt := step_lt he
  have hr : ¬ Rises u L m := by unfold Rises; omega
  refine ⟨mem_filter.mpr ⟨mem_Ico.mpr ⟨hzn,by omega⟩,hr⟩,?_⟩
  rcases hp.2 m hb with h|h
  · exact (hr (Or.inr (step_lt h))).elim
  have := h.1
  have := he.1
  by_contra! h'
  have := Nat.pow_lt_pow_right (by decide : 1 < 10) h'
  omega

/-- At these scales the rise has three cheaper candidates. -/
def Gap (x s i : ℕ) : Prop :=
  s + 2 < i ∧ ∀ j ∈ Ico s (s+3), dig x j = 0

def Link (x y s : ℕ) : Prop := ∃ i ∈ Ico s (s+3), Step x y i

lemma link_unique {a b : ℕ} (ha : Gap a s i) (hb : Gap b s j)
    (ha' : Link a y s) (hb' : Link b y s) : a = b := by
  obtain ⟨r,hr,he⟩ := ha'
  obtain ⟨t,ht,he'⟩ := hb'
  have hrt : r = t := by
    by_contra h
    have hu := step_other he' h
    rw [hb.2 _ hr, step_digit he, ha.2 _ hr] at hu
    omega
  subst t
  exact Nat.add_right_cancel (he.1.symm.trans he'.1)

lemma link_exists (hu : Scan d u L) (hp : Moves d u L p) (hz : z ≤ L)
    (he : ∀ k < z, u k ≠ 0) (hn : n ∈ ups u z L) (hg : Gap (u n) s (p n)) :
    ∃ a ∈ downs u z L, ∃ b ∈ downs u z L, a ≠ b ∧
      Link (u n) (u a) s ∧ Link (u n) (u b) s ∧ s ≤ p a ∧ s ≤ p b := by
  have hb := (of_up hn).2.1
  have hall : ∀ j ∈ Ico s (s+3), ∃ m < n, Step (u n) (u m) j := by
    intro j hj
    have := hg.1
    have := mem_Ico.mp hj
    exact earlier_high hu hp hn (by omega) (hg.2 _ hj)
  choose! q hq hq' using hall
  have hnq : ∀ j ∈ Ico s (s+3), ∀ k ∈ Ico s (s+3), j ≠ k → q j ≠ q k := by
    intro j hj k hk hjk h
    have ea := (hq' j hj).1
    rw [h, (hq' k hk).1] at ea
    exact hjk ((pow_right_strictMono₀ (by decide : 1 < (10:ℕ))).injective
      (Nat.add_left_cancel ea.symm))
  have hone : ∀ j ∈ Ico s (s+3), ∀ k ∈ Ico s (s+3), j ≠ k → z ≤ q j ∨ z ≤ q k := by
    intro j hj k hk hjk
    by_contra! h
    apply hnq j hj k hk hjk
    refine premark_unique hu hz he h.1 h.2 ?_
    have hj' := hq' j hj
    have hk' := hq' k hk
    rw [mass_step hj' (step_small hj' (hu.1 _ (by omega))),
        mass_step hk' (step_small hk' (hu.1 _ (by omega))), if_pos (Nat.zero_le _),
        if_pos (Nat.zero_le _)]
  have htwo : ∃ j ∈ Ico s (s+3), ∃ k ∈ Ico s (s+3), j ≠ k ∧ z ≤ q j ∧ z ≤ q k := by
    have h0 : s ∈ Ico s (s+3) := by simp
    have h1 : s+1 ∈ Ico s (s+3) := by simp
    have h2 : s+2 ∈ Ico s (s+3) := by simp
    by_cases h : z ≤ q s
    · rcases hone _ h1 _ h2 (by omega) with ha|ha
      · exact ⟨_,h0,_,h1,by omega,h,ha⟩
      exact ⟨_,h0,_,h2,by omega,h,ha⟩
    exact ⟨_,h1,_,h2,by omega,(hone _ h0 _ h1 (by omega)).resolve_left h,
      (hone _ h0 _ h2 (by omega)).resolve_left h⟩
  obtain ⟨j,hj,k,hk,hjk,hj',hk'⟩ := htwo
  obtain ⟨ma,la⟩ := forced_drop hu hp hj' (hq j hj) hb (hq' j hj)
  obtain ⟨mb,lb⟩ := forced_drop hu hp hk' (hq k hk) hb (hq' k hk)
  exact ⟨_,ma,_,mb,hnq j hj k hk hjk,⟨j,hj,hq' j hj⟩,⟨k,hk,hq' k hk⟩,
    (mem_Ico.mp hj).1.trans la, (mem_Ico.mp hk).1.trans lb⟩

/-- A column with at most one nonzero entry. -/
lemma sparse_col (A : Finset ℕ) (f : ℕ → ℚ) (b : ℚ) (hb : 0 ≤ b)
    (hmax : ∀ n ∈ A, f n ≠ 0 → f n ≤ b)
    (hone : ∀ n ∈ A, ∀ m ∈ A, f n ≠ 0 → f m ≠ 0 → n = m) : ∑ n ∈ A, f n ≤ b := by
  by_cases h : ∃ n ∈ A, f n ≠ 0
  · obtain ⟨n,hn,hn'⟩ := h
    rw [sum_eq_single_of_mem n hn fun m hm hmn =>
      Classical.byContradiction fun hm' => hmn (hone m hm n hn hm' hn')]
    exact hmax _ hn hn'
  push Not at h
  rw [sum_eq_zero h]
  exact hb

noncomputable def fee (d : ℕ) (u p : ℕ → ℕ) (s n m : ℕ) : ℚ :=
  if Gap (u n) s (p n) ∧ Link (u n) (u m) s then pay d u p s m else 0

noncomputable def freeWt (d : ℕ) (u p : ℕ → ℕ) (s n : ℕ) : ℚ :=
  if Gap (u n) s (p n) then wt d s (u n) else 0

lemma link_fee (hu : Scan d u L) (hm : m ∈ downs u z L)
    (hg : Gap (u n) s (p n)) (hl : Link (u n) (u m) s) (hs : s ≤ p m) :
    fee d u p s n m = 4 * wt d s (u n) := by
  rw [fee, if_pos ⟨hg,hl⟩, pay, if_pos hs]
  obtain ⟨i,hi,he⟩ := hl
  have hb : m < L+1 := (mem_Ico.mp (mem_filter.mp hm).1).2
  rw [wt_step he (step_small he (hu.1 _ (by omega))), if_pos (mem_Ico.mp hi).1]

lemma fee_row (hu : Scan d u L) (hp : Moves d u L p) (hz : z ≤ L)
    (he : ∀ k < z, u k ≠ 0) (hn : n ∈ ups u z L) (s : ℕ) :
    8 * freeWt d u p s n ≤ ∑ m ∈ downs u z L, fee d u p s n m := by
  have hnn : ∀ m, 0 ≤ fee d u p s n m := by
    intro m
    unfold fee
    split
    · exact pay_nonneg ..
    exact le_rfl
  by_cases hg : Gap (u n) s (p n)
  · obtain ⟨a,ma,b,mb,hab,la,lb,ha,hb⟩ := link_exists hu hp hz he hn hg
    have hsub : ({a,b} : Finset ℕ) ⊆ downs u z L := insert_subset ma (singleton_subset_iff.mpr mb)
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub fun m _ _ => hnn m)
    rw [sum_pair hab, link_fee hu ma hg la ha, link_fee hu mb hg lb hb, freeWt, if_pos hg]
    exact le_of_eq (by ring)
  rw [freeWt, if_neg hg, mul_zero]
  exact sum_nonneg fun m _ => hnn m

lemma fee_col (hu : Scan d u L) (p : ℕ → ℕ) (z s m : ℕ) :
    (∑ n ∈ ups u z L, fee d u p s n m) ≤ pay d u p s m := by
  apply sparse_col _ _ _ (pay_nonneg ..)
  · intro n _ _
    unfold fee
    split
    · exact le_rfl
    exact pay_nonneg ..
  intro a ha b hb ea eb
  have h : ∀ i, fee d u p s i m ≠ 0 → Gap (u i) s (p i) ∧ Link (u i) (u m) s := by
    intro i hi
    by_contra h'
    exact hi (if_neg h')
  exact hu.2.1 a (of_up ha).2.1 b (of_up hb).2.1
    (link_unique (h _ ea).1 (h _ eb).1 (h _ ea).2 (h _ eb).2)

lemma sparsity (hu : Scan d u L) (hp : Moves d u L p) (hz : z ≤ L)
    (h0 : u z = 0) (he : ∀ k < z, u k ≠ 0) (s : ℕ) :
    2 * (∑ n ∈ ups u z L, freeWt d u p s n) ≤ ∑ n ∈ ups u z L, pay d u p s n := by
  have h := sum_le_sum fun n hn => fee_row hu hp hz he hn s
  rw [← mul_sum, sum_comm] at h
  have hb := h.trans (sum_le_sum fun m _ => fee_col hu p z s m)
  linarith only [hb,flux hu hp hz h0 s]

def loss (d : ℕ) (u p : ℕ → ℕ) (s n : ℕ) : ℚ :=
  pay d u p s n - 9/10 * pay d u p (s+1) n

lemma loss_cases (hb : p n ≤ d) (u : ℕ → ℕ) (s : ℕ) :
    0 ≤ loss d u p s n ∧
    (3 * pay d u p s n ≤ 4 * loss d u p s n ∨
      (s < p n ∧ dig (u n) s = 0 ∧ pay d u p s n ≤ pay d u p (s+1) n)) := by
  by_cases hs : s < p n
  · have eq : pay d u p s n =
        9/10 * pay d u p (s+1) n * 4^(dig (u n) s) := by
      unfold pay wt
      rw [if_pos hs.le, if_pos (show s+1 ≤ p n from hs), mass_left (hs.trans_le hb),
          pow_add, pow_succ]
      ring
    have hn := pay_nonneg d u p (s+1) n
    unfold loss
    by_cases h : dig (u n) s = 0
    · rw [h,pow_zero] at eq
      exact ⟨by linarith only [eq],Or.inr ⟨hs,h,by linarith only [eq,hn]⟩⟩
    have hh : (4:ℚ) ≤ 4^(dig (u n) s) := le_self_pow₀ (by norm_num) h
    have hm := mul_le_mul_of_nonneg_left hh (show 0 ≤ 9/10 * pay d u p (s+1) n by positivity)
    exact ⟨by linarith only [hm,hn,eq],Or.inl (by linarith only [eq,hm])⟩
  have he : pay d u p (s+1) n = 0 := if_neg (by omega)
  unfold loss
  rw [he, mul_zero, sub_zero]
  have hn := pay_nonneg d u p s n
  exact ⟨hn,Or.inl (by linarith only [hn])⟩

lemma cover_three (hb : p n ≤ d) (u : ℕ → ℕ) (s : ℕ) :
    3 * pay d u p s n ≤ 3 * freeWt d u p s n +
      4 * (loss d u p s n + loss d u p (s+1) n + loss d u p (s+2) n) := by
  have hn : 0 ≤ freeWt d u p s n := by
    unfold freeWt
    split
    · exact (wt_pos ..).le
    exact le_rfl
  obtain ⟨h0,l0⟩ := loss_cases hb u s
  obtain ⟨h1,l1⟩ := loss_cases hb u (s+1)
  obtain ⟨h2,l2⟩ := loss_cases hb u (s+2)
  rcases l0 with h|⟨hs,e0,b0⟩
  · linarith only [h,hn,h1,h2]
  rcases l1 with h|⟨_,e1,b1⟩
  · linarith only [h,b0,hn,h0,h2]
  rcases l2 with h|⟨ht,e2,_⟩
  · linarith only [h,b0,b1,hn,h0,h1]
  have hg : Gap (u n) s (p n) := by
    refine ⟨ht,fun j hj => ?_⟩
    have := mem_Ico.mp hj
    rcases (by omega : j = s ∨ j = s+1 ∨ j = s+2) with rfl|rfl|rfl <;> assumption
  rw [freeWt, if_pos hg, pay, if_pos hs.le]
  linarith only [h0,h1,h2]

lemma shift_sum (f : ℕ → ℚ) (m : ℕ) :
    (∑ i ∈ range m, f (i+1)) + f 0 = ∑ i ∈ range m, f i + f m := by
  rw [← sum_range_succ', ← sum_range_succ]

lemma loss_total (hb : p n ≤ d) (u : ℕ → ℕ) :
    (∑ s ∈ range (d+1), loss d u p s n) ≤ wt d 0 (u n) +
      (1/10) * ∑ s ∈ range (d+1), pay d u p s n := by
  have h := shift_sum (fun s => pay d u p s n) (d+1)
  have he : pay d u p (d+1) n = 0 := if_neg (by omega)
  have h0 : pay d u p 0 n = wt d 0 (u n) := if_pos (Nat.zero_le _)
  rw [he,h0] at h
  have hp := wt_pos d 0 (u n)
  unfold loss
  rw [sum_sub_distrib, ← mul_sum]
  linarith only [h,hp]

lemma scale_total (hb : p n ≤ d) (u : ℕ → ℕ) :
    (∑ s ∈ range (d+1), pay d u p s n) ≤
      (∑ s ∈ range (d+1), freeWt d u p s n) + 4 * (wt d 0 (u n) +
      (1/10) * ∑ s ∈ range (d+1), pay d u p s n) := by
  have hs : ∀ s > d, loss d u p s n = 0 := by
    intro s h
    unfold loss pay
    rw [if_neg (by omega : ¬ s ≤ p n), if_neg (by omega : ¬ s+1 ≤ p n)]
    ring
  have h1 := shift_sum (fun s => loss d u p s n) (d+1)
  have h2 := shift_sum (fun s => loss d u p (s+1) n) (d+1)
  rw [hs (d+1) (by omega)] at h1
  rw [hs (d+2) (by omega)] at h2
  have ha := sum_le_sum (s := range (d+1)) fun s _ => cover_three hb u s
  rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, sum_add_distrib,
      sum_add_distrib] at ha
  linarith only [ha,h1,h2,(loss_cases hb u 0).1,(loss_cases hb u 1).1,loss_total hb u]

/-- Total weight of the rises must grow exponentially with the width. -/
theorem rises_growth (hu : Scan d u L) (hp : Moves d u L p) (hz : z ≤ L)
    (h0 : u z = 0) (he : ∀ k < z, u k ≠ 0) :
    (10/9:ℚ)^d ≤ 40 * ∑ n ∈ ups u z L, wt d 0 (u n) := by
  let R := range (d+1)
  have hc := sum_le_sum (s := ups u z L) fun n hn =>
    scale_total (height_le hu hp (of_up hn).2.1) u
  rw [sum_add_distrib, ← mul_sum, sum_add_distrib, ← mul_sum] at hc
  have hs := sum_le_sum (s := R) fun s _ => sparsity hu hp hz h0 he s
  rw [← mul_sum, sum_comm, sum_comm (s := R)] at hs
  have ht : (10/9:ℚ)^d ≤ ∑ n ∈ ups u z L, ∑ s ∈ R, pay d u p s n := by
    have hm : L ∈ ups u z L := mem_filter.mpr
      ⟨mem_Ico.mpr ⟨hz,by omega⟩,Or.inl rfl⟩
    have heq : pay d u p d L = (10/9:ℚ)^d := by
      rw [pay,if_pos hp.1.ge,wt]
      simp [mass]
    rw [← heq]
    exact (single_le_sum (f := fun s => pay d u p s L) (fun s _ => pay_nonneg ..)
      (show d ∈ R from mem_range.mpr (by omega))).trans
      (single_le_sum (f := fun n => ∑ s ∈ R, pay d u p s n)
        (fun _ _ => sum_nonneg fun _ _ => pay_nonneg ..) hm)
  unfold R at ht hs
  linarith only [hc,hs,ht]

lemma mass_budget (hu : Scan d u L) (hp : Moves d u L p) (hz : z ≤ L)
    (h0 : u z = 0) :
    (∑ n ∈ Ico z (L+1), wt d 0 (u n)) ≤ 5 * ∑ n ∈ ups u z L, wt d 0 (u n) := by
  have hf := flux hu hp hz h0 0
  simp only [pay, Nat.zero_le, if_true] at hf
  have ht := sum_filter_add_sum_filter_not (Ico z (L+1)) (Rises u L)
    (fun n => wt d 0 (u n))
  unfold ups downs at hf
  unfold ups
  linarith only [ht,hf]

/-! An entropy estimate without real logarithms. An edge across a digit cut
is part of a matching. Induct on the two sides. On whichever side has fewer
vertices the logarithmic budget drops by one. -/

variable {A B V : Finset ℕ}

noncomputable def edgeWt (d : ℕ) (u : ℕ → ℕ) (a b : ℕ) : ℚ :=
  if ∃ j, Step (u a) (u b) j then wt d 0 (u b) else 0

noncomputable def volume (d : ℕ) (u : ℕ → ℕ) (V : Finset ℕ) : ℚ :=
  ∑ a ∈ V, wt d 0 (u a)

noncomputable def edges (d : ℕ) (u : ℕ → ℕ) (A B : Finset ℕ) : ℚ :=
  ∑ a ∈ A, ∑ b ∈ B, edgeWt d u a b

lemma volume_nn (d : ℕ) (u : ℕ → ℕ) (V : Finset ℕ) : 0 ≤ volume d u V :=
  sum_nonneg fun _ _ => (wt_pos ..).le

lemma edge_nn (d : ℕ) (u : ℕ → ℕ) (a b : ℕ) : 0 ≤ edgeWt d u a b := by
  unfold edgeWt
  split
  · exact (wt_pos ..).le
  exact le_rfl

lemma crossed {a b : ℕ} (h : edgeWt d u a b ≠ 0) (hd : dig (u a) i ≠ dig (u b) i) :
    Step (u a) (u b) i := by
  have he : ∃ j, Step (u a) (u b) j := by
    by_contra ht
    exact h (if_neg ht)
  obtain ⟨j,hj⟩ := he
  by_cases ht : i = j
  · exact ht.symm ▸ hj
  exact (hd (step_other hj ht).symm).elim

lemma cut_edges {t : ℕ} (ha : ∀ a ∈ A, dig (u a) i ≤ t)
    (hb : ∀ b ∈ B, t < dig (u b) i)
    (hia : Set.InjOn u A) (hib : Set.InjOn u B)
    (hl : ∀ b ∈ B, u b < 10^d) :
    edges d u B A = 0 ∧ edges d u A B ≤ 4 * volume d u A ∧
    edges d u A B ≤ volume d u B := by
  have hh : ∀ a ∈ A, ∀ b ∈ B, edgeWt d u a b ≠ 0 → Step (u a) (u b) i :=
    fun a am b bm h => crossed h (ne_of_lt ((ha a am).trans_lt (hb b bm)))
  unfold edges volume
  refine ⟨?_,?_,?_⟩
  · refine sum_eq_zero fun b bm => sum_eq_zero fun a am => ?_
    by_contra h
    have := step_digit (crossed h (ne_of_gt ((ha a am).trans_lt (hb b bm))))
    have := ha a am
    have := hb b bm
    omega
  · rw [mul_sum]
    refine sum_le_sum fun a am => sparse_col _ _ _ (by have := wt_pos d 0 (u a); positivity) ?_ ?_
    · intro b bm h
      have he := hh a am b bm h
      rw [edgeWt, if_pos ⟨i,he⟩, wt_step he (step_small he (hl _ bm)),if_pos (Nat.zero_le _)]
    intro b bm c cm he hf
    exact hib bm cm ((hh a am b bm he).1.trans (hh a am c cm hf).1.symm)
  rw [sum_comm]
  refine sum_le_sum fun b bm => sparse_col _ _ _ (wt_pos ..).le ?_ ?_
  · intro a am h
    rw [edgeWt,if_pos ⟨i,hh a am b bm h⟩]
  intro a am c cm he hf
  exact hia am cm (Nat.add_right_cancel ((hh a am b bm he).1.symm.trans (hh c cm b bm hf).1))

lemma edge_union (d : ℕ) (u : ℕ → ℕ) (h : Disjoint A B) :
    edges d u (A ∪ B) (A ∪ B) = edges d u A A + edges d u A B +
      (edges d u B A + edges d u B B) := by
  simp only [edges, sum_union h, sum_add_distrib]

theorem edge_bound (V : Finset ℕ) (k : ℕ) (hc : V.card ≤ 2^k)
    (hi : Set.InjOn u V) (hb : ∀ a ∈ V, u a < 10^d) :
    edges d u V V ≤ 4 * (k:ℚ) * volume d u V := by
  induction V using Finset.strongInductionOn generalizing k with
  | _ V ih =>
    by_cases h : ∃ a ∈ V, ∃ b ∈ V, ∃ j, Step (u a) (u b) j
    · obtain ⟨x,hx,y,hy,j,hj⟩ := h
      let F := fun a => dig (u a) j ≤ dig (u x) j
      let A := V.filter F
      let B := V.filter fun a => ¬ F a
      have hxy : ¬ F y := by unfold F; rw [step_digit hj]; omega
      have hA : A ⊂ V := filter_ssubset.mpr ⟨y,hy,hxy⟩
      have hB : B ⊂ V := filter_ssubset.mpr ⟨x,hx,not_not.mpr (show F x from le_rfl)⟩
      have hd : Disjoint A B := disjoint_left.mpr fun _ ha hb' =>
        (mem_filter.mp hb').2 (mem_filter.mp ha).2
      have hv : V = A ∪ B := (filter_union_filter_not_eq F V).symm
      have hcard : A.card + B.card = V.card := card_filter_add_card_filter_not F
      have hia : Set.InjOn u A := hi.mono (show (A : Set ℕ) ⊆ V from fun _ hm => hA.1 hm)
      have hib : Set.InjOn u B := hi.mono (show (B : Set ℕ) ⊆ V from fun _ hm => hB.1 hm)
      have ha : ∀ a ∈ A, u a < 10^d := fun a hm => hb a (hA.1 hm)
      have hb' : ∀ b ∈ B, u b < 10^d := fun b hm => hb b (hB.1 hm)
      obtain ⟨hz,ea,eb⟩ := cut_edges (i := j) (t := dig (u x) j)
        (fun _ hm => (mem_filter.mp hm).2) (fun _ hm => lt_of_not_ge (mem_filter.mp hm).2)
        hia hib hb'
      have hvol : volume d u V = volume d u A + volume d u B := by
        unfold volume
        rw [hv,sum_union hd]
      have hca := card_lt_card hA
      have hcb := card_lt_card hB
      rw [hvol, hv, edge_union d u hd, hz]
      cases k with
      | zero => rw [pow_zero] at hc; omega
      | succ k =>
        have hka := ih A hA (k+1) (hca.le.trans hc) hia ha
        have hkb := ih B hB (k+1) (hcb.le.trans hc) hib hb'
        rw [pow_succ] at hc
        rcases (show A.card ≤ 2^k ∨ B.card ≤ 2^k by omega) with hk|hk
        · have hs := ih A hA k hk hia ha
          push_cast at hkb ⊢
          linarith only [ea,hs,hkb]
        have hs := ih B hB k hk hib hb'
        push_cast at hka ⊢
        linarith only [eb,hs,hka,volume_nn d u B]
    have hn : edges d u V V = 0 := by
      refine sum_eq_zero fun a ha => sum_eq_zero fun b hb' => ?_
      exact if_neg fun he => h ⟨a,ha,b,hb',he⟩
    rw [hn]
    exact mul_nonneg (by positivity) (volume_nn ..)

/-- Lower neighbors of a rise occur before it. At most one can be on the
initial descent, as those vertices have distinct digit sums. -/
lemma support_bound (hu : Scan d u L) (hp : Moves d u L p)
    (hz : z ≤ L) (he : ∀ k < z, u k ≠ 0) (hn : n ∈ ups u z L) :
    mass d 0 (u n) ≤ 9 * (((Ico z (L+1)).filter
      (fun a => ∃ j, Step (u a) (u n) j)).card + 1) := by
  let S := (Ico 0 d).filter fun j => dig (u n) j ≠ 0
  let A := (Ico z (L+1)).filter (fun a => ∃ j, Step (u a) (u n) j)
  have hc : mass d 0 (u n) ≤ 9 * S.card := by
    calc
      _ = ∑ j ∈ S, dig (u n) j := (sum_filter_of_ne fun _ _ h => h).symm
      _ ≤ ∑ _j ∈ S, 9 := sum_le_sum fun j _ => by unfold dig; omega
      _ = 9 * S.card := by rw [sum_const_nat (fun _ _ => rfl),mul_comm]
  have h : ∀ j ∈ S, ∃ a < n, Step (u a) (u n) j := by
    intro j hj
    obtain ⟨y,hy⟩ := step_down (mem_filter.mp hj).2
    obtain ⟨a,ha,ha'⟩ := earlier_low hu hp hn hy
    exact ⟨a,ha,ha' ▸ hy⟩
  choose! q hq hq' using h
  let f := fun j => if q j < z then n else q j
  have hb := (of_up hn).2.1
  have hf : Set.MapsTo f S (↑(insert n A) : Set ℕ) := by
    intro j hj
    have := hq j hj
    change f j ∈ insert n A
    unfold f
    split
    · exact mem_insert_self ..
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,j,hq' j hj⟩)
  have hfi : Set.InjOn f S := by
    intro j hj k hk heq
    have h1 := hq j hj
    have h2 := hq k hk
    have hqeq : q j = q k := by
      by_cases hjz : q j < z
      · have hkz : q k < z := by unfold f at heq; split_ifs at heq <;> omega
        apply premark_unique hu hz he hjz hkz
        have h3 := mass_step (hq' j hj) (step_small (hq' j hj) (hu.1 n hb)) 0
        have h4 := mass_step (hq' k hk) (step_small (hq' k hk) (hu.1 n hb)) 0
        simp only [Nat.zero_le, if_true] at h3 h4
        omega
      unfold f at heq
      split_ifs at heq <;> omega
    have ha := (hq' j hj).1
    rw [hqeq] at ha
    exact (pow_right_strictMono₀ (by decide : 1 < (10:ℕ))).injective
      (Nat.add_left_cancel (ha.symm.trans (hq' k hk).1))
  exact hc.trans (Nat.mul_le_mul_left 9 ((card_le_card_of_injOn f hf hfi).trans (card_insert_le n A)))

lemma rise_column (hu : Scan d u L) (hp : Moves d u L p)
    (hz : z ≤ L) (he : ∀ k < z, u k ≠ 0) (hn : n ∈ ups u z L) :
    (mass d 0 (u n) : ℚ) * wt d 0 (u n) ≤
    9 * ((∑ a ∈ Ico z (L+1), edgeWt d u a n) + wt d 0 (u n)) := by
  let A := (Ico z (L+1)).filter (fun a => ∃ j, Step (u a) (u n) j)
  have heq : (∑ a ∈ Ico z (L+1), edgeWt d u a n) = (A.card:ℚ) * wt d 0 (u n) := by
    unfold edgeWt
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hc : (mass d 0 (u n) : ℚ) ≤ 9 * ((A.card:ℚ) + 1) := by
    exact_mod_cast support_bound hu hp hz he hn
  rw [heq]
  linarith only [mul_le_mul_of_nonneg_right hc (wt_pos d 0 (u n)).le]

lemma average_mass (hu : Scan d u L) (hp : Moves d u L p)
    (hz : z ≤ L) (h0 : u z = 0) (he : ∀ t < z, u t ≠ 0) {k : ℕ} (hk : L+1 ≤ 2^k) :
    (∑ n ∈ ups u z L, (mass d 0 (u n) : ℚ) * wt d 0 (u n)) ≤
    (9 + 180 * (k:ℚ)) * volume d u (ups u z L) := by
  let V := Ico z (L+1)
  have hc : V.card ≤ 2^k := by rw [Nat.card_Ico]; omega
  have hb : ∀ n ∈ V, n ≤ L := fun n hn => Nat.le_of_lt_succ (mem_Ico.mp hn).2
  have hi : Set.InjOn u V := fun i h1 j h2 h => hu.2.1 i (hb _ h1) j (hb _ h2) h
  have ha := edge_bound V k hc hi fun n hn => hu.1 _ (hb _ hn)
  have hs := sum_le_sum (s := ups u z L) fun n hn => rise_column hu hp hz he hn
  rw [← mul_sum, sum_add_distrib] at hs
  have hsub : ups u z L ⊆ V := filter_subset _ _
  have hv : (∑ n ∈ ups u z L, ∑ a ∈ V, edgeWt d u a n) ≤ edges d u V V := by
    unfold edges
    rw [sum_comm (s := V) (t := V)]
    exact sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sum_nonneg fun _ _ => edge_nn ..
  have he' := (hv.trans ha).trans
    (mul_le_mul_of_nonneg_left (mass_budget hu hp hz h0) (by positivity))
  unfold V at he'
  unfold volume
  linarith only [hs,he']

lemma tail_bound (d x R : ℕ) :
    (R:ℚ) * wt d 0 x ≤ (R:ℚ) * 4^R + (mass d 0 x : ℚ) * wt d 0 x := by
  rcases le_total (mass d 0 x) R with h|h
  · have hh : wt d 0 x ≤ (4:ℚ)^R := by
      rw [wt,pow_zero,one_mul]
      exact pow_le_pow_right₀ (by norm_num) h
    exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_right (mul_nonneg (by positivity) (wt_pos ..).le))
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (wt_pos ..).le).trans
    (le_add_of_nonneg_left (by positivity))

theorem box_exp (hu : Scan d u L) {k : ℕ} (hk : L+1 ≤ 2^k) :
    (10/9:ℚ)^d ≤ 80 * (2:ℚ)^k * 4^(18 + 360*k) := by
  obtain ⟨z,hz,h0,he⟩ := scan_zero hu
  obtain ⟨p,hp⟩ := coordinates hu
  let R := 18 + 360*k
  let U := ups u z L
  have hc : U.card ≤ 2^k := by
    refine (card_filter_le _ _).trans ?_
    rw [Nat.card_Ico]
    omega
  have hh : (U.card:ℚ) ≤ (2:ℚ)^k := by exact_mod_cast hc
  have hr : 0 < (R:ℚ) := by unfold R; positivity
  have hcut := sum_le_sum (s := U) fun n _ => tail_bound d (u n) R
  rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul] at hcut
  have hav := average_mass hu hp hz h0 he hk
  have hv : volume d u U ≤ 2 * U.card * (4:ℚ)^R := by
    apply le_of_mul_le_mul_left _ hr
    change (∑ n ∈ U, (mass d 0 (u n) : ℚ) * wt d 0 (u n)) ≤
      (9 + 180 * (k:ℚ)) * volume d u U at hav
    unfold volume R at *
    push_cast at hcut ⊢
    linarith only [hcut,hav]
  calc
    _ ≤ 40 * volume d u U := rises_growth hu hp hz h0 he
    _ ≤ 40 * (2 * U.card * (4:ℚ)^R) := mul_le_mul_of_nonneg_left hv (by norm_num)
    _ = 80 * U.card * (4:ℚ)^R := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hh (by norm_num)) (by positivity)

lemma width_bound (hu : Scan d u L) {k : ℕ} (hk : L+1 ≤ 2^k) :
    d ≤ 7 * (43 + 721*k) := by
  have ha := box_exp hu hk
  have hb : (10/9:ℚ)^d ≤ 2^(43 + 721*k) := by
    calc
      _ ≤ 80 * (2:ℚ)^k * 4^(18 + 360*k) := ha
      _ ≤ (2:ℚ)^7 * 2^k * 4^(18 + 360*k) := by
        gcongr
        norm_num
      _ = _ := by
        rw [show (4:ℚ) = 2^2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
        congr 1
        omega
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp
  calc
    _ ≤ ((10/9:ℚ)^7)^d := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((10/9:ℚ)^d)^7 := by rw [← pow_mul, ← pow_mul,mul_comm]
    _ ≤ ((2:ℚ)^(43+721*k))^7 := pow_le_pow_left₀ (by positivity) hb _
    _ = _ := by rw [← pow_mul, mul_comm 7]

lemma positive_length (hu : Scan d u L) (hd : 0 < d) : 2 ≤ L+1 := by
  obtain ⟨z,hz,h0,_⟩ := scan_zero hu
  by_contra! h
  have hh : z = 0 := by omega
  subst z
  have h1 : 1 < 10^d := one_lt_pow₀ (by decide) hd.ne'
  have ha : Adj (u 0) 1 := by
    rw [h0]
    exact ⟨0,Or.inl ⟨rfl,by decide⟩⟩
  have := hu.2.2.2 0 hz 1 h1 ha fun j hj => by
    have hj0 : j = 0 := by omega
    rw [hj0,h0]
    decide
  omega

/-- Uniform in the starting point. The exponent is intentionally crude. -/
theorem scan_growth (hu : Scan d u L) : 2^d ≤ (L+1)^10395 := by
  by_cases hd : d = 0
  · rw [hd,pow_zero]
    exact one_le_pow₀ (Nat.le_add_left 1 L)
  let t := Nat.log 2 (L+1)
  have he : L+1 < 2^(t+1) := Nat.lt_pow_succ_log_self (by decide) _
  have ht : 1 ≤ t := by
    by_contra! h
    rw [show t = 0 by omega] at he
    have := positive_length hu (by omega)
    norm_num at he
    omega
  have hb := width_bound hu he.le
  have hdt : d ≤ 10395 * t := by omega
  have ht' : 2^t ≤ L+1 := Nat.pow_log_le_self _ (Nat.succ_ne_zero _)
  have main_bound (a : ℕ) (h : d ≤ a*t) : 2^d ≤ (L+1)^a := by
    rw [mul_comm] at h
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      ((pow_mul 2 t a).le.trans (Nat.pow_le_pow_left ht' _))
  exact main_bound _ hdt


end DecimalGrowth

namespace DecimalPatterns
open Finset Filter
open scoped Classical Topology

variable {x y d a b t m : ℕ}

noncomputable def tests (d x : ℕ) : Finset (ℕ × ℕ) :=
  (range d ×ˢ Icc 1 9).filter (fun z => z.2 ≤ x / 10^z.1 % 10)

lemma decimal_ext (hx : x < 10^d) (hy : y < 10^d)
    (h : ∀ i < d, x / 10^i % 10 = y / 10^i % 10) : x = y := by
  have hh : ∀ i ≤ d, x / 10^i = y / 10^i := by
    intro i hi
    induction hi using Nat.decreasingInduction with
    | self => rw [Nat.div_eq_of_lt hx, Nat.div_eq_of_lt hy]
    | of_succ j hj ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul] at ih
      have := h j hj
      omega
  simpa using hh 0 (Nat.zero_le _)

lemma tests_inj (hx : x < 10^d) (hy : y < 10^d) (he : tests d x = tests d y) : x = y := by
  apply decimal_ext hx hy
  intro i hi
  have h : ∀ q : ℕ, 1 ≤ q → q ≤ 9 → (q ≤ x / 10^i % 10 ↔ q ≤ y / 10^i % 10) := by
    intro q hq hq'
    have hh : (i,q) ∈ tests d x ↔ (i,q) ∈ tests d y := by rw [he]
    simpa [tests,hi,hq,hq'] using hh
  by_contra h'
  rcases lt_or_gt_of_ne h' with h'|h'
  · exact h'.not_ge ((h (y/10^i%10) (by omega) (by omega)).mpr le_rfl)
  exact h'.not_ge ((h (x/10^i%10) (by omega) (by omega)).mp le_rfl)

lemma tests_subset (d x : ℕ) : tests d x ⊆ range d ×ˢ Icc 1 9 := filter_subset ..

variable {α : Type} [DecidableEq α] {S : Finset α} {F : Finset (Finset α)}

lemma shattered_subset (hs : ∀ A ∈ F, A ⊆ S) : F.shatterer ⊆ S.powerset := by
  intro I hI
  have hh : I ∈ (F.image fun A => I ∩ A) := by
    rw [shatters_iff.mp (mem_shatterer.mp hI)]
    exact mem_powerset.mpr (Subset.rfl)
  obtain ⟨A,hA,e⟩ := mem_image.mp hh
  exact mem_powerset.mpr (show I ⊆ S from fun i hi => hs A hA
    (mem_inter.mp (show i ∈ I ∩ A from e.symm ▸ hi)).2)

lemma weighted_sauer (hs : ∀ A ∈ F, A ⊆ S)
    (ht : ∀ I ∈ F.shatterer, I.card ≤ t) {X : ℝ} (hx : 1 ≤ X) :
    (F.card : ℝ) ≤ X^t * (1 + X⁻¹)^S.card := by
  have hp : 0 < X := by linarith
  calc
    _ ≤ (F.shatterer.card : ℝ) := Nat.cast_le.mpr (card_le_card_shatterer F)
    _ = ∑ _I ∈ F.shatterer, (1:ℝ) := by simp
    _ ≤ ∑ I ∈ F.shatterer, X^t * ∏ _i ∈ I, X⁻¹ := by
      refine sum_le_sum fun I hI => ?_
      rw [prod_const,inv_pow, ← div_eq_mul_inv]
      exact (one_le_div (by positivity)).mpr (pow_le_pow_right₀ hx (ht I hI))
    _ ≤ ∑ I ∈ S.powerset, X^t * ∏ _i ∈ I, X⁻¹ :=
      sum_le_sum_of_subset_of_nonneg (shattered_subset hs) fun _ _ _ => by positivity
    _ = _ := by
      rw [← mul_sum, ← prod_one_add (f := fun _ => X⁻¹), prod_const]

lemma choose_base (k : ℕ) : ∃ j : ℕ, (1 + ((2:ℝ)^j)⁻¹)^k ≤ 2 := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (2:ℝ)⁻¹ by norm_num) (by norm_num)
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).add h).pow k
  rw [add_zero,one_pow] at ht
  obtain ⟨j,hj⟩ := (ht.eventually_lt_const (show (1:ℝ) < 2 by norm_num)).exists
  exact ⟨j,by rw [← inv_pow]; exact hj.le⟩

lemma discard_linear (k M : ℕ) : ∃ D : ℕ, ∀ d ≥ D, (2 * M * ((d:ℝ)+1))^k < (2:ℝ)^d := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (show (1:ℝ) < 2 by norm_num)).const_mul
    ((4 * (M:ℝ))^k)
  rw [mul_zero] at h
  obtain ⟨D,hD⟩ := eventually_atTop.mp (h.eventually_lt_const (show (0:ℝ) < 1 by norm_num))
  refine ⟨D+1,fun d hd => ?_⟩
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hh := hD d (by omega)
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul, ← mul_pow] at hh
  apply lt_of_le_of_lt _ hh
  apply pow_le_pow_left₀ (by positivity)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (sub_nonneg.mpr hd')]

lemma large_independent (A M : ℕ) :
    ∃ C D : ℕ, 0 < C ∧ ∀ d ≥ D, ∀ (S : Finset α) (F : Finset (Finset α)),
      S.card = 9*d → (∀ P ∈ F, P ⊆ S) →
      2^d ≤ (M * (d+1) * (F.card+1))^A →
      ∃ I ∈ F.shatterer, d ≤ C * I.card := by
  obtain ⟨j,hj⟩ := choose_base (9*(A*3))
  obtain ⟨D,hD⟩ := discard_linear (A*3) M
  let C := j * (A*3) + 1
  have hp : 0 < C := Nat.succ_pos _
  refine ⟨C,D,hp,?_⟩
  intro d hd S F hc hs hsize
  by_contra! h
  let r := d / C
  have hsmall : ∀ I ∈ F.shatterer, I.card ≤ r := by
    intro I hI
    exact (Nat.le_div_iff_mul_le hp).mpr (by rw [mul_comm];exact (h I hI).le)
  let X := (2:ℝ)^j
  let Y := 1 + X⁻¹
  have hx : 1 ≤ X := one_le_pow₀ (by norm_num)
  have hy : 1 ≤ Y := le_add_of_nonneg_right (by positivity)
  have hb : (F.card:ℝ) + 1 ≤ 2 * (X^r * Y^(9*d)) := by
    have hu := weighted_sauer hs hsmall hx
    rw [hc] at hu
    have h1 : 1 ≤ X^r * Y^(9*d) := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ hx) (one_le_pow₀ hy)
    exact (add_le_add hu h1).trans_eq (two_mul _).symm
  have he : (2:ℝ)^d ≤ ((M:ℝ) * (d+1) * (F.card+1))^A := by exact_mod_cast hsize
  have hm : (2:ℝ)^d ≤ (2*M*(d+1) * (X^r * Y^(9*d)))^A := by
    refine he.trans (pow_le_pow_left₀ (by positivity) ?_ A)
    exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ (M:ℝ) * (d+1) by positivity)).trans_eq (by ring)
  have hr : j * r * (A*3) ≤ d := by
    rw [show j*r*(A*3)=r*(j*(A*3)) by ring]
    exact (Nat.mul_le_mul_left r (Nat.le_succ _)).trans (Nat.div_mul_le_self d C)
  have he1 : (X^r)^(A*3) ≤ (2:ℝ)^d := by
    unfold X
    rw [← pow_mul,← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by rwa [← mul_assoc])
  have he2 : (Y^(9*d))^(A*3) ≤ (2:ℝ)^d := by
    rw [← pow_mul,show 9*d*(A*3)=9*(A*3)*d by ring,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hj _
  have bad : ((2:ℝ)^d)^3 < ((2:ℝ)^d)^3 := by
    calc
      _ ≤ ((2*M*(d+1) * (X^r * Y^(9*d)))^A)^3 := pow_le_pow_left₀ (by positivity) hm _
      _ = (2*M*(d+1))^(A*3) * ((X^r)^(A*3) * (Y^(9*d))^(A*3)) := by
        rw [← pow_mul,mul_pow,mul_pow (X^r)]
      _ < 2^d * ((2:ℝ)^d * 2^d) := by
        have hxy := mul_le_mul he1 he2 (by positivity) (by positivity)
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hxy (by positivity))
          (mul_lt_mul_of_pos_right (hD d hd) (by positivity))
      _ = _ := by ring
  exact lt_irrefl _ bad

lemma common_threshold {P : Finset (ℕ × ℕ)} {V : Finset ℕ}
    (hp : (V.image (tests d)).Shatters P) :
    ∃ q ∈ Icc 1 9, ∃ I ⊆ range d, P.card ≤ 9 * I.card ∧
      ∀ J ⊆ I, ∃ x ∈ V, ∀ i ∈ I, (q ≤ x / 10^i % 10 ↔ i ∈ J) := by
  obtain ⟨A,hA,hpA⟩ := hp.exists_superset
  obtain ⟨x,_,rfl⟩ := mem_image.mp hA
  have hs := hpA.trans (tests_subset d x)
  let W := fun q => P.filter (fun z => z.2 = q)
  have hc : (Icc 1 9 : Finset ℕ).card = 9 := by decide
  have hm : Set.MapsTo Prod.snd P (↑(Icc 1 9) : Set ℕ) :=
    fun z hz => (mem_product.mp (hs hz)).2
  obtain ⟨q,hq,hmax⟩ := (Icc 1 9).exists_max_image (fun k => (W k).card)
    (show (Icc 1 9 : Finset ℕ).Nonempty from ⟨1,by decide⟩)
  let I := (W q).image Prod.fst
  have he : ∀ i, i ∈ I ↔ (i,q) ∈ P := by
    intro i
    constructor
    · intro hi
      obtain ⟨⟨a,b⟩,hab,e⟩ := mem_image.mp hi
      obtain ⟨hp',hb⟩ := mem_filter.mp hab
      change a = i at e
      change b = q at hb
      subst a b
      exact hp'
    exact fun h => mem_image.mpr ⟨(i,q),mem_filter.mpr ⟨h,rfl⟩,rfl⟩
  have hinj : Set.InjOn Prod.fst (↑(W q) : Set (ℕ × ℕ)) := by
    intro a ha b hb h
    exact Prod.ext h ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have hi : I ⊆ range d := fun i h => (mem_product.mp (hs ((he i).mp h))).1
  refine ⟨q,hq,I,hi,?_,?_⟩
  · have hcard : I.card = (W q).card := card_image_of_injOn hinj
    rw [hcard, card_eq_sum_card_fiberwise hm]
    exact (sum_le_sum hmax).trans (by rw [sum_const_nat (fun _ _ => rfl),hc])
  intro J hJ
  let R := J.image (fun i => (i,q))
  have hr : R ⊆ P := by
    intro z hz
    obtain ⟨i,hi',rfl⟩ := mem_image.mp hz
    exact (he _).mp (hJ hi')
  have hf : R ∈ (V.image (tests d)).image (fun T => P ∩ T) := by
    rw [shatters_iff.mp hp]
    exact mem_powerset.mpr hr
  obtain ⟨T,hT,hTR⟩ := mem_image.mp hf
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hT
  refine ⟨y,hy,?_⟩
  intro i hi'
  have hie : (i,q) ∈ P := (he i).mp hi'
  have hh : (i,q) ∈ P ∩ tests d y ↔ (i,q) ∈ R := by rw [hTR]
  simpa [R,tests,hie,hi hi',hq] using hh

/-- Linearly many independent digit tests at a common threshold. -/
theorem projection :
  ∀ A M : ℕ, ∃ C D : ℕ, 0 < C ∧ ∀ d ≥ D, ∀ V : Finset ℕ,
    (∀ x ∈ V, x < 10^d) → 2^d ≤ (M * (d+1) * (V.card+1))^A →
    ∃ q ∈ Icc 1 9, ∃ I ⊆ range d, d ≤ C * I.card ∧
      ∀ J ⊆ I, ∃ x ∈ V, ∀ i ∈ I, (q ≤ x / 10^i % 10 ↔ i ∈ J) := by
  intro A M
  obtain ⟨C,D,hc,h⟩ := large_independent (α := ℕ × ℕ) A M
  refine ⟨C*9,D,by positivity,?_⟩
  intro d hd V hv hsize
  let F := V.image (tests d)
  let S := range d ×ˢ Icc 1 9
  have hh : S.card = 9*d := by
    have hc' : (Icc 1 9 : Finset ℕ).card = 9 := by decide
    unfold S
    rw [card_product,card_range,hc',mul_comm]
  have hs : ∀ T ∈ F, T ⊆ S := by
    intro T hT
    obtain ⟨x,_,rfl⟩ := mem_image.mp hT
    exact tests_subset ..
  have he : F.card = V.card := card_image_of_injOn
    (show Set.InjOn (tests d) V from fun x hx y hy => tests_inj (hv _ hx) (hv _ hy))
  obtain ⟨P,hP,hC⟩ := h d hd S F hh hs (by rw [he]; exact hsize)
  obtain ⟨q,hq,I,hI,hI',hp⟩ := common_threshold (mem_shatterer.mp hP)
  exact ⟨q,hq,I,hI,hC.trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left C hI'),hp⟩

end DecimalPatterns

namespace DecimalRises
open DecimalGrowth Finset
open scoped Classical

variable {x y i j s r d L b n m : ℕ} {u : ℕ → ℕ}

/- The lower-digit identity is from @a458312's proof of R2.H1. -/
lemma same_digit {j k : ℕ} (hj : j < k) (x : ℕ) :
    (10^k+x) / 10^j % 10 = x / 10^j % 10 := by
  obtain ⟨r, hr⟩ := pow_dvd_pow (10:ℕ) (show j+1 ≤ k by omega)
  rw [hr,pow_succ,mul_assoc,add_comm, Nat.add_mul_div_left _ _ (by positivity),
    Nat.add_mul_mod_self_left]

lemma higher_same (h : x / 10^i % 10 ≠ 9) (hj : i < j) :
    (x+10^i) / 10^j = x / 10^j := by
  obtain ⟨r, hr⟩ := pow_dvd_pow (10:ℕ) (show i + 1 ≤ j by omega)
  rw [hr, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x,
    pow_succ, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul x, Nat.add_div_right _ (by positivity)]
  have he : (x/10^i+1)/10 = x/10^i/10 := by omega
  rw [he]

lemma rise_mass (h : y = x + 10^i) (ha : x / 10^i % 10 ≠ 9)
    (hy : y < 10^d) (b : ℕ) :
    (∑ j ∈ Ico b d, y / 10^j % 10) =
    (∑ j ∈ Ico b d, x / 10^j % 10) + if b ≤ i then 1 else 0 := by
  have hi : i < d := by
    by_contra! h'
    have := Nat.pow_le_pow_right (by decide : 0 < 10) h'
    omega
  subst y
  calc
    _ = ∑ j ∈ Ico b d, (x / 10^j % 10 + if i = j then 1 else 0) := by
      refine sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy j i with hj|rfl|hj
      · rw [if_neg hj.ne', add_zero, add_comm x, same_digit hj]
      · rw [if_pos rfl, Nat.add_div_right _ (by positivity)]
        omega
      rw [if_neg hj.ne, add_zero, higher_same ha hj]
    _ = _ := by simp [sum_add_distrib,hi]

lemma change_charge (ha : Adj x y) (hx : x < 10^d) (hy : y < 10^d) (b : ℕ) :
    (if x / 10^b ≠ y / 10^b then 1 else 0) + (∑ j ∈ Ico b d, y / 10^j % 10) ≤
    2 * (if x + 10^b ≤ y then 1 else 0) + (∑ j ∈ Ico b d, x / 10^j % 10) := by
  rcases ha with ⟨i,⟨he,h⟩|⟨he,h⟩⟩
  · rw [rise_mass he h hy]
    by_cases hi : b ≤ i
    · have hp := Nat.pow_le_pow_right (by decide : 0 < 10) hi
      split_ifs <;> omega
    have hh := higher_same h (lt_of_not_ge hi)
    rw [← he] at hh
    split_ifs <;> omega
  rw [rise_mass he h hx]
  by_cases hi : b ≤ i
  · split_ifs <;> omega
  have hh := higher_same h (lt_of_not_ge hi)
  rw [← he] at hh
  split_ifs <;> omega

lemma changes_le (hb : ∀ i ≤ L, u i < 10^d)
    (ha : ∀ i < L, Adj (u i) (u (i+1))) (b : ℕ) :
    ((range L).filter (fun i => u i / 10^b ≠ u (i+1) / 10^b)).card ≤
    2 * ((range L).filter (fun i => u i + 10^b ≤ u (i+1))).card + 9 * d := by
  let v := fun i => ∑ j ∈ Ico b d, u i / 10^j % 10
  have hc := sum_le_sum (s := range L) fun i hi =>
    change_charge (ha i (mem_range.mp hi)) (hb i (mem_range.mp hi).le)
      (hb (i+1) (mem_range.mp hi)) b
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_boole, sum_boole] at hc
  have hv : v 0 ≤ 9 * d := by
    refine le_trans (sum_le_sum (s := Ico b d) (g := fun _ => 9) (fun _ _ => by omega)) ?_
    rw [sum_const_nat (fun _ _ => rfl), Nat.card_Ico]
    omega
  have he : (∑ i ∈ range L, v (i+1)) + v 0 = ∑ i ∈ range L, v i + v L := by
    rw [← sum_range_succ', ← sum_range_succ]
  unfold v at *
  simp only [Nat.cast_id] at hc
  omega

/-- A visit is identified by its high row and its low suffix. -/
lemma visits_le (hi : ∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) (b : ℕ) :
    L+1 ≤ (((range L).filter (fun i => u i / 10^b ≠ u (i+1) / 10^b)).card + 1) * 10^b := by
  let v := fun i => u i / 10^b
  let W := (range L).filter (fun i => v i ≠ v (i+1))
  let V := insert (v 0) (W.image fun i => v (i+1))
  have hv : ∀ n ≤ L, v n ∈ V := by
    intro n hn
    induction n with
    | zero => exact mem_insert_self ..
    | succ n ih =>
      by_cases h : v n = v (n+1)
      · rw [← h]
        exact ih (by omega)
      exact mem_insert_of_mem (mem_image.mpr
        ⟨n,mem_filter.mpr ⟨mem_range.mpr hn,h⟩,rfl⟩)
  let f := fun i => (v i, u i % 10^b)
  have hf : Set.MapsTo f (range (L+1)) (↑(V ×ˢ range (10^b)) : Set (ℕ × ℕ)) := by
    intro n hn
    exact mem_product.mpr ⟨hv _ (Nat.le_of_lt_succ (mem_range.mp hn)),
      mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  have hinj : Set.InjOn f (range (L+1)) := by
    intro i hi' j hj' h
    apply hi i (Nat.le_of_lt_succ (mem_range.mp hi')) j (Nat.le_of_lt_succ (mem_range.mp hj'))
    have e1 : u i / 10^b = u j / 10^b := congrArg Prod.fst h
    have e2 : u i % 10^b = u j % 10^b := congrArg Prod.snd h
    exact (Nat.div_add_mod (u i) (10^b)).symm.trans (by
      rw [e1,e2,Nat.div_add_mod])
  have hc := card_le_card_of_injOn f hf hinj
  rw [card_range,card_product,card_range] at hc
  exact hc.trans (Nat.mul_le_mul_right _ ((card_insert_le ..).trans
    (Nat.add_le_add_right card_image_le 1)))

lemma many_rises (hb : ∀ i ≤ L, u i < 10^d) (ha : ∀ i < L, Adj (u i) (u (i+1)))
    (hi : ∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) (b : ℕ) :
    L+1 ≤ (2 * ((range L).filter (fun i => u i + 10^b ≤ u (i+1))).card + 9 * d + 1) * 10^b :=
  (visits_le hi b).trans (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (changes_le hb ha b) 1))

lemma select_class (hb : ∀ i ≤ L, u i < 10^d) (ha : ∀ i < L, Adj (u i) (u (i+1)))
    (hi : ∀ i ≤ L, ∀ j ≤ L, u i = u j → i = j) (hd : b < d) :
    ∃ h ∈ Ico b d, ∃ r < 10^b, ∃ V : Finset ℕ,
      (∀ x ∈ V, x < 10^d) ∧
      (∀ x ∈ V, ∃ n < L, u (n+1) = u n + 10^h ∧ u n % 10^b = r ∧ u n = x) ∧
      L+1 ≤ 11 * (d+1) * (V.card+1) * (10^b)^2 := by
  let S := (range L).filter (fun i => u i + 10^b ≤ u (i+1))
  have hx : ∀ n ∈ S, ∃ h ∈ Ico b d, u (n+1) = u n + 10^h := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_filter.mp hn
    have hn' := mem_range.mp h1
    have hn'' := hb (n+1) hn'
    rcases ha n hn' with ⟨j,⟨he,_⟩|⟨he,_⟩⟩
    · refine ⟨j,mem_Ico.mpr ⟨?_,?_⟩,he⟩
      · by_contra! h
        have := Nat.pow_lt_pow_right (by decide : 1 < 10) h
        omega
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 10) h
      omega
    have : (0:ℕ) < 10^j := by positivity
    have := Nat.le_trans (Nat.le_add_right _ (10^b)) h2
    omega
  choose! p hp hp' using hx
  let f := fun n => (p n,u n % 10^b)
  let T := Ico b d ×ˢ range (10^b)
  let U := fun t => S.filter fun n => f n = t
  have hf : Set.MapsTo f S (↑T : Set (ℕ × ℕ)) :=
    fun n hn => mem_product.mpr ⟨hp n hn, mem_range.mpr (Nat.mod_lt _ (by positivity))⟩
  have htt : T.Nonempty := ⟨(b,0),mem_product.mpr
    ⟨mem_Ico.mpr ⟨le_rfl,hd⟩, mem_range.mpr (by positivity)⟩⟩
  obtain ⟨⟨h,r⟩,hm,hmax⟩ := T.exists_max_image (fun t => (U t).card) htt
  let W := U (h,r)
  let V := W.image u
  have hw : ∀ n ∈ W, n < L := fun n hn => mem_range.mp
    (mem_filter.mp (mem_filter.mp hn).1).1
  have hv : V.card = W.card := card_image_of_injOn
    (show Set.InjOn u W from fun i h1 j h2 => hi i (hw i h1).le j (hw j h2).le)
  have hs : S.card ≤ d * 10^b * V.card := by
    rw [hv,card_eq_sum_card_fiberwise hf]
    have hle : T.card ≤ d * 10^b := by
      unfold T
      rw [card_product,Nat.card_Ico,card_range]
      exact Nat.mul_le_mul_right _ (Nat.sub_le ..)
    exact (sum_le_sum hmax).trans ((sum_const_nat (fun _ _ => rfl)).le.trans
      (Nat.mul_le_mul_right _ hle))
  refine ⟨h,(mem_product.mp hm).1,r,mem_range.mp (mem_product.mp hm).2,V,?_,?_,?_⟩
  · intro x hx'
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx'
    exact hb n (hw n hn).le
  · intro x hx'
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx'
    obtain ⟨hn',ht⟩ := mem_filter.mp hn
    have e : p n = h := congrArg Prod.fst ht
    exact ⟨n,hw _ hn, e ▸ hp' n hn', congrArg Prod.snd ht,rfl⟩
  refine (many_rises hb ha hi b).trans ?_
  have h1 : 1 ≤ (10:ℕ)^b := Nat.one_le_pow _ _ (by decide)
  have h3 := Nat.mul_le_mul_left (9*d+1) h1
  calc
    _ ≤ (2 * (d * 10^b * V.card) + (9*d+1)*10^b) * 10^b := by
      apply Nat.mul_le_mul_right
      change 2 * S.card + 9*d + 1 ≤ _
      omega
    _ ≤ _ := by
      rw [sq]
      ring_nf
      omega

lemma remove_low {A N Q : ℕ} (h : 2^d ≤ N^A)
    (hu : N ≤ Q * (10^b)^2) (hb : 16*b*A ≤ d) : 2^d ≤ Q^(2*A) := by
  have hc : (10^b)^2 ≤ (2:ℕ)^(8*b) := by
    calc
      _ = ((10:ℕ)^2)^b := by rw [← pow_mul,← pow_mul,mul_comm]
      _ ≤ ((2:ℕ)^8)^b := Nat.pow_le_pow_left (by decide) _
      _ = _ := (pow_mul _ _ _).symm
  have hh : 2^d ≤ Q^A * (2:ℕ)^(8*b*A) := by
    rw [pow_mul _ (8*b), ← mul_pow]
    exact h.trans (Nat.pow_le_pow_left (hu.trans (Nat.mul_le_mul_left _ hc)) _)
  apply Nat.le_of_mul_le_mul_right _ (show (0:ℕ) < 2^d by positivity)
  calc
    _ = (2^d)^2 := (sq ..).symm
    _ ≤ (Q^A * 2^(8*b*A))^2 := Nat.pow_le_pow_left hh _
    _ = Q^(2*A) * 2^(16*b*A) := by
      rw [mul_pow,← pow_mul,← pow_mul,show A*2 = 2*A by ring,
        show 8*b*A*2 = 16*b*A by ring]
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb)

lemma rise_digit (he : y = x + 10^i) (ha : Adj x y) : x / 10^i % 10 < 9 := by
  rcases ha with ⟨j,⟨he',hj⟩|⟨he',_⟩⟩
  · have h : i = j := (pow_right_strictMono₀ (by decide : 1 < (10:ℕ))).injective
      (Nat.add_left_cancel (he.symm.trans he'))
    subst j
    omega
  have : (0:ℕ) < 10^i := by positivity
  have : y ≤ x := by rw [he']; exact Nat.le_add_right ..
  omega

lemma earlier (hu : Scan d u L) (hn : n < L)
    (hy : y < u (n+1)) (ha : Adj (u n) y) : ∃ k < n, u k = y := by
  by_contra! h
  have hn' : y ≠ u n := by
    rcases ha with ⟨j,hj⟩
    have : (0:ℕ) < 10^j := by positivity
    rcases hj with hj|hj <;> omega
  have hf : ∀ i ≤ n, u i ≠ y := by
    intro i hi
    rcases hi.eq_or_lt with rfl|hi
    · exact hn'.symm
    exact h i hi
  exact hy.not_ge (hu.2.2.2 n hn.le y (hy.trans (hu.1 _ hn)) ha hf).2

lemma low_digit (hi : i < b) (he : x % 10^b = r) : x / 10^i % 10 = r / 10^i % 10 := by
  subst r
  have hh : ∀ z : ℕ, (z * 10^b + x % 10^b) / 10^i % 10 = (x % 10^b) / 10^i % 10 := by
    intro z
    induction z with
    | zero => rw [zero_mul,zero_add]
    | succ z ih =>
      rw [Nat.succ_mul, add_comm (z * 10^b), add_assoc, same_digit hi, ih]
  have h := hh (x / 10^b)
  rw [Nat.div_add_mod'] at h
  exact h

lemma varies {V I : Finset ℕ} {q : ℕ} (hi : i ∈ I)
    (hf : ∀ J ⊆ I, ∃ x ∈ V, ∀ j ∈ I, (q ≤ x / 10^j % 10 ↔ j ∈ J)) :
    ¬ ∀ x ∈ V, x / 10^i % 10 = m := by
  intro h
  obtain ⟨x,hx,he⟩ := hf I (Subset.rfl)
  obtain ⟨y,hy,he'⟩ := hf ∅ (empty_subset ..)
  have heq : y / 10^i % 10 = x / 10^i % 10 := (h y hy).trans (h x hx).symm
  exact notMem_empty i ((he' i hi).mp (heq.symm ▸ (he i hi).mpr hi))

/-- There are fixed constants C,D such that in every d-digit scan for d ≥ D
one can find a single upward move with a fixed suffix and a fixed digit at
its changing position, whose sources realize all common-threshold patterns
on at least d/C other digit positions. Every cheaper neighbor is earlier. -/
theorem repeated_rises :
    ∃ C D : ℕ, 0 < C ∧ ∀ d ≥ D, ∀ u L, Scan d u L →
      let b := d / 200000
      ∃ h ∈ Ico b d, ∃ r < 10^b, ∃ a < 9, ∃ q ∈ Icc 1 9,
      ∃ I ⊆ Ico b d, h ∉ I ∧ d ≤ C * I.card ∧
        ∀ J ⊆ I, ∃ n < L,
          u (n+1) = u n + 10^h ∧ u n % 10^b = r ∧ u n / 10^h % 10 = a ∧
          (∀ i ∈ I, (q ≤ u n / 10^i % 10 ↔ i ∈ J)) ∧
          ∀ y < u (n+1), Adj (u n) y → ∃ k < n, u k = y := by
  obtain ⟨C,D,hC,project⟩ := DecimalPatterns.projection (2*10395) 99
  refine ⟨C,D+1,hC,?_⟩
  intro d hd u L hu b
  have hb : b < d := by unfold b; omega
  obtain ⟨h,hh,r,hr,V,hv,hv',hcost⟩ := select_class hu.1 hu.2.2.1 hu.2.1 hb
  let f := fun x : ℕ => x / 10^h % 10
  have hf : Set.MapsTo f V (↑(range 9) : Set ℕ) := by
    intro x hx
    obtain ⟨n,hn,step,_,rfl⟩ := hv' x hx
    exact mem_range.mpr (rise_digit step (hu.2.2.1 n hn))
  obtain ⟨a,ha,hmax⟩ := (range 9).exists_max_image
    (fun z => (V.filter (fun x => f x = z)).card) ⟨0,by decide⟩
  let W := V.filter (fun x => f x = a)
  have hc : V.card ≤ 9 * W.card := by
    rw [card_eq_sum_card_fiberwise hf]
    exact (sum_le_sum hmax).trans (by rw [sum_const_nat (fun _ _ => rfl),card_range])
  have hcost' : L+1 ≤ 99 * (d+1) * (W.card+1) * (10^b)^2 := by
    refine hcost.trans (Nat.mul_le_mul_right _ ?_)
    calc
      _ ≤ 11 * (d+1) * (9*(W.card+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hs : 16*b*10395 ≤ d := by unfold b; omega
  have hg := remove_low (scan_growth hu) hcost' hs
  obtain ⟨q,hq,I,hI,hsize,all⟩ := project d (by omega) W
    (fun x hx => hv x (mem_filter.mp hx).1) hg
  have hsub : I ⊆ Ico b d := by
    intro i hi
    refine mem_Ico.mpr ⟨?_,mem_range.mp (hI hi)⟩
    by_contra! hlow
    apply varies (m := r / 10^i % 10) hi all
    intro x hx
    obtain ⟨n,_,_,res,rfl⟩ := hv' x (mem_filter.mp hx).1
    exact low_digit hlow res
  have hn : h ∉ I := fun he => varies (m := a) he all fun _ hx => (mem_filter.mp hx).2
  refine ⟨h,hh,r,hr,a,mem_range.mp ha,q,hq,I,hsub,hn,hsize,?_⟩
  intro J hJ
  obtain ⟨x,hx,matchJ⟩ := all J hJ
  obtain ⟨n,hn',step,res,rfl⟩ := hv' x (mem_filter.mp hx).1
  exact ⟨n,hn',step,res,(mem_filter.mp hx).2,matchJ,fun _ hy ha' => earlier hu hn' hy ha'⟩

end DecimalRises

#print axioms DecimalGrowth.scan_growth
#print axioms DecimalPatterns.projection
#print axioms DecimalRises.repeated_rises
