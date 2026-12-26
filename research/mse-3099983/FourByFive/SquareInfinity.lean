import Mathlib

/-!
# Infinitely many four-by-five grids of distinct integer squares

Valdemar1703 with Codex (GPT-6.3 Astra), December 2026.

Inspired by Ajai Choudhry, "Two sets of integers such that all elements of the
sumset of the two sets are perfect squares", §6, https://arxiv.org/abs/2508.07806.
This proves the infinitude suggested for four by five. The question on five
by five, also posed at https://math.stackexchange.com/questions/3099983, is open here.
The companion paper gives another starting point on the same cubic.
-/

namespace SquareFamilies

set_option autoImplicit false

/-! Integral coordinates for the tangent recurrence, with affine point
    (x / z², y / z³). -/

def Cubic (x y z : ℤ) : Prop :=
  y^2 = x^3 + 225*x^2*z^2 - 12400*x*z^4 + 846400*z^6

def slope (x z : ℤ) : ℤ :=
  3*x^2 + 450*x*z^2 - 12400*z^4

def nx (x y z : ℤ) : ℤ :=
  slope x z ^ 2 - (225*z^2 + 2*x)*(2*y)^2

def ny (x y z : ℤ) : ℤ :=
  slope x z * ((2*y)^2 * x - nx x y z) - (2*y)^3*y

def nz (y z : ℤ) : ℤ := 2*y*z

lemma tangent {x y z : ℤ} (h : Cubic x y z) :
    Cubic (nx x y z) (ny x y z) (nz y z) := by
  unfold Cubic at *
  unfold ny nx nz slope
  linear_combination (2*y)^6 * h

def parU (x y z : ℤ) : ℤ := y - 7*x*z - 920*z^3
def parV (x z : ℤ) : ℤ := 8*x*z
def parW (x u v : ℤ) : ℤ := 8*x^3 - 4*u^2 - 7*u*v + 11*v^2

def Quartic (u v w : ℤ) : Prop :=
  w^2 = 16*u^4 + 56*u^3*v - 39*u^2*v^2 + 76*u*v^3 + 516*v^4

lemma convert_quartic {x y z : ℤ} (h : Cubic x y z) :
    Quartic (parU x y z) (parV x z) (parW x (parU x y z) (parV x z)) := by
  unfold Quartic parW parU parV
  unfold Cubic at h
  linear_combination -64*x^3 * h

/-! A seed reducing to a two-cycle modulo 641. -/

abbrev K := ZMod 641

instance : Fact (Nat.Prime 641) := ⟨by norm_num⟩

def Good (x y z : ℤ) : Prop :=
  (z : K) ≠ 0 ∧ (x : K) = 539 * (z : K)^2 ∧
  ((y : K) = 67 * (z : K)^3 ∨ (y : K) = -67 * (z : K)^3)

lemma good_step {x y z : ℤ} (h : Good x y z) :
    Good (nx x y z) (ny x y z) (nz y z) := by
  obtain ⟨hz, hx, hy⟩ := h
  have hy0 : (y : K) ≠ 0 := by
    rcases hy with he | he <;> rw [he] <;> exact mul_ne_zero (by decide) (pow_ne_zero _ hz)
  have h0 : (2 : K) * y * z ≠ 0 := mul_ne_zero (mul_ne_zero (by decide) hy0) hz
  have hx0 : (1213748137701 : K) = 9678284 := by decide
  have hy1 : (1337191439500890289 : K) = 161208968 := by decide
  unfold Good ny nx nz slope
  push_cast
  refine ⟨h0, ?_⟩
  rw [hx]
  rcases hy with hy | hy <;> rw [hy]
  · refine ⟨?_, Or.inr ?_⟩ <;> ring_nf <;> simp only [hx0, hy1]
  · refine ⟨?_, Or.inl ?_⟩ <;> ring_nf <;> simp only [hx0, hy1]

lemma points (n : ℕ) :
    ∃ x y z k : ℤ, Cubic x y z ∧ Good x y z ∧
        Odd x ∧ Odd y ∧ Odd k ∧ z = 2^(n+1)*k := by
  induction n with
  | zero =>
    exact ⟨-25651, 15008357, 22, 11, by unfold Cubic Good; decide⟩
  | succ n ih =>
    obtain ⟨x, y, z, k, hc, hg, hx, hy, hk, hz⟩ := ih
    have hs : Odd (slope x z) := by
      exact (((show Odd (3:ℤ) by decide).mul hx.pow).add_even
        (((show Even (450:ℤ) by decide).mul_right _).mul_right _)).sub_even
        ((show Even (12400:ℤ) by decide).mul_right _)
    have h2 : Even (2*y) := (show Even (2:ℤ) by decide).mul_right _
    have hx' : Odd (nx x y z) :=
      hs.pow.sub_even ((h2.pow_of_ne_zero (by decide : (2:ℕ) ≠ 0)).mul_left _)
    have htemp : Odd ((2*y)^2 * x - nx x y z) := by
      have hh := (h2.pow_of_ne_zero (by decide : (2:ℕ) ≠ 0)).mul_right x
      rw [Int.odd_iff] at hx' ⊢
      rw [Int.even_iff] at hh
      omega
    refine ⟨nx x y z, ny x y z, nz y z, y*k, tangent hc, good_step hg,
      hx', (hs.mul htemp).sub_even
        ((h2.pow_of_ne_zero (by decide : (3:ℕ) ≠ 0)).mul_right _), hy.mul hk, ?_⟩
    unfold nz
    rw [hz, pow_succ _ (n+1)]
    ring

def Params (u v : ℤ) : Prop :=
  (v : K) ≠ 0 ∧ ((u : K) = 444 * v ∨ (u : K) = 540 * v)

lemma to_params {x y z : ℤ} (h : Good x y z) :
    Params (parU x y z) (parV x z) := by
  obtain ⟨hz, hx, hy⟩ := h
  unfold Params parU parV
  push_cast
  rw [hx]
  refine ⟨mul_ne_zero (mul_ne_zero (by decide)
    (mul_ne_zero (by decide) (pow_ne_zero _ hz))) hz, ?_⟩
  rcases hy with he | he
  · left; rw [he]; ring_nf
    rw [← mul_neg, show (-4626 : K) = 1914528 by decide]
  · right; rw [he]; ring_nf
    rw [← mul_neg, show (-4760 : K) = 2328480 by decide]

lemma parameters (n : ℕ) :
    ∃ u v w b : ℤ, Quartic u v w ∧ Params u v ∧
        Odd u ∧ Odd b ∧ v = 2^(n+4)*b := by
  obtain ⟨x, y, z, k, hc, hg, hx, hy, hk, hz⟩ := points n
  have he : Even z := by
    rw [hz, pow_succ]
    exact ((show Even (2:ℤ) by decide).mul_left _).mul_right _
  refine ⟨_, _, _, x*k, convert_quartic hc, to_params hg,
    (hy.sub_even (he.mul_left _)).sub_even
      ((show Even (920:ℤ) by decide).mul_right _), hx.mul hk, ?_⟩
  unfold parV
  rw [hz, pow_add _ n 1, pow_add _ n 4]
  ring

/-! Each cell is specified by the first column and first row. -/

abbrev Row := Fin 4
abbrev Col := Fin 5
abbrev Pos := Row × Col

section Formulas
variable {R : Type} [CommRing R]

def f (u v : R) := 2*u^2 - 2*u*v - 10*v^2
def g (u v : R) := u^2 + 5*v^2
def h (u v : R) := -u^2 - 20*u*v + 5*v^2

def firstCol (u v : R) : Row → R :=
  ![1575*f u v + 630*g u v, 945*f u v + 1050*g u v, 630*f u v + 1575*g u v,
    975*f u v + 1638*g u v - 192*h u v]

def firstRow (u v : R) : Col → R :=
  ![1575*f u v + 630*g u v, 1575*f u v - 630*g u v, 1260*f u v,
    1300*f u v + 80*h u v, 3276*g u v - 504*h u v]

def cell (u v : R) (p : Pos) :=
  firstCol u v p.1 ^ 2 + firstRow u v p.2 ^ 2 - firstCol u v 0 ^ 2

end Formulas

def roots (u v w : ℤ) : Row → Col → ℤ :=
  ![firstRow u v,
    ![945*f u v + 1050*g u v, 945*f u v - 1050*g u v, 840*g u v,
      520*f u v + 200*h u v, 2184*g u v - 756*h u v],
    ![630*f u v + 1575*g u v, 630*f u v - 1575*g u v, 315*h u v,
      320*f u v + 325*h u v, 2016*g u v - 819*h u v],
    ![975*f u v + 1638*g u v - 192*h u v, 630*w, 600*f u v + 1008*g u v - 312*h u v,
      400*f u v + 1512*g u v - 208*h u v, 240*f u v + 2520*g u v - 780*h u v]]

set_option maxHeartbeats 1000000 in
lemma square_cells {u v w : ℤ} (hq : Quartic u v w) (i : Row) (j : Col) :
    cell u v (i, j) = roots u v w i j ^ 2 := by
  unfold Quartic at hq
  fin_cases i <;> fin_cases j <;>
    norm_num [cell, roots, firstRow, firstCol, f, g, h, Matrix.cons_val,
      mul_pow, hq] <;> ring

lemma cast_cell (u v : ℤ) (p : Pos) :
    (cell u v p : ℤ) = (cell (u:K) (v:K) p : K) := by
  have hc : ∀ i, ((firstCol u v i : ℤ) : K) = firstCol (u:K) (v:K) i := by
    intro i
    fin_cases i <;> simp [firstCol, f, g, h, Matrix.cons_val]
  have hr : ∀ j, ((firstRow u v j : ℤ) : K) = firstRow (u:K) (v:K) j := by
    intro j
    fin_cases j <;> simp [firstRow, f, g, h, Matrix.cons_val]
  simp only [cell, Int.cast_add, Int.cast_sub, Int.cast_pow, hc, hr]

lemma scale_cell (t v : K) (p : Pos) : cell (t*v) v p = cell t 1 p * v^4 := by
  have hc : ∀ i, firstCol (t*v) v i = firstCol t 1 i * v^2 := by
    intro i
    fin_cases i <;> simp [firstCol, f, g, h, Matrix.cons_val] <;> ring
  have hr : ∀ j, firstRow (t*v) v j = firstRow t 1 j * v^2 := by
    intro j
    fin_cases j <;> simp [firstRow, f, g, h, Matrix.cons_val] <;> ring
  unfold cell
  rw [hc, hc, hr]
  ring

def Separate {R : Type} [Zero R] (a : Pos → R) : Prop :=
  (∀ p, a p ≠ 0) ∧ Function.Injective a

lemma separate_test (t : K) (ht : t = 444 ∨ t = 540) : Separate (cell t 1) := by
  suffices (∀ p, cell t 1 p ≠ 0) ∧
      (∀ p q, cell t 1 p = cell t 1 q → p = q) from ⟨this.1, fun p q => this.2 p q⟩
  rcases ht with rfl | rfl <;> decide +kernel

lemma separate_cells {u v : ℤ} (hg : Params u v) : Separate (cell u v) := by
  obtain ⟨hv, hval⟩ := hg
  have hh : ∃ t : K, (t = 444 ∨ t = 540) ∧ (u:K) = t*v := by
    rcases hval with h | h
    · exact ⟨444, Or.inl rfl, h⟩
    · exact ⟨540, Or.inr rfl, h⟩
  obtain ⟨t, ht, hu⟩ := hh
  have he (p : Pos) : ((cell u v p : ℤ) : K) = cell t 1 p * (v:K)^4 := by
    rw [cast_cell, hu, scale_cell]
  have hs := separate_test t ht
  have hv4 := pow_ne_zero 4 hv
  constructor
  · intro p hp
    have hz := he p
    rw [hp, Int.cast_zero] at hz
    exact (mul_ne_zero (hs.1 p) hv4) hz.symm
  · intro p q hpq
    have hr := he p
    rw [hpq, he] at hr
    exact hs.2 (mul_right_cancel₀ hv4 hr.symm)

/-! Producing the labels and recording two of their differences. -/

def Grid (A : Row → ℕ) (B : Col → ℕ) : Prop :=
  Function.Injective A ∧ Function.Injective B ∧
  Function.Injective (fun p : Pos => A p.1 + B p.2) ∧
  ∀ i j, 0 < A i + B j ∧ IsSquare (A i + B j)

def gap (A : Row → ℕ) (i j : Row) : ℤ := A i - (A j : ℤ)

lemma make_grid {u v w : ℤ} (hq : Quartic u v w) (hg : Params u v) :
    ∃ (A : Row → ℕ) (B : Col → ℕ), Grid A B ∧
    ∀ i j, gap A i j = firstCol u v i ^ 2 - firstCol u v j ^ 2 := by
  obtain ⟨i₀, _, hm⟩ := Finset.exists_min_image Finset.univ
    (fun i => firstCol u v i ^ 2) Finset.univ_nonempty
  let A (i : Row) := (firstCol u v i ^ 2 - firstCol u v i₀ ^ 2).toNat
  let B (j : Col) := (cell u v (i₀,j)).toNat
  have ha (i : Row) : (A i : ℤ) = firstCol u v i ^ 2 - firstCol u v i₀ ^ 2 :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hm i (Finset.mem_univ _)))
  have hb (j : Col) : (B j : ℤ) = cell u v (i₀,j) :=
    Int.toNat_of_nonneg (by rw [square_cells hq]; exact sq_nonneg _)
  have he (p : Pos) : ((A p.1 + B p.2 : ℕ) : ℤ) = cell u v p := by
    rw [Nat.cast_add, ha, hb]
    simp only [cell]
    ring
  obtain ⟨hne, hi⟩ := separate_cells hg
  have hinj : Function.Injective (fun p : Pos => A p.1 + B p.2) := by
    intro p q hh
    apply hi
    rw [← he p, ← he q, show A p.1 + B p.2 = A q.1 + B q.2 from hh]
  refine ⟨A, B, ⟨?_, ?_, hinj, ?_⟩, ?_⟩
  · intro i j h
    exact congrArg Prod.fst (hinj (a₁ := (i,0)) (a₂ := (j,0)) (congrArg (· + B 0) h))
  · intro i j h
    exact congrArg Prod.snd (hinj (a₁ := (0,i)) (a₂ := (0,j)) (congrArg (A 0 + ·) h))
  · intro i j
    have hh : ((A i + B j : ℕ) : ℤ) = cell u v (i,j) := he (i,j)
    constructor
    · exact Nat.pos_of_ne_zero (fun e => hne (i,j) (by rw [← hh, e]; rfl))
    · refine ⟨(roots u v w i j).natAbs, ?_⟩
      apply (Nat.cast_injective (R := ℤ))
      rw [hh, square_cells hq, Int.natAbs_mul_self, sq]
  · intro i j
    rw [gap, ha, ha]
    ring

lemma row_gaps (n : ℕ) :
    ∃ (A : Row → ℕ) (B : Col → ℕ), Grid A B ∧
      Odd (gap A 2 0) ∧ (2:ℤ)^n ∣ gap A 3 0 := by
  obtain ⟨u, v, w, b, hq, hg, hu, _, hv⟩ := parameters n
  obtain ⟨A, B, hs, hd⟩ := make_grid hq hg
  refine ⟨A, B, hs, ?_, ?_⟩
  · rw [hd]
    have he : Even v := by
      rw [hv, pow_succ]
      exact ((show Even (2:ℤ) by decide).mul_left _).mul_right _
    have hf : Even (f u v) :=
      (((show Even (2:ℤ) by decide).mul_right _).sub
        (((show Even (2:ℤ) by decide).mul_right _).mul_right _)).sub
        ((show Even (10:ℤ) by decide).mul_right _)
    have hg' : Odd (g u v) :=
      hu.pow.add_even ((he.pow_of_ne_zero (by decide : (2:ℕ) ≠ 0)).mul_left _)
    have a : Odd (firstCol u v 2) :=
      (hf.mul_left 630).add_odd ((show Odd (1575:ℤ) by decide).mul hg')
    have c : Even (firstCol u v 0) :=
      (hf.mul_left _).add ((show Even (630:ℤ) by decide).mul_right _)
    exact a.pow.sub_even (c.pow_of_ne_zero (by decide : (2:ℕ) ≠ 0))
  · rw [hd]
    have eq : firstCol u v 3 ^ 2 - firstCol u v 0 ^ 2 =
        v * (6350400*(u+2*v)*(2*u-3*v)*(3*u+4*v)) := by
      change (975*f u v + 1638*g u v - 192*h u v)^2 -
        (1575*f u v + 630*g u v)^2 = _
      unfold f g h
      ring
    rw [eq, hv]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _

/-- Two grids have the same shape when, after permuting each side, all their
    sums agree up to a common scaling. This allows translating the row and
    column labels by opposite amounts. A scale taking a nonzero integer sum
    to another integer is rational. -/
def SameShape (A : Row → ℕ) (B : Col → ℕ) (C : Row → ℕ) (D : Col → ℕ) : Prop :=
  ∃ (r s : ℤ) (σ : Equiv.Perm Row) (τ : Equiv.Perm Col),
    0 < r ∧ 0 < s ∧ ∀ i j,
      r * ((A i : ℤ) + B j) = s * ((C (σ i) : ℤ) + D (τ j))

lemma large_gap {A C : Row → ℕ} {B D : Col → ℕ} {n : ℕ}
    (hs : Grid A B) (ho : Odd (gap A 2 0)) (hd : (2:ℤ)^n ∣ gap A 3 0)
    (he : SameShape A B C D) : ∃ i j, 2^n ≤ (gap C i j).natAbs := by
  obtain ⟨r, s, σ, τ, hr, ht, he⟩ := he
  have eq (i : Row) : r * gap A i 0 = s * gap C (σ i) (σ 0) := by
    unfold gap
    linear_combination he i 0 - he 0 0
  have hn : gap A 3 0 ≠ 0 := by
    unfold gap
    have := hs.1.ne (by decide : (3:Row) ≠ 0)
    omega
  have hn' : gap C (σ 3) (σ 0) ≠ 0 := by
    intro hz
    have hm := eq 3
    rw [hz, mul_zero] at hm
    exact mul_ne_zero hr.ne' hn hm
  have hx : gap A 2 0 * gap C (σ 3) (σ 0) = gap A 3 0 * gap C (σ 2) (σ 0) := by
    apply mul_left_cancel₀ ht.ne'
    linear_combination (gap A 3 0) * eq 2 - (gap A 2 0) * eq 3
  have hc : IsCoprime (2:ℤ) (gap A 2 0) := by
    obtain ⟨k, hk⟩ := ho
    exact ⟨-k, 1, by rw [hk]; ring⟩
  have dv : (2:ℤ)^n ∣ gap C (σ 3) (σ 0) := by
    apply hc.pow_left.dvd_of_dvd_mul_left
    rw [hx]
    exact dvd_mul_of_dvd_left hd _
  have bound := Nat.le_of_dvd (Int.natAbs_pos.mpr hn') (Int.natAbs_dvd_natAbs.mpr dv)
  exact ⟨σ 3, σ 0, by simpa [Int.natAbs_pow] using bound⟩

/-- No finite catalogue, even allowing common scaling, translations and
    permutations, suffices for the four-by-five problem. -/
theorem infinitely_many (catalogue : Finset ((Row → ℕ) × (Col → ℕ))) :
    ∃ (A : Row → ℕ) (B : Col → ℕ), Grid A B ∧
      ∀ p ∈ catalogue, ¬ SameShape A B p.1 p.2 := by
  let size (p : (Row → ℕ) × (Col → ℕ)) :=
    Finset.univ.sup fun i => Finset.univ.sup fun j => (gap p.1 i j).natAbs
  let n := catalogue.sup size
  obtain ⟨A, B, hs, ho, hd⟩ := row_gaps n
  refine ⟨A, B, hs, ?_⟩
  intro p hp he
  obtain ⟨i, j, h⟩ := large_gap hs ho hd he
  have hu : size p ≤ n := Finset.le_sup hp
  have hv : (gap p.1 i j).natAbs ≤ size p :=
    le_trans (Finset.le_sup (f := fun b => (gap p.1 i b).natAbs) (Finset.mem_univ j))
      (Finset.le_sup (f := fun a => Finset.univ.sup fun b => (gap p.1 a b).natAbs)
        (Finset.mem_univ i))
  exact Nat.not_lt_of_le (h.trans (hv.trans hu)) Nat.lt_two_pow_self

end SquareFamilies

#print axioms SquareFamilies.infinitely_many
