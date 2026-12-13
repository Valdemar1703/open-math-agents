import OMAReductions.R_mo_144208_R1
import Mathlib

/-!
# Power-sum coincidences beyond the identity for cubes

Reduction of mo-144208.R1.H4. Write S_t = ∑_{j=1}^n j^t, A = a+1, B = c+1,
e = c-ab and d = Ab-B. We are given S_a^b = S_c with e positive and n ≥ 5.

* For b ≥ 6, the midpoint estimate at X = 2n+1 rules out d = 1, 2, 3.
  The leading approximation B X^d ≈ 2^d A^b alone is insufficient.
  A second signed error estimate makes an integer residual strictly
  between zero and one outside a bounded region.
* The 2-adic expansion in eightBlocks, signedEnd and normalizedObstruction
  restricts the small outer exponents. The kernel checks all residual finite
  ranges. A second obstruction at 3 eliminates b = 15 and greatly restricts
  the two remaining powers up to 16. The precise result is shortList.
* For every b the 3-adic argument gives oddToOdd and other necessary
  conditions. The odd-index case has the exact valuation exactOddIndex.

The prerequisites in EarlyPower are adapted from @wispiANt's alternative
reduction mo-144208.R1.H4.R1. The proof here is independent of its hypotheses.
The four statements at the end remain open.
-/

namespace CenteredSum

open Finset

/-! A two-term midpoint estimate with a signed, fully explicit error. The proof
is by polynomial recurrences, with no asymptotic or analytic input. -/

set_option maxHeartbeats 3000000 in
lemma localError (y : ℚ) (hy : 1 ≤ y) (r : ℕ) :
    let D (t : ℕ) := (y+1)^t - (y-1)^t
    let m : ℚ := r+4
    let G := m*(m-1)*D (r+2) - 6*(D (r+4) - 2*m*y^(r+3))
    0 ≤ G ∧ 60*G ≤ 7*m*(m-1)*(m-2)*(m-3)*D r := by
  intro D m G
  let T (t : ℕ) := (y+1)^t + (y-1)^t
  let J (t : ℕ) := (t:ℚ)*T t - y*D t
  let H (t : ℕ) := ((t:ℚ)+1)*D t - 2*(T (t+1) - 2*y^(t+1))
  let K (t : ℕ) := ((t:ℚ)+2)*((t:ℚ)+1)*D t -
    6*(D (t+2) - 2*((t:ℚ)+2)*y^(t+1))
  have hy0 : 0 ≤ y := by linarith
  have dp (t : ℕ) : 0 ≤ D t := sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) (by linarith) _)
  have ds (t : ℕ) : D (t+1) = y*D t + T t := by
    dsimp only [D, T]
    ring
  have js (t : ℕ) : J (t+1) = y*J t + ((t:ℚ)+1)*D t := by
    dsimp only [J, T, D]
    push_cast
    ring
  have hs (t : ℕ) : H (t+1) = y*H t + J t := by
    dsimp only [H, J, T, D]
    push_cast
    ring
  have ks (t : ℕ) : K (t+1) = y*K t + ((t:ℚ)+2)*J t + 3*H (t+1) := by
    dsimp only [K, H, J, T, D]
    push_cast
    ring
  have jp (t : ℕ) : 0 ≤ J t := by
    induction t with
    | zero => simp [J, D]
    | succ t ih =>
      rw [js]
      exact add_nonneg (mul_nonneg hy0 ih) (mul_nonneg (by positivity) (dp t))
  have hp (t : ℕ) : 0 ≤ H t := by
    induction t with
    | zero => simp [H, D, T]; linarith
    | succ t ih =>
      rw [hs]
      exact add_nonneg (mul_nonneg hy0 ih) (jp t)
  have kp (t : ℕ) : 0 ≤ K t := by
    induction t with
    | zero => dsimp [K, D]; norm_num; linarith
    | succ t ih =>
      rw [ks]
      exact add_nonneg (add_nonneg (mul_nonneg hy0 ih)
        (mul_nonneg (by positivity) (jp t))) (mul_nonneg (by norm_num) (hp _))
  have step (t : ℕ) : ((t:ℚ)+1)*y*D t ≤ t*D (t+1) := by
    rw [ds]
    have := jp t
    dsimp only [J] at this
    linarith
  have jbound (t : ℕ) : 3*J (t+1) ≤ ((t:ℚ)+1)*(t+2)*D t := by
    induction t with
    | zero => norm_num [J, T, D]; linarith
    | succ t ih =>
      rw [js (t+1)]
      push_cast
      linear_combination y * ih + ((t:ℚ)+2) * step t
  have hbound (t : ℕ) : 12*H (t+2) ≤ ((t:ℚ)+1)*(t+2)*(t+3)*D t := by
    induction t with
    | zero => norm_num [H, T, D]; linarith
    | succ t ih =>
      rw [hs (t+2)]
      push_cast
      have j := jbound (t+1)
      push_cast at j
      linear_combination y * ih + (((t:ℚ)+2)*(t+3)) * step t + 4 * j
  have kbound (t : ℕ) : 60*K (t+2) ≤ 7*((t:ℚ)+1)*(t+2)*(t+3)*(t+4)*D t := by
    induction t with
    | zero => norm_num [K, D]; linarith
    | succ t ih =>
      rw [ks (t+2)]
      push_cast
      have j := jbound (t+1)
      have h := hbound (t+1)
      push_cast at j h
      linear_combination y * ih + (7*((t:ℚ)+2)*(t+3)*(t+4)) * step t +
        (20*((t:ℚ)+4)) * j + 15 * h
  have eg : G = K (r+2) := by
    dsimp only [G, K, m]
    push_cast
    ring
  rw [eg]
  refine ⟨kp _, ?_⟩
  dsimp only [m]
  linear_combination kbound r

set_option maxHeartbeats 2500000 in
lemma centered (n r : ℕ) :
    let X : ℚ := 2*n+1
    let m : ℚ := r+4
    let U : ℚ := 2^(r+4)*m*(∑ i ∈ Icc 1 n, (i:ℚ)^(r+3))
    let G := m*(m-1)*(X^(r+2)-1) - 6*(X^(r+4)-1-U)
    0 ≤ G ∧ 60*G ≤ 7*m*(m-1)*(m-2)*(m-3)*(X^r-1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e := localError (2*((n:ℚ)+1)) (by linarith [(show 0 ≤ (n:ℚ) by positivity)]) r
    dsimp only at e ih ⊢
    rw [sum_Icc_succ_top (by omega)]
    push_cast
    rw [show 2*((n:ℚ)+1)-1=2*n+1 by ring] at e
    simp only [mul_pow] at e
    constructor
    · linear_combination ih.1 + e.1
    · linear_combination ih.2 + e.2

lemma firstTwo (n : ℕ) :
    let X : ℚ := 2*n+1
    8 * (∑ i ∈ Icc 1 n, (i:ℚ)) = X^2-1 ∧
    24 * (∑ i ∈ Icc 1 n, (i:ℚ)^2) = X^3-X := by
  induction n with
  | zero => simp
  | succ n ih =>
    dsimp only at ih ⊢
    rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (b := n) (by omega)]
    push_cast
    constructor
    · linear_combination ih.1
    · linear_combination ih.2

set_option maxHeartbeats 2500000 in
lemma errorFour (n r : ℕ) :
    let X : ℚ := 2*n+1
    let m : ℚ := r+4
    let p := m*(m-1)/6
    let V : ℚ := 2^(r+4)*m*(∑ i ∈ Icc 1 n, (i:ℚ)^(r+3)) / X^(r+4)
    let e := (V-1)*X^4+p*X^2
    0 ≤ e ∧ e ≤ p^2 ∧ (1 ≤ r → 360*e ≤ 7*m*(m-1)*(m-2)*(m-3)) := by
  intro X m p V e
  have hx : 0 < X := by dsimp [X]; positivity
  have h := centered n r
  let U := (2:ℚ)^(r+4)*m*(∑ i ∈ Icc 1 n, (i:ℚ)^(r+3))
  let G := m*(m-1)*(X^(r+2)-1) - 6*(X^(r+4)-1-U)
  change 0 ≤ G ∧ 60*G ≤ 7*m*(m-1)*(m-2)*(m-3)*(X^r-1) at h
  have eq : 6*X^r*e = G + m*(m-1)-6 := by
    change 6*X^r*((U/X^(r+4)-1)*X^4+p*X^2) = _
    dsimp only [G, p]
    field_simp
    ring
  have hp : 6 ≤ m*(m-1) := by
    dsimp [m]
    nlinarith [(show 0 ≤ (r:ℚ) by positivity)]
  have he : 0 ≤ e := nonneg_of_mul_nonneg_right
    (by rw [eq]; linarith [h.1] : 0 ≤ 6*X^r*e) (by positivity)
  have he' (hr : 1 ≤ r) : 360*e ≤ 7*m*(m-1)*(m-2)*(m-3) := by
    have hc : 60*(m*(m-1)-6) ≤ 7*m*(m-1)*(m-2)*(m-3) := by
      obtain ⟨t, rfl⟩ : ∃ t, r = t+1 := ⟨r-1, by omega⟩
      dsimp [m]
      push_cast
      apply sub_nonneg.mp
      ring_nf
      positivity
    apply le_of_mul_le_mul_left _ (pow_pos hx r)
    linear_combination 60*eq + h.2 + hc
  refine ⟨he, ?_, he'⟩
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have := h.2
    rw [hr] at eq this
    norm_num at eq this
    have hm : m = 4 := by simp [m, hr]
    dsimp only [p]
    rw [hm] at eq ⊢
    linarith only [eq, this]
  · have hq : 7*m*(m-1)*(m-2)*(m-3) ≤ 360*p^2 := by
      dsimp [p, m]
      apply sub_nonneg.mp
      ring_nf
      positivity
    linarith [he' hr]

theorem estimate (n A : ℕ) (ha : 2 ≤ A) :
    let X : ℚ := 2*n+1
    let m : ℚ := A
    let p : ℚ := if A=2 then 1 else m*(m-1)/6
    let V : ℚ := 2^A*m*((∑ i ∈ Icc 1 n, i^(A-1) : ℕ) : ℚ) / X^A
    let e := (V-1)*(X^2)^2+p*X^2
    0 ≤ e ∧ e ≤ p^2 ∧ (5 ≤ A → 360*e ≤ 7*m*(m-1)*(m-2)*(m-3)) := by
  rcases ha.eq_or_lt with h|h
  · subst A
    have H := (firstTwo n).1
    dsimp only
    norm_num
    have hx : 0 < (2:ℚ)*n+1 := by positivity
    rw [H]
    constructor
    · field_simp
      linarith
    · field_simp
      linarith
  rcases (show 3 ≤ A by omega).eq_or_lt with h3|h3
  · subst A
    have H := (firstTwo n).2
    dsimp only
    norm_num
    have hx : 0 < (2:ℚ)*n+1 := by positivity
    rw [H]
    constructor
    · field_simp
      linarith
    · field_simp
      linarith
  obtain ⟨r, rfl⟩ : ∃ r, A = r+4 := ⟨A-4, by omega⟩
  have E := errorFour n r
  dsimp only at E ⊢
  rw [if_neg (by omega), show r+4-1 = r+3 by omega, ← pow_mul]
  push_cast
  exact ⟨E.1, E.2.1, fun h5 => E.2.2 (by omega)⟩

lemma powerError (b : ℕ) {z p v : ℚ} (hz : 0 < z) (hp : 0 ≤ p) (hpz : p ≤ z)
    (e : 0 ≤ (v-1)*z^2+p*z) (e' : (v-1)*z^2+p*z ≤ p^2) :
    0 ≤ (v^b-1)*z^2+b*p*z ∧ (v^b-1)*z^2+b*p*z ≤ (b*p)^2 := by
  have d : 0 ≤ (1-v)*z ∧ (1-v)*z ≤ p := by
    constructor <;> apply le_of_mul_le_mul_right _ hz <;> nlinarith
  have hv : 0 ≤ v := by nlinarith [d.2]
  have hv' : v ≤ 1 := by nlinarith [d.1]
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ]
    push_cast
    have nn := mul_nonneg (show 0 ≤ (b:ℚ)*p by positivity) d.1
    have le := mul_le_mul_of_nonneg_left d.2 (show 0 ≤ (b:ℚ)*p by positivity)
    constructor
    · linear_combination v * ih.1 + e + nn
    · have h := mul_le_mul_of_nonneg_left hv' (show 0 ≤ (v^b-1)*z^2+b*p*z from ih.1)
      have hl := mul_nonneg (show 0 ≤ (b:ℚ) by positivity) (sq_nonneg p)
      linear_combination h + ih.2 + e' + le + hl

/-! Compare the two expansions without implicit big-O terms. Here z is the
square of the centered endpoint, L is the smaller coefficient multiplied by b,
and P is the larger coefficient. -/

set_option maxHeartbeats 1500000 in
lemma ratioBound {B z L P u v W : ℚ} (hB : 5 ≤ B) (hz : B^2 ≤ z)
    (hp : 6*P=B*(B-1)) (hL : 0 ≤ L)
    (hu : 0 ≤ u) (hu' : u ≤ L^2) (hv : 0 ≤ v)
    (hv' : 360*v ≤ 7*B*(B-1)*(B-2)*(B-3))
    (hw : 0 ≤ W) (eq : W*(z^2-P*z+v)=z^2-L*z+u)
    (hgap : 25*(6*P-6*L)>21*(B-2)*(B-3) ∨
       (4*B^2 ≤ z ∧ 4*(6*P-6*L)>3*(B-2)*(B-3))) :
    0 < W-1 ∧ 5*z*(W-1) < B^2 ∧
    0 < z*(W-1)-(P-L) ∧ 30*z*(z*(W-1)-(P-L)) < B^4 := by
  have bpos : 0 < B := by linarith
  have ppos : 0 < P := by nlinarith
  have h2 : 0 < (B-2)*(B-3) := by nlinarith
  have small : L < P := by rcases hgap with l | ⟨_,l⟩ <;> linarith
  have pz : 6*P < z := by linarith
  have zpos : 0 < z := by linarith
  have wmul : W*(z-P) ≤ z := by
    apply le_of_mul_le_mul_right _ zpos
    have := mul_nonneg hL (show 0 ≤ z-L by linarith)
    linear_combination eq + hu' + this + (mul_nonneg hw hv)
  have w6 : 5*W ≤ 6 := by
    apply le_of_mul_le_mul_right _ zpos
    linear_combination 6*wmul + W * pz
  have vn : 60*v ≤ 7*P*(B-2)*(B-3) := by
    rw [show 7*B*(B-1)*(B-2)*(B-3) = 7*(6*P)*(B-2)*(B-3) by rw [hp]; ring] at hv'
    linarith
  have pos : W*v < P*(P-L) := by
    rcases hgap with l | ⟨zz,l⟩
    · linear_combination (P/150)*l + (1/50)*vn + (v/5)*w6
    · have w24 : 23*W ≤ 24 := by
        have h : 24*P < z := by linarith
        apply le_of_mul_le_mul_right _ zpos
        linear_combination 24*wmul + W * h
      have w8 : 14*W ≤ 15 := by linarith
      linear_combination (P/24)*l + (1/56)*vn + (v/14)*w8
  have idn : (z-P)*(z*(W-1)-(P-L)) = P*(P-L)+u-W*v := by
    linear_combination eq
  have pos' : 0 < z*(W-1)-(P-L) := by
    apply pos_of_mul_pos_right _ (show 0 ≤ z-P by linarith)
    rw [idn]
    linarith
  have posw : 0 < W-1 := pos_of_mul_pos_right (by linarith : 0 < z*(W-1)) zpos.le
  have le : (z-P)*(z*(W-1)-(P-L)) ≤ P^2 := by
    rw [idn]
    nlinarith only [hu', mul_nonneg hw hv, mul_nonneg hL (sub_nonneg.mpr small.le)]
  have lt : 36*P^2 < B^4 := by
    rw [show 36*P^2 = (6*P)^2 by ring, show B^4 = (B^2)^2 by ring]
    exact pow_lt_pow_left₀ (by linarith) (by linarith) (by decide)
  refine ⟨posw, ?_, pos', ?_⟩
  · have := mul_le_mul_of_nonneg_right w6 ppos.le
    linarith
  · have := mul_nonneg (sub_nonneg.mpr pz.le) pos'.le
    linarith

lemma ratioFirst {B z L P u v W : ℚ} (hB : 5 ≤ B) (hz : B^2 ≤ z)
    (hp : 6*P=B*(B-1)) (hL : 0 ≤ L) (hLp : 6*L < 5*P)
    (hu : 0 ≤ u) (hu' : u ≤ L^2) (hv : 0 ≤ v) (hv' : v ≤ P^2)
    (hw : 0 ≤ W) (eq : W*(z^2-P*z+v)=z^2-L*z+u) :
    0 < W-1 ∧ 5*z*(W-1) < B^2 := by
  have ppos : 0 < P := by linarith
  have pz : 6*P < z := by linarith
  have zpos : 0 < z := by linarith
  have wmul : W*(z-P) ≤ z := by
    apply le_of_mul_le_mul_right _ zpos
    have := mul_nonneg hL (show 0 ≤ z-L by linarith)
    linear_combination eq + hu' + this + (mul_nonneg hw hv)
  have w6 : 5*W ≤ 6 := by
    apply le_of_mul_le_mul_right _ zpos
    linear_combination 6*wmul + W * pz
  constructor
  · have hl : P^2 < (P-L)*z := by
      linear_combination (P/6) * pz + (z/6) * hLp
    have hpos : 0 < z^2-P*z+v := by nlinarith
    apply pos_of_mul_pos_right _ hpos.le
    linear_combination -eq + hl + hv' + hu
  · have := mul_le_mul_of_nonneg_right w6 ppos.le
    linarith

lemma coeffFirst (A b B : ℕ) (ha : 2 ≤ A) (hb : 4 ≤ b) (hB : b*(A-1)+2 ≤ B) :
    6*(b:ℚ)*(if A=2 then (6:ℚ) else A*((A:ℚ)-1)) < 5*B*((B:ℚ)-1) := by
  have lo : (b:ℚ)*(A-1:ℚ)+2 ≤ B := by
    have this : (b:ℚ)*((A-1:ℕ):ℚ)+2 ≤ B := by exact_mod_cast hB
    rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
  have le : 5*((b:ℚ)*(A-1:ℚ)+2)*(b*(A-1:ℚ)+1) ≤ 5*B*((B:ℚ)-1) := by
    have : 0 ≤ (A:ℚ)-1 := by exact sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ A by omega))
    gcongr
    linarith
  apply lt_of_lt_of_le _ le
  obtain ⟨t,rfl⟩ : ∃ t, b=t+4 := ⟨b-4,by omega⟩
  rcases ha.eq_or_lt with h|h
  · subst A
    rw [if_pos rfl]
    push_cast
    apply sub_pos.mp
    ring_nf
    positivity
  · obtain ⟨s,rfl⟩ : ∃ s, A=s+3 := ⟨A-3, by omega⟩
    rw [if_neg (by omega)]
    push_cast
    apply sub_pos.mp
    ring_nf
    positivity

set_option maxHeartbeats 900000 in
lemma coeffGap (A b B X : ℕ) (ha : 2 ≤ A) (hb : 6 ≤ b) (hB : b*A ≤ B+3)
    (hcase : 7 ≤ b ∨ A ≤ 80 ∨ 2*B ≤ X) :
    let l := (b:ℚ)*(if A=2 then (6:ℚ) else A*((A:ℚ)-1))
    let g : ℚ := B*((B:ℚ)-1)-l
    25*g > 21*((B:ℚ)-2)*(B-3) ∨
    (4*(B:ℚ)^2 ≤ (X:ℚ)^2 ∧ 4*g > 3*((B:ℚ)-2)*(B-3)) := by
  intro l g
  have blo : (b:ℚ)*A ≤ B+3 := by exact_mod_cast hB
  have ap : (2:ℚ) ≤ A := by exact_mod_cast ha
  have bp : (6:ℚ) ≤ b := by exact_mod_cast hb
  have t : 0 ≤ (b:ℚ)*A-3 := by nlinarith
  have f : ((b:ℚ)*A-3)^2 ≤ (B:ℚ)^2 :=
    pow_le_pow_left₀ t (by linarith) _
  by_cases z : 7 ≤ b ∨ A ≤ 80
  · left
    suffices h : 0 < 4*((b:ℚ)*A)^2+56*b*A-330-25*l by
      dsimp only [g]
      linarith only [h,f,blo]
    dsimp only [l]
    split_ifs with h
    · subst A
      push_cast
      nlinarith
    · by_cases hh : 7 ≤ b
      · have : (7:ℚ) ≤ b := by exact_mod_cast hh
        have h1 := mul_nonneg (show 0 ≤ 4*(b:ℚ)-25 by linarith)
          (show 0 ≤ (b:ℚ)*A^2 by positivity)
        nlinarith
      · have hb6 : (b:ℚ) = 6 := by exact_mod_cast (show b=6 by omega)
        have hu : (A:ℚ) ≤ 80 := by exact_mod_cast (show A ≤ 80 by omega)
        rw [hb6]
        nlinarith
  · right
    have le : 2*(B:ℚ) ≤ X := by exact_mod_cast (show 2*B ≤ X by omega)
    refine ⟨by nlinarith, ?_⟩
    suffices h : 0 < ((b:ℚ)*A)^2+5*b*A-42-4*l by
      dsimp only [g]
      linarith only [h,f,blo]
    dsimp only [l]
    rw [if_neg (by omega)]
    have h1 := mul_nonneg (show 0 ≤ (b:ℚ)-4 by linarith)
      (show 0 ≤ (b:ℚ)*A^2 by positivity)
    nlinarith

lemma normalizedPower (A B b d u v : ℕ) {X : ℚ} (hx : 0 < X)
    (hB : 0 < B) (hd : A*b = B+d) (he : u^b=v) :
    (2^A*(A:ℚ)*u / X^A)^b =
      ((2:ℚ)^d*A^b/(B*X^d))*(2^B*(B:ℚ)*v/X^B) := by
  have hb' : (0:ℚ) < B := by exact_mod_cast hB
  have h : (u:ℚ)^b=v := by exact_mod_cast he
  rw [div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, hd, pow_add, pow_add, h]
  field_simp

set_option maxHeartbeats 3200000 in
lemma comparison (A B b d n : ℕ) (ha : 2 ≤ A) (hb : 4 ≤ b) (hB : b*(A-1)+2 ≤ B)
    (hd : A*b=B+d) (hx : B ≤ 2*n+1)
    (he : (∑ i ∈ Icc 1 n, i^(A-1))^b = ∑ i ∈ Icc 1 n, i^(B-1)) :
    let X : ℚ := 2*n+1
    let W := (2:ℚ)^d*A^b/(B*X^d)
    let L := (b:ℚ)*(if A=2 then (6:ℚ) else A*((A:ℚ)-1))
    let P := (B:ℚ)*(B-1)
    (0 < W-1 ∧ 5*X^2*(W-1) < B^2) ∧
    (6 ≤ b → d ≤ 3 → (7 ≤ b ∨ A ≤ 80 ∨ 2*B ≤ 2*n+1) →
       0 < 6*X^2*(W-1)-(P-L) ∧ 5*X^2*(6*X^2*(W-1)-(P-L)) < B^4) := by
  intro X W L P
  have bn : 5 ≤ B := by nlinarith [show 1 ≤ A-1 by omega]
  have b5 : (5:ℚ) ≤ B := by exact_mod_cast bn
  have xB : (B:ℚ) ≤ X := by dsimp [X]; exact_mod_cast hx
  have xp : 0 < X := by linarith
  have xB2 : (B:ℚ)^2 ≤ X^2 := pow_le_pow_left₀ (by positivity) xB _
  let f (t : ℕ) := 2^t*(t:ℚ)*((∑ i ∈ Icc 1 n, i^(t-1) : ℕ) : ℚ) / X^t
  let p : ℚ := if A=2 then 1 else A*((A:ℚ)-1)/6
  let q : ℚ := B*((B:ℚ)-1)/6
  let z := X^2
  have el : L=6*b*p := by dsimp only [L, p]; split <;> ring
  have ep : P=6*q := by dsimp only [P, q]; ring
  have ep' : 6*q=B*((B:ℚ)-1) := ep.symm
  have hp0 : 0 ≤ p := by
    have := (show (2:ℚ) ≤ A by exact_mod_cast ha)
    dsimp only [p]
    split <;> nlinarith
  have hl := coeffFirst A b B ha hb hB
  change 6*(b:ℚ)*(if A=2 then (6:ℚ) else A*((A:ℚ)-1)) < 5*B*((B:ℚ)-1) at hl
  have hl' : 6*((b:ℚ)*p) < 5*q := by
    have : 6*L < 5*P := by dsimp only [L,P]; linarith only [hl]
    linarith only [this,el,ep]
  have hpz : p ≤ z := by
    have : (4:ℚ) ≤ b := by exact_mod_cast hb
    dsimp only [z]
    nlinarith
  have hA := estimate n A ha
  have hB' := estimate n B (by omega)
  dsimp only at hB'
  rw [if_neg (by omega)] at hB'
  let u := (f A ^ b-1)*z^2+b*p*z
  let v := (f B-1)*z^2+q*z
  have hu : 0 ≤ u ∧ u ≤ (b*p)^2 :=
    powerError b (by dsimp only [z]; positivity) hp0 hpz hA.1 hA.2.1
  have hv : 0 ≤ v ∧ v ≤ q^2 := ⟨hB'.1,hB'.2.1⟩
  have hv' : 360*v ≤ 7*B*((B:ℚ)-1)*(B-2)*(B-3) := hB'.2.2 bn
  have hw : 0 ≤ W := by dsimp only [W]; positivity
  have hf : f A ^ b = W * f B := normalizedPower A B b d _ _ xp (by omega) hd he
  have eq : W*(z^2-q*z+v)=z^2-b*p*z+u := by
    dsimp only [u,v]
    rw [hf]
    ring
  have hnp : 0 ≤ (b:ℚ)*p := by positivity
  refine ⟨ratioFirst b5 xB2 ep' hnp hl' hu.1 hu.2 hv.1 hv.2 hw eq, ?_⟩
  intro b6 d3 hcase
  have gap := coeffGap A b B (2*n+1) ha b6 (by rw [mul_comm]; omega) hcase
  dsimp only at gap
  push_cast at gap
  change 25*(P-L) > _ ∨ (4*(B:ℚ)^2 ≤ X^2 ∧ 4*(P-L) > _) at gap
  rw [ep, el, mul_assoc (6:ℚ) (b:ℚ) p] at gap
  have h := (ratioBound b5 xB2 ep' hnp hu.1 hu.2 hv.1 hv' hw eq gap).2.2
  rw [ep, el]
  constructor
  · linear_combination 6*h.1
  · linear_combination h.2

/-! The two rounding tests below are entirely integral. In the first one the
strict gap Y - BX is an integer. In the second one we keep six times the next
coefficient to avoid any divisibility convention about halves or thirds. -/

lemma oneTest (B X Y : ℕ) (hb : 0 < B) (hx : 0 < X)
    (h : let w := (Y:ℚ)/(B*X)
         0 < w-1 ∧ 5*(X:ℚ)^2*(w-1) < B^2) :
    B*X < Y ∧ 5*X*(Y-B*X) < B^3 := by
  dsimp only at h
  have hp : (0:ℚ) < B := by exact_mod_cast hb
  have hq : (0:ℚ) < X := by exact_mod_cast hx
  have he : (Y:ℚ)/(B*X)*(B*X)=Y := div_mul_cancel₀ _ (by positivity)
  have hlo : (B:ℚ)*X < Y := by
    linear_combination ((B:ℚ)*X)*h.1 + he
  have hhi : 5*(X:ℚ)*Y < B^3+5*B*X^2 := by
    linear_combination (B:ℚ)*h.2 - (5*(X:ℚ))*he
  have lt : B*X < Y := by exact_mod_cast hlo
  have le : 5*X*Y < B^3+5*B*X^2 := by exact_mod_cast hhi
  refine ⟨lt, ?_⟩
  have eq : Y-B*X+B*X = Y := Nat.sub_add_cancel lt.le
  nlinarith only [le, congrArg (fun t => 5*X*t) eq]

lemma moreTest (B X Y T P L : ℕ) (hb : 0 < B) (hx : 0 < X) (ht : 0 < T)
    (h : let w := (Y:ℚ)/(B*(T*X^2:ℚ))
         (0 < w-1 ∧ 5*(X:ℚ)^2*(w-1) < B^2) ∧
         (0 < 6*(X:ℚ)^2*(w-1)-(P-L:ℚ) ∧
          5*(X:ℚ)^2*(6*(X:ℚ)^2*(w-1)-(P-L:ℚ)) < B^4)) :
    let R := 6*Y+L*B*T - (6*X^2+P)*B*T
    B*T*X^2 < Y ∧ 5*Y < 5*B*T*X^2+B^3*T ∧ 0 < R ∧ 5*X^2*R < B^5*T := by
  intro R
  let w := (Y:ℚ)/(B*(T*X^2:ℚ))
  have b : (0:ℚ) < B := by exact_mod_cast hb
  have x : (0:ℚ) < X := by exact_mod_cast hx
  have t : (0:ℚ) < T := by exact_mod_cast ht
  have he : w*(B*(T*X^2:ℚ))=Y := div_mul_cancel₀ _ (by positivity)
  have h1 : (B:ℚ)*T*X^2 < Y := by
    linear_combination ((B:ℚ)*T*X^2)*h.1.1 + he
  have h2 : 5*(Y:ℚ) < 5*B*T*X^2+(B:ℚ)^3*T := by
    linear_combination ((B:ℚ)*T)*h.1.2 - 5*he
  have h3 : (6*(X:ℚ)^2+P)*B*T < 6*(Y:ℚ)+L*B*T := by
    linear_combination ((B:ℚ)*T)*h.2.1 + 6*he
  have h3' : (6*X^2+P)*B*T < 6*Y+L*B*T := by exact_mod_cast h3
  have h4 : 5*(X:ℚ)^2*(6*Y+L*B*T-(6*(X:ℚ)^2+P)*B*T) < (B:ℚ)^5*T := by
    linear_combination ((B:ℚ)*T)*h.2.2 - (30*(X:ℚ)^2)*he
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, Nat.sub_pos_of_lt h3', ?_⟩
  have e : (R:ℚ) = 6*Y+L*B*T-(6*(X:ℚ)^2+P)*B*T := by
    dsimp only [R]
    rw [Nat.cast_sub h3'.le]
    push_cast
    rfl
  rw [← e] at h4
  exact_mod_cast h4

theorem oneHigh (A B b n : ℕ) (ha : 2 ≤ A) (hb : 4 ≤ b)
    (hd : A*b=B+1) (hx : B ≤ 2*n+1)
    (he : (∑ i ∈ Icc 1 n, i^(A-1))^b = ∑ i ∈ Icc 1 n, i^(B-1)) :
    let X := 2*n+1
    let Y := 2*A^b
    B*X < Y ∧ 5*X*(Y-B*X) < B^3 := by
  have hB : b*(A-1)+2 ≤ B := by
    have := Nat.le_mul_of_pos_left b (show 0 < A by omega)
    rw [Nat.mul_sub, mul_comm b A]
    omega
  have bpos : 0 < B := by omega
  have h := (comparison A B b 1 n ha hb hB hd hx he).1
  apply oneTest B (2*n+1) (2*A^b) bpos (by omega)
  dsimp only at h ⊢
  push_cast
  rwa [pow_one, pow_one] at h

theorem moreHigh (A B b n j : ℕ) (ha : 2 ≤ A) (hb : 6 ≤ b) (hj : j ≤ 1)
    (hd : A*b=B+(j+2)) (hx : B ≤ 2*n+1) (hcase : 7 ≤ b ∨ A ≤ 80 ∨ 2*B ≤ 2*n+1)
    (he : (∑ i ∈ Icc 1 n, i^(A-1))^b = ∑ i ∈ Icc 1 n, i^(B-1)) :
    let X := 2*n+1
    let T := X^j
    let Y := 2^(j+2)*A^b
    let P := B*(B-1)
    let L := b*(if A=2 then 6 else A*(A-1))
    let R := 6*Y+L*B*T - (6*X^2+P)*B*T
    B*T*X^2 < Y ∧ 5*Y < 5*B*T*X^2+B^3*T ∧ 0 < R ∧ 5*X^2*R < B^5*T := by
  have hB : b*(A-1)+2 ≤ B := by
    have := Nat.le_mul_of_pos_left b (show 0 < A by omega)
    rw [Nat.mul_sub, mul_comm b A]
    omega
  have bpos : 0 < B := by omega
  have h := comparison A B b (j+2) n ha (by omega) hB hd hx he
  intro X T Y P L R
  apply moreTest B X Y T P L bpos (by dsimp [X]; omega) (by dsimp [T,X]; positivity)
  have hc := And.intro h.1 (h.2 hb (by omega) hcase)
  dsimp only [T, Y, P, L, X] at *
  simp only [Nat.cast_mul, Nat.cast_ite, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    Nat.cast_sub (show 1 ≤ A by omega), Nat.cast_sub (show 1 ≤ B by omega)]
  rw [← pow_add (2*(n:ℚ)+1) j 2]
  exact hc

lemma grow {C D A k r b : ℕ} (hk : 0 < k) (hb : k ≤ b)
    (start : C*k^r ≤ D*A^k) (rate : (k+1)^r ≤ A*k^r) :
    C*b^r ≤ D*A^b := by
  induction b, hb using Nat.le_induction with
  | base => exact start
  | succ b hb ih =>
    have inc : (b+1)^r ≤ A*b^r := by
      apply le_of_mul_le_mul_right _ (pow_pos hk r)
      calc
        _ = ((b+1)*k)^r := (mul_pow _ _ _).symm
        _ ≤ ((k+1)*b)^r := Nat.pow_le_pow_left (by nlinarith) r
        _ = (k+1)^r*b^r := mul_pow _ _ _
        _ ≤ A*k^r*b^r := Nat.mul_le_mul_right _ rate
        _ = _ := by ring
    calc
      _ ≤ C*(A*b^r) := Nat.mul_le_mul_left C inc
      _ = C*b^r*A := by ring
      _ ≤ D*A^b*A := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [pow_succ]; ring

/- At the first diagonal the only candidates are at most three below the
integer quotient. The two exponent bounds are uniform in the endpoint. -/
set_option maxHeartbeats 1500000 in
lemma oneLimits (A b B X : ℕ) (ha : 2 ≤ A) (hb : 5 ≤ b)
    (hd : A*b=B+1) (hx : B ≤ X)
    (h : B*X < 2*A^b ∧ 5*X*(2*A^b-B*X) < B^3) :
    b ≤ 17 ∧ A ≤ 74 ∧ 50*A^b < 6*B^4 ∧ X ≤ 2*A^b/B ∧ 2*A^b/B ≤ X+3 := by
  let D := 2*A^b-B*X
  have eq : D+B*X=2*A^b := Nat.sub_add_cancel h.1.le
  have dp : 0 < D := Nat.sub_pos_of_lt h.1
  have bp : 0 < B := by nlinarith
  have xp : 0 < X := by omega
  have he : 5*X*D < B^3 := h.2
  have hl : 5*X < B^3 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ dp) he
  have ht : 5*D < B*X := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le X)
    have hz : B^3 ≤ X*(B*X) := by
      calc
        _ = B*(B*B) := by ring
        _ ≤ _ := by gcongr
    nlinarith only [he,hz]
  have hy : 50*A^b < 6*B^4 := by
    linear_combination 5*ht + (6*B)*hl - 25*eq
  have ht' : 50*A^b < 6*(A*b)^4 := hy.trans_le (by gcongr; omega)
  have bu : b ≤ 17 := by
    by_contra! h18
    have gh : 6*b^4 ≤ 50*2^(b-4) := by
      have z := grow (C:=6*2^4) (D:=50) (A:=2) (k:=18) (r:=4)
        (by decide) h18 (by decide) (by decide)
      apply le_of_mul_le_mul_right _ (show (0:ℕ)<2^4 by decide)
      rw [mul_assoc 50, ← pow_add, Nat.sub_add_cancel (by omega)]
      nlinarith only [z]
    have gt : 6*b^4 ≤ 50*A^(b-4) := gh.trans (by gcongr)
    apply ht'.not_ge
    rw [mul_pow]
    calc
      _ = 6*b^4*A^4 := by ring
      _ ≤ 50*A^(b-4)*A^4 := Nat.mul_le_mul_right _ gt
      _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega)]
  have au : A ≤ 74 := by
    by_contra! h75
    have gh := grow (C:=6*A^4) (D:=50) (A:=A) (k:=5) (r:=4) (by decide) hb
      (by rw [show A^5=A^4*A by ring]; nlinarith [Nat.mul_le_mul_left (A^4) h75])
      (by norm_num; omega)
    rw [mul_pow, ← mul_assoc] at ht'
    exact ht'.not_ge gh
  have du : D < 4*B := by
    have gh := grow (C:=6*A^3) (D:=200) (A:=A) (k:=5) (r:=3) (by decide) hb
      (by rw [show A^5=A^3*A^2 by ring]
          have : 4 ≤ A^2 := by nlinarith
          nlinarith [Nat.mul_le_mul_left (A^3) this])
      (by norm_num; omega)
    have e : 6*B^3 ≤ 200*A^b := by
      calc
        _ ≤ 6*(A*b)^3 := by gcongr; omega
        _ = 6*A^3*b^3 := by ring
        _ ≤ _ := gh
    have l : 50*A^b*D < 6*B^4 := by
      have lt : 50*A^b < 30*B*X := by linarith
      have ll := Nat.mul_le_mul_right D lt.le
      nlinarith only [ll, Nat.mul_lt_mul_of_pos_left he (show 0 < 6*B by positivity)]
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (50*A^b))
    nlinarith only [l, Nat.mul_le_mul_right B e]
  refine ⟨bu,au,hy,(Nat.le_div_iff_mul_le bp).mpr (by rw [mul_comm];exact h.1.le), ?_⟩
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul bp]
  nlinarith

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
lemma oneList (A b B n : ℕ) (ha : 2 ≤ A) (hb : 5 ≤ b) (hn : 5 ≤ n)
    (hd : A*b=B+1) (hx : B ≤ 2*n+1)
    (h : B*(2*n+1) < 2*A^b ∧ 5*(2*n+1)*(2*A^b-B*(2*n+1)) < B^3) :
    A=2 ∧ ((b=6 ∧ n=5) ∨ (b=7 ∧ n=9) ∨ (b=8 ∧ n=16) ∨ (b=11 ∧ n=97)) := by
  have check : (List.range 18).all (fun t => (List.range 75).all (fun a =>
      let k := a*t-1
      let y := 2*a^t
      if 5 ≤ t ∧ 2 ≤ a ∧ 25*y < 6*k^4 then
        (List.range 4).all fun j =>
          let x := y/k-j
          decide (11 ≤ x → k ≤ x → x%2=1 → k*x < y → 5*x*(y-k*x)<k^3 →
            a=2 ∧ ((t=6 ∧ x=11) ∨ (t=7 ∧ x=19) ∨ (t=8 ∧ x=33) ∨ (t=11 ∧ x=195)))
      else true)) = true := by decide +kernel
  obtain ⟨bu,au,lt,lo,hi⟩ := oneLimits A b B (2*n+1) ha hb hd hx h
  simp only [List.all_eq_true, List.mem_range] at check
  have c := check b (by omega) A (by omega)
  rw [show A*b-1=B by omega, if_pos ⟨hb,ha,by linarith only [lt]⟩] at c
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at c
  specialize c (2*A^b/B-(2*n+1)) (by omega)
  rw [Nat.sub_sub_self lo] at c
  specialize c (by omega) hx (by omega) h.1 h.2
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem oneImpossibleHigh (A b B n : ℕ) (ha : 2 ≤ A) (hb : 5 ≤ b) (hn : 5 ≤ n)
    (hd : A*b=B+1) (hx : B ≤ 2*n+1) :
    (∑ i ∈ Icc 1 n, i^(A-1))^b ≠ ∑ i ∈ Icc 1 n, i^(B-1) := by
  intro he
  have h := oneHigh A B b n ha (by omega) hd hx he
  obtain ⟨rfl,⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := oneList A b B n ha hb hn hd hx h
  all_goals
    rw [Nat.eq_sub_of_add_eq hd.symm] at he
    exact absurd he (by decide +kernel)

/- The following prerequisites through F3 are adapted from @wispiANt's
merged reduction mo-144208.R1.H4.R1. They include the 2-adic power-sum
valuation, the square and cube cases, and the uncentered comparison bounds.
We repeat the lemmas here because the two alternative reductions have to be
independent modules. -/
namespace EarlyPower
lemma dvd_of_eq (a b c : ℤ) (h : a ∣ b) (e : b = c) : a ∣ c := e ▸ h

lemma icc_eq_P (c n : ℕ) (hc : 0 < c) :
    ((∑ k ∈ Icc 1 n, k ^ c : ℕ) : ℤ) = (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ c) := by
  induction n with
  | zero => simp [hc.ne']
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Nat.cast_add, ih,
      Finset.sum_range_succ _ (n + 1)]
    push_cast; ring

lemma shift_dvd (y x : ℤ) (c : ℕ) : y ∣ (x + y) ^ c - x ^ c := by
  simpa using sub_dvd_pow_sub_pow (x + y) x c

lemma P_double (j c : ℕ) : (∑ k ∈ Finset.range (2 ^ (j + 1 + 1)), (k : ℤ) ^ c) =
    (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) + ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1)) ^ c := by
  rw [show 2 ^ (j + 1 + 1) = 2 ^ (j + 1) + 2 ^ (j + 1) by ring, Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  push_cast; ring

lemma E_dvd (j c : ℕ) : (2 : ℤ) ^ j ∣ (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [P_double]
    have h1 : (2 : ℤ) ^ (j + 1) ∣
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1)) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro x _
      exact shift_dvd _ _ _
    have h2 : (2 : ℤ) ^ (j + 1) ∣ 2 * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      rw [pow_succ']; exact mul_dvd_mul_left 2 ih
    have := dvd_add h2 h1
    exact dvd_of_eq _ _ _ this (by ring)

lemma block (j c m : ℕ) :
    (2 : ℤ) ^ (2 * j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) - m * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : (∑ k ∈ Finset.range (2 ^ (j + 1) * (m + 1)), (k : ℤ) ^ c) = (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) +
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1) * m) ^ c := by
      rw [show 2 ^ (j + 1) * (m + 1) = 2 ^ (j + 1) * m + 2 ^ (j + 1) by ring,
        Finset.sum_range_add]
      congr 1; apply Finset.sum_congr rfl; intro x _; push_cast; ring
    have hb : (2 : ℤ) ^ (2 * j + 1) ∣
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1) * m) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      have hE := E_dvd j (c - 1)
      have e : ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1) * m) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c)
          = ∑ x ∈ range (2 ^ (j + 1)), (((x : ℤ) + 2 ^ (j + 1) * m) ^ c
              - (x : ℤ) ^ (c - 1) * (2 ^ (j + 1) * m) * c - (x : ℤ) ^ c)
            + (2 ^ (j + 1) * m * c) * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (c - 1)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro x _; ring
      rw [e]
      apply dvd_add
      · apply Finset.dvd_sum
        intro x _
        have hs := sq_dvd_add_pow_sub_sub ((2 : ℤ) ^ (j + 1) * m) (x : ℤ) c
        have h4 : (2 : ℤ) ^ (2 * j + 1) ∣ ((2 : ℤ) ^ (j + 1) * m) ^ 2 :=
          ⟨2 * m ^ 2, by ring⟩
        exact h4.trans hs
      · obtain ⟨r, hr⟩ := hE
        exact ⟨m * c * r, by rw [hr]; ring⟩
    have := dvd_add ih hb
    exact dvd_of_eq _ _ _ this (by rw [hsplit]; push_cast; ring)

lemma Ev (j c : ℕ) (hc : Even c) (hc0 : c ≠ 0) :
    (2 : ℤ) ^ (j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) - 2 ^ j := by
  induction j with
  | zero => simp [Finset.sum_range_succ, hc0]
  | succ j ih =>
    rw [P_double]
    have h1 : (2 : ℤ) ^ (j + 1 + 1) ∣
        ∑ x ∈ range (2 ^ (j + 1)), ((x : ℤ) + 2 ^ (j + 1)) ^ c - (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro x _
      have hs := sq_dvd_add_pow_sub_sub ((2 : ℤ) ^ (j + 1)) (x : ℤ) c
      obtain ⟨d, hd⟩ := hc
      have hcd : (c : ℤ) = 2 * d := by rw [hd]; push_cast; ring
      have h3 : (2 : ℤ) ^ (j + 1 + 1) ∣ (x : ℤ) ^ (c - 1) * 2 ^ (j + 1) * c :=
        ⟨(x : ℤ) ^ (c - 1) * d, by rw [hcd]; ring⟩
      have h4 : (2 : ℤ) ^ (j + 1 + 1) ∣ ((2 : ℤ) ^ (j + 1)) ^ 2 := ⟨2 ^ j, by ring⟩
      have := dvd_add (h4.trans hs) h3
      convert this using 1; ring
    have h2 : (2 : ℤ) ^ (j + 1 + 1) ∣ 2 * ((∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) - 2 ^ j) := by
      rw [pow_succ']; exact mul_dvd_mul_left 2 ih
    exact dvd_of_eq _ _ _ (dvd_add h2 h1) (by ring)

lemma reflect_sum (q c : ℕ) :
    ∑ k ∈ range (q + 1), ((q : ℤ) - k) ^ c = ∑ k ∈ range (q + 1), (k : ℤ) ^ c := by
  have h := Finset.sum_range_reflect (fun k : ℕ => (k : ℤ) ^ c) (q + 1)
  rw [← h]
  apply Finset.sum_congr rfl
  intro k hk
  rw [Finset.mem_range] at hk
  have e : q + 1 - 1 - k = q - k := by omega
  simp only [e]
  rw [Nat.cast_sub (by omega)]

lemma pair (q c : ℕ) (hc : Odd c) : (q : ℤ) ^ 2 ∣ 2 * ∑ k ∈ range (q + 1), (k : ℤ) ^ c
    - c * q * ∑ k ∈ range (q + 1), (k : ℤ) ^ (c - 1) := by
  have e : 2 * ∑ k ∈ range (q + 1), (k : ℤ) ^ c - c * q * ∑ k ∈ range (q + 1), (k : ℤ) ^ (c - 1)
      = ∑ k ∈ range (q + 1), (((q : ℤ) - k) ^ c + (k : ℤ) ^ c - c * q * (k : ℤ) ^ (c - 1)) := by
    rw [two_mul]
    nth_rewrite 1 [← reflect_sum q c]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [e]
  apply Finset.dvd_sum
  intro k _
  have hs := sq_dvd_add_pow_sub_sub (q : ℤ) (-(k : ℤ)) c
  have e1 : (-(k : ℤ)) ^ c = -(k : ℤ) ^ c := hc.neg_pow _
  have e2 : (-(k : ℤ)) ^ (c - 1) = (k : ℤ) ^ (c - 1) := (Nat.Odd.sub_odd hc odd_one).neg_pow _
  rw [e1, e2] at hs
  convert hs using 1; ring

lemma Od (j c : ℕ) (hc : Odd c) (hc3 : 3 ≤ c) :
    (2 : ℤ) ^ (2 * j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) - c * 2 ^ (2 * j) := by
  have hp := pair (2 ^ (j + 1)) c hc
  rw [Finset.sum_range_succ, Finset.sum_range_succ] at hp
  rw [show ∑ k ∈ range (2 ^ (j + 1)), (k : ℤ) ^ c = (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) from rfl,
    show ∑ k ∈ range (2 ^ (j + 1)), (k : ℤ) ^ (c - 1) = (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (c - 1)) from rfl] at hp
  push_cast at hp
  have h1 := Ev j (c - 1) (Nat.Odd.sub_odd hc odd_one) (by omega)
  obtain ⟨d, rfl⟩ := hc
  simp only [Nat.add_sub_cancel] at hp h1
  set A := (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (2 * d + 1))
  set B := (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ (2 * d))
  have key : (2 : ℤ) ^ (2 * j + 1 + 1) ∣ 2 * (A - ((2 * d + 1 : ℕ) : ℤ) * 2 ^ (2 * j)) := by
    have e : 2 * (A - ((2 * d + 1 : ℕ) : ℤ) * 2 ^ (2 * j)) =
        (2 * (A + ((2 : ℤ) ^ (j + 1)) ^ (2 * d + 1)) - (2 * (d : ℤ) + 1) * 2 ^ (j + 1) *
          (B + ((2 : ℤ) ^ (j + 1)) ^ (2 * d)))
        + (2 * (d : ℤ) + 1) * (2 ^ (j + 1) * (B - 2 ^ j))
        + (2 * (d : ℤ) - 1) * ((2 : ℤ) ^ (j + 1)) ^ (2 * d + 1) := by
      push_cast; ring
    rw [e, show (2 : ℤ) ^ (2 * j + 1 + 1) = ((2 : ℤ) ^ (j + 1)) ^ 2 by ring]
    refine dvd_add (dvd_add hp ?_) ?_
    · apply dvd_mul_of_dvd_right
      rw [sq]; exact mul_dvd_mul_left _ h1
    · apply dvd_mul_of_dvd_right
      exact pow_dvd_pow _ (by omega)
  rw [pow_succ'] at key
  exact (mul_dvd_mul_iff_left two_ne_zero).mp key

lemma not_dvd_of (e : ℕ) (S u : ℤ) (hu : Odd u) (h : (2 : ℤ) ^ (e + 1) ∣ S - u * 2 ^ e) :
    ¬ (2 : ℤ) ^ (e + 1) ∣ S := by
  intro hS
  have h2 : (2 : ℤ) ^ (e + 1) ∣ u * 2 ^ e := by
    have := dvd_sub hS h; simpa using this
  rw [pow_succ, mul_comm u] at h2
  have := (mul_dvd_mul_iff_left (pow_ne_zero e two_ne_zero)).mp h2
  exact (Int.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr this)

lemma core (c j m : ℕ) (hm : Odd m) (hc : 0 < c) (hc1 : c ≠ 1) :
    ∃ e : ℕ, ∃ u : ℤ, e ≤ 2 * j ∧ Odd u ∧
      (2 : ℤ) ^ (e + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) - u * 2 ^ e ∧
      (2 : ℤ) ^ (e + 1) ∣ ((2 : ℤ) ^ (j + 1) * m) ^ c := by
  have hb := block j c m
  rcases Nat.even_or_odd c with hce | hco
  · refine ⟨j, m, by omega, by exact_mod_cast hm, ?_, ?_⟩
    · have hev := Ev j c hce (by omega)
      have hb' : (2 : ℤ) ^ (j + 1) ∣ (∑ k ∈ Finset.range (2 ^ (j + 1) * m), (k : ℤ) ^ c) - m * (∑ k ∈ Finset.range (2 ^ (j + 1)), (k : ℤ) ^ c) :=
        (pow_dvd_pow 2 (by omega)).trans hb
      have := dvd_add hb' (dvd_mul_of_dvd_right hev (m : ℤ))
      exact dvd_of_eq _ _ _ this (by ring)
    · exact (dvd_mul_right _ _).trans (dvd_pow_self _ (by omega))
  · refine ⟨2 * j, (m : ℤ) * c, le_refl _, ?_, ?_, ?_⟩
    · exact Odd.mul (by exact_mod_cast hm) (by exact_mod_cast hco)
    · have hod := Od j c hco (by obtain ⟨d, hd⟩ := hco; omega)
      have := dvd_add hb (dvd_mul_of_dvd_right hod (m : ℤ))
      exact dvd_of_eq _ _ _ this (by ring)
    · rw [mul_pow]
      apply dvd_mul_of_dvd_left
      rw [← pow_mul]
      have hc3 : 3 ≤ c := by obtain ⟨d, hd⟩ := hco; omega
      exact pow_dvd_pow _ (by nlinarith)

lemma tri_eq (n : ℕ) : n * (n + 1) = (n * (n + 1) / 2) * 2 :=
  (Nat.div_mul_cancel (Nat.even_mul_succ_self n).two_dvd).symm

theorem pow_two_dvd_powersum (c n T : ℕ) (hc : 0 < c) (hT : 2 ^ T ∣ n * (n + 1) / 2) :
    2 ^ T ∣ ∑ k ∈ Finset.Icc 1 n, k ^ c := by
  have h2 : 2 ^ (T + 1) ∣ n * (n + 1) := by
    rw [tri_eq, pow_succ]; exact mul_dvd_mul_right hT 2
  rw [← Int.natCast_dvd_natCast, icc_eq_P c n hc]
  push_cast
  have hblk : ∀ m : ℕ, (2 : ℤ) ^ T ∣ (∑ k ∈ Finset.range (2 ^ (T + 1) * m), (k : ℤ) ^ c) := by
    intro m
    have hb := block T c m
    have hE := E_dvd T c
    have h1 : (2 : ℤ) ^ T ∣ (∑ k ∈ Finset.range (2 ^ (T + 1) * m), (k : ℤ) ^ c) - m * (∑ k ∈ Finset.range (2 ^ (T + 1)), (k : ℤ) ^ c) :=
      (pow_dvd_pow 2 (by omega)).trans hb
    have := dvd_add h1 (dvd_mul_of_dvd_right hE (m : ℤ))
    simpa using this
  rcases Nat.even_or_odd n with hne | hno
  · have hco : Nat.Coprime (2 ^ (T + 1)) (n + 1) :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hne.add_one)
    obtain ⟨m, hm⟩ := hco.dvd_of_dvd_mul_right h2
    rw [Finset.sum_range_succ, show ∑ k ∈ range n, (k : ℤ) ^ c = (∑ k ∈ Finset.range n, (k : ℤ) ^ c) from rfl, hm]
    apply dvd_add (hblk m)
    push_cast
    exact (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _).trans (dvd_pow_self _ (by omega))
  · have hco : Nat.Coprime (2 ^ (T + 1)) n :=
      Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hno)
    obtain ⟨m, hm⟩ := hco.dvd_of_dvd_mul_left h2
    rw [hm]; exact hblk m

lemma sum_one (n : ℕ) : (∑ k ∈ Icc 1 n, k ^ 1) * 2 = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (by omega), add_mul, ih]; ring

theorem not_pow_two_dvd_powersum (c n T : ℕ) (hc : 0 < c) (hn : 0 < n)
    (hT : ¬ 2 ^ (T + 1) ∣ n * (n + 1) / 2) :
    ¬ 2 ^ (2 * T + 1) ∣ ∑ k ∈ Finset.Icc 1 n, k ^ c := by
  by_cases hc1 : c = 1
  · subst hc1
    have hS : n * (n + 1) / 2 = ∑ k ∈ Icc 1 n, k ^ 1 :=
      Nat.div_eq_of_eq_mul_left (by norm_num) (sum_one n).symm
    rw [← hS]
    intro h
    exact hT ((pow_dvd_pow 2 (by omega)).trans h)
  -- the even one among n, n+1
  have key : ∀ E : ℕ, E ≠ 0 → Even E → ∀ o : ℕ, n * (n + 1) = E * o →
      ∃ j m : ℕ, Odd m ∧ E = 2 ^ (j + 1) * m ∧ j ≤ T := by
    intro E hE0 hEe o ho
    obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd hE0
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
      rcases k with _ | j
      · exfalso; rw [pow_zero, one_mul] at hkm; rw [hkm] at hEe
        exact (Nat.not_even_iff_odd.mpr hm) hEe
      · exact ⟨j, rfl⟩
    refine ⟨j, m, hm, hkm, ?_⟩
    by_contra hj
    apply hT
    have : n * (n + 1) / 2 = 2 ^ j * (m * o) := by
      apply Nat.div_eq_of_eq_mul_left (by norm_num)
      rw [ho, hkm]; ring
    rw [this]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _
  rw [← Int.natCast_dvd_natCast, icc_eq_P c n hc]
  push_cast
  have fin : ∀ j : ℕ, j ≤ T → ∀ S : ℤ, ∀ e : ℕ, ∀ u : ℤ, e ≤ 2 * j → Odd u →
      (2 : ℤ) ^ (e + 1) ∣ S - u * 2 ^ e → ¬ (2 : ℤ) ^ (2 * T + 1) ∣ S := by
    intro j hj S e u he hu h hS
    exact not_dvd_of e S u hu h ((pow_dvd_pow 2 (by omega)).trans hS)
  rcases Nat.even_or_odd n with hne | hno
  · obtain ⟨j, m, hm, hE, hj⟩ := key n (by omega) hne (n + 1) rfl
    obtain ⟨e, u, he, hu, h1, h2⟩ := core c j m hm hc hc1
    apply fin j hj _ e u he hu
    rw [Finset.sum_range_succ, show ∑ k ∈ range n, (k : ℤ) ^ c = (∑ k ∈ Finset.range n, (k : ℤ) ^ c) from rfl, hE]
    push_cast
    have := dvd_add h1 h2
    exact dvd_of_eq _ _ _ this (by ring)
  · obtain ⟨j, m, hm, hE, hj⟩ := key (n + 1) (by omega) hno.add_one n (by ring)
    obtain ⟨e, u, he, hu, h1, h2⟩ := core c j m hm hc hc1
    apply fin j hj _ e u he hu
    rw [hE]; exact h1

lemma P_succ (c M : ℕ) : (∑ k ∈ Finset.range (M + 1), (k : ℤ) ^ c) = (∑ k ∈ Finset.range M, (k : ℤ) ^ c) + (M : ℤ) ^ c := by
  rw [Finset.sum_range_succ]

lemma YE (i t m : ℕ) (ht : Even t) (ht0 : t ≠ 0) :
    (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ t) - m * 2 ^ (i + 1) := by
  have hb : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 1) t m)
  have hev : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) - 2 ^ (i + 1) := Ev (i + 1) t ht ht0
  have hN : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m : ℕ) : ℤ) ^ t := by
    push_cast
    exact (dvd_mul_right _ _).trans (dvd_pow_self _ ht0)
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right hev (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)

lemma YO (i t m : ℕ) (ht : Odd t) (ht3 : 3 ≤ t) :
    (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ t) := by
  have hb : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 1) t m)
  have hod : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 2)), (k : ℤ) ^ t) - t * 2 ^ (2 * (i + 1)) :=
    (pow_dvd_pow 2 (by omega)).trans (Od (i + 1) t ht ht3)
  have h2 : (2 : ℤ) ^ (i + 2) ∣ (t : ℤ) * 2 ^ (2 * (i + 1)) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
  have hN : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m : ℕ) : ℤ) ^ t := by
    push_cast
    exact (dvd_mul_right _ _).trans (dvd_pow_self _ (by omega))
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right (dvd_add hod h2) (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)

lemma npow (i t m : ℕ) : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m + 1 : ℕ) : ℤ) ^ t - 1 := by
  have h := shift_dvd ((2 : ℤ) ^ (i + 2) * m) 1 t
  rw [one_pow] at h
  have := (dvd_mul_right ((2 : ℤ) ^ (i + 2)) (m : ℤ)).trans h
  exact dvd_of_eq _ _ _ this (by push_cast; ring)

lemma alg_odd (M Ya Yb na nb : ℤ) (hr : M ∣ Ya) (hu : M ∣ na - 1) (hv : M ∣ nb - 1)
    (heq : (Ya + na) ^ 3 = Yb + nb) : M ∣ Yb := by
  obtain ⟨r, rfl⟩ := hr
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  obtain rfl : na = M * u + 1 := by linarith
  obtain rfl : nb = M * v + 1 := by linarith
  exact ⟨3 * (r + u) + 3 * M * (r + u) ^ 2 + M ^ 2 * (r + u) ^ 3 - v,
    by linear_combination (-1 : ℤ) * heq⟩

lemma alg_even (i : ℕ) (m Ya Yb na nb : ℤ) (hE : (2 : ℤ) ^ (i + 2) ∣ Ya - m * 2 ^ (i + 1))
    (hO : (2 : ℤ) ^ (i + 2) ∣ Yb) (hu : (2 : ℤ) ^ (i + 2) ∣ na - 1)
    (hv : (2 : ℤ) ^ (i + 2) ∣ nb - 1)
    (heq : (Ya + na) ^ 3 = Yb + nb) : (2 : ℤ) ^ (i + 2) ∣ 3 * Ya := by
  obtain ⟨r, hr⟩ := hE
  obtain ⟨s, rfl⟩ := hO
  obtain ⟨u, hu⟩ := hu
  obtain ⟨v, hv⟩ := hv
  obtain rfl : Ya = m * 2 ^ (i + 1) + 2 ^ (i + 2) * r := by linarith
  obtain rfl : na = 2 ^ (i + 2) * u + 1 := by linarith
  obtain rfl : nb = 2 ^ (i + 2) * v + 1 := by linarith
  exact ⟨s + v - 2 ^ i * (m + 2 * r + 2 * u) ^ 2 * (3 + 2 ^ (i + 1) * (m + 2 * r + 2 * u))
    - 3 * u, by linear_combination heq⟩

lemma decomp (n : ℕ) (hn : 5 ≤ n) (hmod : n % 4 = 1) :
    ∃ i m : ℕ, Odd m ∧ n = 2 ^ (i + 2) * m + 1 := by
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (n := n - 1) (by omega)
  obtain ⟨t, rfl⟩ := hm
  obtain _ | _ | i := k
  · norm_num at hkm; omega
  · norm_num at hkm; omega
  · rw [show i + 1 + 1 = i + 2 from rfl] at hkm
    exact ⟨i, 2 * t + 1, ⟨t, rfl⟩, by omega⟩

lemma cube_gt (n : ℕ) (hn : 2 ≤ n) :
    ∑ k ∈ Icc 1 n, k ^ 4 < (∑ k ∈ Icc 1 n, k ^ 1) ^ 3 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
    have hs := sum_one n
    set s := ∑ k ∈ Icc 1 n, k ^ 1
    set S := ∑ k ∈ Icc 1 n, k ^ 4
    have h2 : 4 * (n + 1) ≤ 3 * n ^ 2 := by nlinarith
    have h3 : 4 * (n + 1) ^ 4 ≤ 4 * (3 * s ^ 2 * (n + 1)) := by
      calc 4 * (n + 1) ^ 4 = 4 * (n + 1) * (n + 1) ^ 3 := by ring
        _ ≤ 3 * n ^ 2 * (n + 1) ^ 3 := Nat.mul_le_mul_right _ h2
        _ = 3 * (n * (n + 1)) ^ 2 * (n + 1) := by ring
        _ = 3 * (s * 2) ^ 2 * (n + 1) := by rw [hs]
        _ = 4 * (3 * s ^ 2 * (n + 1)) := by ring
    have h5 : (n + 1) ^ 4 ≤ 3 * s ^ 2 * (n + 1) := Nat.le_of_mul_le_mul_left h3 (by norm_num)
    have hp : 0 < (n + 1) ^ 3 := by positivity
    nlinarith

theorem cube_mod4_one (a n : ℕ) (ha : 0 < a) (hn : 5 ≤ n) (hmod : n % 4 = 1) :
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 ≠ ∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1) := by
  intro h
  by_cases ha1 : a = 1
  · subst ha1
    exact (ne_of_gt (cube_gt n (by omega))) h
  obtain ⟨i, m, hm, rfl⟩ := decomp n hn hmod
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_pow] at hZ
  rw [icc_eq_P _ _ ha, icc_eq_P _ _ (by omega), P_succ a (2 ^ (i + 2) * m + 1),
    P_succ (3 * a + 1) (2 ^ (i + 2) * m + 1)] at hZ
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  rcases Nat.even_or_odd a with hae | hao
  · have hE := YE i a m hae (by omega)
    have hO := YO i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hae; exact ⟨3 * d, by omega⟩) (by omega)
    have h3 := alg_even i m _ _ _ _ hE hO (npow i a m) (npow i (3 * a + 1) m) hZ
    have h4 : (2 : ℤ) ^ (i + 1 + 1) ∣ 3 * (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ a) - (3 * m) * 2 ^ (i + 1) :=
      dvd_of_eq _ _ _ (dvd_mul_of_dvd_right hE 3) (by ring)
    exact not_dvd_of (i + 1) _ (3 * m) (Odd.mul ⟨1, by norm_num⟩ hmz) h4 h3
  · have hO := YO i a m hao (by obtain ⟨d, hd⟩ := hao; omega)
    have hE := YE i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hao; exact ⟨3 * d + 2, by omega⟩)
      (by omega)
    have h3 := alg_odd _ _ _ _ _ hO (npow i a m) (npow i (3 * a + 1) m) hZ
    exact not_dvd_of (i + 1) _ m hmz hE h3

lemma S_split (t N : ℕ) : (∑ k ∈ Finset.range (N + 2 + 1), (k : ℤ) ^ t) =
    (∑ k ∈ Finset.range (N + 1), (k : ℤ) ^ t) + (((N + 1 : ℕ) : ℤ) ^ t + ((N + 2 : ℕ) : ℤ) ^ t) := by
  have h : (∑ k ∈ Finset.range (N + 2), (k : ℤ) ^ t) = (∑ k ∈ Finset.range (N + 1), (k : ℤ) ^ t) + ((N + 1 : ℕ) : ℤ) ^ t := P_succ t (N + 1)
  rw [P_succ, h]; ring

lemma twopow (i t m : ℕ) (ht : i + 2 ≤ t) :
    (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 2) * m + 2 : ℕ) : ℤ) ^ t := by
  have h := shift_dvd ((2 : ℤ) ^ (i + 2) * m) 2 t
  have h1 := (dvd_mul_right ((2 : ℤ) ^ (i + 2)) (m : ℤ)).trans h
  have h2 : (2 : ℤ) ^ (i + 2) ∣ (2 : ℤ) ^ t := pow_dvd_pow 2 ht
  exact dvd_of_eq _ _ _ (dvd_add h1 h2) (by push_cast; ring)

lemma nsum (i t m : ℕ) (ht : i + 2 ≤ t) :
    (2 : ℤ) ^ (i + 2) ∣ (((2 ^ (i + 2) * m + 1 : ℕ) : ℤ) ^ t
      + ((2 ^ (i + 2) * m + 2 : ℕ) : ℤ) ^ t) - 1 :=
  dvd_of_eq _ _ _ (dvd_add (npow i t m) (twopow i t m ht)) (by ring)

theorem cube_two_mod8 (a i m : ℕ) (hm : Odd m) (ha : i + 2 ≤ a) (ha2 : 2 ≤ a) :
    (∑ k ∈ Finset.Icc 1 (2 ^ (i + 2) * m + 2), k ^ a) ^ 3
      ≠ ∑ k ∈ Finset.Icc 1 (2 ^ (i + 2) * m + 2), k ^ (3 * a + 1) := by
  intro h
  have hZ := congrArg (fun x : ℕ => (x : ℤ)) h
  simp only [Nat.cast_pow] at hZ
  rw [icc_eq_P _ _ (by omega), icc_eq_P _ _ (by omega), S_split, S_split] at hZ
  have hu := nsum i a m ha
  have hv := nsum i (3 * a + 1) m (by omega)
  have hmz : Odd (m : ℤ) := by exact_mod_cast hm
  rcases Nat.even_or_odd a with hae | hao
  · have hE := YE i a m hae (by omega)
    have hO := YO i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hae; exact ⟨3 * d, by omega⟩) (by omega)
    have h3 := alg_even i m _ _ _ _ hE hO hu hv hZ
    have h4 : (2 : ℤ) ^ (i + 1 + 1) ∣ 3 * (∑ k ∈ Finset.range (2 ^ (i + 2) * m + 1), (k : ℤ) ^ a) - (3 * m) * 2 ^ (i + 1) :=
      dvd_of_eq _ _ _ (dvd_mul_of_dvd_right hE 3) (by ring)
    exact not_dvd_of (i + 1) _ (3 * m) (Odd.mul ⟨1, by norm_num⟩ hmz) h4 h3
  · have hO := YO i a m hao (by obtain ⟨d, hd⟩ := hao; omega)
    have hE := YE i (3 * a + 1) m (by obtain ⟨d, hd⟩ := hao; exact ⟨3 * d + 2, by omega⟩)
      (by omega)
    have h3 := alg_odd _ _ _ _ _ hO hu hv hZ
    exact not_dvd_of (i + 1) _ m hmz hE h3

lemma P_mod4 (c n : ℕ) (hn : n % 8 = 6) : (4 : ℤ) ∣ (∑ k ∈ Finset.range (n + 2), (k : ℤ) ^ c) := by
  obtain ⟨k, hk⟩ : ∃ k, n + 2 = 2 ^ (2 + 1) * k := ⟨(n + 2) / 8, by norm_num; omega⟩
  rw [hk]
  have hb := dvd_trans (⟨8, by norm_num⟩ : (4 : ℤ) ∣ 2 ^ (2 * 2 + 1)) (block 2 c k)
  have he := dvd_trans (⟨1, by norm_num⟩ : (4 : ℤ) ∣ 2 ^ 2) (E_dvd 2 c)
  have := dvd_add hb (dvd_mul_of_dvd_right he (k : ℤ))
  exact dvd_of_eq _ _ _ this (by ring)

lemma S_mod4 (c n : ℕ) (hc : 0 < c) (hn : n % 8 = 6) :
    (4 : ℤ) ∣ ((∑ k ∈ Icc 1 n, k ^ c : ℕ) : ℤ) + (-1) ^ c := by
  rw [icc_eq_P c n hc]
  have hP := P_mod4 c n hn
  have hs : (∑ k ∈ Finset.range (n + 2), (k : ℤ) ^ c) = (∑ k ∈ Finset.range (n + 1), (k : ℤ) ^ c) + ((n + 1 : ℕ) : ℤ) ^ c := by
    rw [Finset.sum_range_succ]
  have hx : (4 : ℤ) ∣ ((n + 1 : ℕ) : ℤ) - (-1) := by push_cast; omega
  have hpow := hx.trans (sub_dvd_pow_sub_pow ((n + 1 : ℕ) : ℤ) (-1) c)
  have := dvd_sub hP hpow
  exact dvd_of_eq _ _ _ this (by rw [hs]; ring)

theorem cube_mod8_six (a n : ℕ) (ha : 2 ≤ a) (hmod : n % 8 = 6) :
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 ≠ ∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1) := by
  intro h
  have hA := S_mod4 a n (by omega) hmod
  have hB := S_mod4 (3 * a + 1) n (by omega) hmod
  have hZ : ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) ^ 3 =
      ((∑ k ∈ Icc 1 n, k ^ (3 * a + 1) : ℕ) : ℤ) := by exact_mod_cast h
  generalize ((∑ k ∈ Icc 1 n, k ^ a : ℕ) : ℤ) = A at hA hZ
  generalize ((∑ k ∈ Icc 1 n, k ^ (3 * a + 1) : ℕ) : ℤ) = B at hB hZ
  rcases Nat.even_or_odd a with he | ho
  · have ho : Odd (3 * a + 1) := by obtain ⟨d, hd⟩ := he; exact ⟨3 * d, by omega⟩
    rw [he.neg_one_pow] at hA
    rw [ho.neg_one_pow] at hB
    obtain ⟨q, hq⟩ := hA
    obtain ⟨r, hr⟩ := hB
    have e1 : A = 4 * q - 1 := by linarith
    have e2 : B = 4 * r + 1 := by linarith
    subst e1 e2
    have h4 : (4 : ℤ) * (16 * q ^ 3 - 12 * q ^ 2 + 3 * q - r) = 2 := by linear_combination hZ
    have h2 : (4 : ℤ) ∣ 2 := ⟨_, h4.symm⟩
    norm_num at h2
  · have he : Even (3 * a + 1) := by obtain ⟨d, hd⟩ := ho; exact ⟨3 * d + 2, by omega⟩
    rw [ho.neg_one_pow] at hA
    rw [he.neg_one_pow] at hB
    obtain ⟨q, hq⟩ := hA
    obtain ⟨r, hr⟩ := hB
    have e1 : A = 4 * q + 1 := by linarith
    have e2 : B = 4 * r - 1 := by linarith
    subst e1 e2
    have h4 : (4 : ℤ) * (16 * q ^ 3 + 12 * q ^ 2 + 3 * q - r) = -2 := by linear_combination hZ
    have h2 : (4 : ℤ) ∣ -2 := ⟨_, h4.symm⟩
    norm_num at h2

lemma S_zero (t : ℕ) : (∑ k ∈ Finset.Icc 1 0, k ^ t) = 0 := by
  simp

lemma S_succ (t n : ℕ) : (∑ k ∈ Finset.Icc 1 (n + 1), k ^ t) = (∑ k ∈ Finset.Icc 1 n, k ^ t) + (n + 1) ^ t := by
  rw [Finset.sum_Icc_succ_top (by omega)]

lemma two_S_le (b n : ℕ) : 2 * (∑ k ∈ Finset.Icc 1 n, k ^ (b + 1)) ≤ n * (n + 1) ^ (b + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    have h1 : (n + 1) ^ b ≤ (n + 2) ^ b := Nat.pow_le_pow_left (by omega) b
    have h2 : (n + 2) * (n + 1) ^ (b + 1) ≤ (n + 1) * (n + 1 + 1) ^ (b + 1) := by
      rw [pow_succ, pow_succ]
      have : (n + 2) * ((n + 1) ^ b * (n + 1)) = ((n + 1) * (n + 2)) * (n + 1) ^ b := by ring
      rw [this]
      have : (n + 1) * ((n + 1 + 1) ^ b * (n + 1 + 1)) = ((n + 1) * (n + 2)) * (n + 2) ^ b := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ h1
    nlinarith

lemma step (s t x n : ℕ) (h2 : 2 * s ≤ n * x) :
    (s + x) ^ 2 + t ≤ s ^ 2 + t + x * x * (n + 1) := by
  have := Nat.mul_le_mul_right x h2
  nlinarith

lemma pow_two_succ (m a : ℕ) : m ^ (2 * a + 1) = m ^ a * m ^ a * m := by
  rw [pow_succ, two_mul, pow_add]

lemma sq_le (b n : ℕ) : (∑ k ∈ Finset.Icc 1 n, k ^ (b + 1)) ^ 2 ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (2 * (b + 1) + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ, S_succ, pow_two_succ]
    have := step ((∑ k ∈ Finset.Icc 1 n, k ^ (b + 1))) 0 ((n + 1) ^ (b + 1)) n (two_S_le b n)
    omega

lemma sq_lt (b n : ℕ) (hb : 1 ≤ b) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ (b + 1)) ^ 2 < (∑ k ∈ Finset.Icc 1 n, k ^ (2 * (b + 1) + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, S_succ, S_succ, S_succ, S_succ, S_zero, S_zero]
    have h4 : 4 ≤ 2 ^ (b + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (b + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [zero_add, one_pow]
    norm_num
    rw [pow_two_succ 2 (b + 1)]
    nlinarith
  | succ n hn ih =>
    rw [S_succ, S_succ, pow_two_succ]
    have := step ((∑ k ∈ Finset.Icc 1 n, k ^ (b + 1))) 0 ((n + 1) ^ (b + 1)) n (two_S_le b n)
    omega

lemma S_mono (n : ℕ) {t u : ℕ} (h : t ≤ u) : (∑ k ∈ Finset.Icc 1 n, k ^ t) ≤ (∑ k ∈ Finset.Icc 1 n, k ^ u) := by
  apply Finset.sum_le_sum
  intro k hk
  rw [Finset.mem_Icc] at hk
  exact Nat.pow_le_pow_right (by omega) h

lemma S_strict (n : ℕ) (hn : 2 ≤ n) {t u : ℕ} (h : t < u) : (∑ k ∈ Finset.Icc 1 n, k ^ t) < (∑ k ∈ Finset.Icc 1 n, k ^ u) := by
  apply Finset.sum_lt_sum
  · intro k hk
    rw [Finset.mem_Icc] at hk
    exact Nat.pow_le_pow_right (by omega) h.le
  · refine ⟨2, Finset.mem_Icc.mpr ⟨by omega, hn⟩, ?_⟩
    exact Nat.pow_lt_pow_right (by norm_num) h

lemma two_S_one (n : ℕ) : 2 * (∑ k ∈ Finset.Icc 1 n, k ^ 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    nlinarith

lemma nicomachus (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, k ^ 1) ^ 2 = (∑ k ∈ Finset.Icc 1 n, k ^ 3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ, S_succ, ← ih]
    have := two_S_one n
    nlinarith

theorem sq_case (a c n : ℕ) (ha : 0 < a) (hn : 2 ≤ n) (hc : 2 * a < c)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 2 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : a = 1 ∧ c = 3 := by
  change (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 2 = (∑ k ∈ Finset.Icc 1 n, k ^ c) at h
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb
    refine ⟨rfl, ?_⟩
    rw [nicomachus] at h
    by_contra hne
    have := S_strict n hn (show 3 < c by omega)
    omega
  · exfalso
    have h1 := sq_lt b n hb hn
    have h2 := S_mono n (show 2 * (b + 1) + 1 ≤ c by omega)
    omega

lemma mul_step (A B _C P Q n : ℕ) (h1 : 2 * B ≤ n * Q) (h2 : 2 * A ≤ n * P) :
    (A + P) * (B + Q) ≤ A * B + P * Q * (n + 1) := by
  have e1 := Nat.mul_le_mul_left P h1
  have e2 := Nat.mul_le_mul_left Q h2
  nlinarith

lemma S_mul_le (u a n : ℕ) (hu : 0 < u) (ha : 0 < a) : (∑ k ∈ Finset.Icc 1 n, k ^ u) * (∑ k ∈ Finset.Icc 1 n, k ^ a) ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (u + a + 1)) := by
  obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
  obtain ⟨a, rfl⟩ : ∃ v, a = v + 1 := ⟨a - 1, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ, S_succ, S_succ]
    have hst := mul_step ((∑ k ∈ Finset.Icc 1 n, k ^ (u + 1))) ((∑ k ∈ Finset.Icc 1 n, k ^ (a + 1))) 0 ((n + 1) ^ (u + 1)) ((n + 1) ^ (a + 1)) n
      (two_S_le a n) (two_S_le u n)
    have e : (n + 1) ^ (u + 1 + (a + 1) + 1) = (n + 1) ^ (u + 1) * (n + 1) ^ (a + 1) * (n + 1) := by
      rw [pow_succ, pow_add]
    rw [e]
    omega

lemma S_two (t : ℕ) : (∑ k ∈ Finset.Icc 1 2, k ^ t) = 1 + 2 ^ t := by
  rw [show (2 : ℕ) = 0 + 1 + 1 from rfl, S_succ, S_succ, S_zero]
  norm_num

lemma S_mul_lt (u a n : ℕ) (hu : 2 ≤ u) (ha : 0 < a) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ u) * (∑ k ∈ Finset.Icc 1 n, k ^ a) < (∑ k ∈ Finset.Icc 1 n, k ^ (u + a + 1)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [S_two, S_two, S_two, pow_succ, pow_add]
    have hP : 4 ≤ 2 ^ u := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
    have hQ : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    nlinarith
  | succ n hn ih =>
    obtain ⟨u, rfl⟩ : ∃ v, u = v + 1 := ⟨u - 1, by omega⟩
    obtain ⟨a, rfl⟩ : ∃ v, a = v + 1 := ⟨a - 1, by omega⟩
    rw [S_succ, S_succ, S_succ]
    have hst := mul_step ((∑ k ∈ Finset.Icc 1 n, k ^ (u + 1))) ((∑ k ∈ Finset.Icc 1 n, k ^ (a + 1))) 0 ((n + 1) ^ (u + 1)) ((n + 1) ^ (a + 1)) n
      (two_S_le a n) (two_S_le u n)
    have e : (n + 1) ^ (u + 1 + (a + 1) + 1) = (n + 1) ^ (u + 1) * (n + 1) ^ (a + 1) * (n + 1) := by
      rw [pow_succ, pow_add]
    rw [e]
    omega

lemma S_pow_le' (a n b : ℕ) (ha : 0 < a) : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ (b + 1) ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (a * (b + 1) + b)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ]
    have h1 := Nat.mul_le_mul_right ((∑ k ∈ Finset.Icc 1 n, k ^ a)) ih
    have h2 := S_mul_le (a * (b + 1) + b) a n (by positivity) ha
    have e : a * (b + 1) + b + a + 1 = a * (b + 1 + 1) + (b + 1) := by ring
    rw [e] at h2
    exact h1.trans h2

lemma S_pow_le (a n b : ℕ) (ha : 0 < a) (hb : 1 ≤ b) : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≤ (∑ k ∈ Finset.Icc 1 n, k ^ (a * b + b - 1)) := by
  obtain ⟨b, rfl⟩ : ∃ v, b = v + 1 := ⟨b - 1, by omega⟩
  have e : a * (b + 1) + (b + 1) - 1 = a * (b + 1) + b := by
    rw [← add_assoc, Nat.add_sub_cancel]
  rw [e]
  exact S_pow_le' a n b ha

lemma S_pow_lt (a n b : ℕ) (ha : 0 < a) (hn : 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ (b + 3) < (∑ k ∈ Finset.Icc 1 n, k ^ (a * (b + 3) + b + 2)) := by
  induction b with
  | zero =>
    rw [pow_succ]
    have h1 := Nat.mul_le_mul_right ((∑ k ∈ Finset.Icc 1 n, k ^ a)) (S_pow_le' a n 1 ha)
    have h2 := S_mul_lt (a * (1 + 1) + 1) a n (by nlinarith) ha hn
    have e : a * (1 + 1) + 1 + a + 1 = a * (0 + 3) + 0 + 2 := by ring
    rw [e] at h2
    exact lt_of_le_of_lt h1 h2
  | succ b ih =>
    rw [pow_succ]
    have h1 := Nat.mul_le_mul_right ((∑ k ∈ Finset.Icc 1 n, k ^ a)) ih.le
    have h2 := S_mul_lt (a * (b + 3) + b + 2) a n (by omega) ha hn
    have e : a * (b + 3) + b + 2 + a + 1 = a * (b + 1 + 3) + (b + 1) + 2 := by ring
    rw [e] at h2
    exact lt_of_le_of_lt h1 h2

theorem delta_bound (a b c n : ℕ) (ha : 0 < a) (hb : 3 ≤ b) (hn : 2 ≤ n)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c) : c + 2 ≤ a * b + b := by
  change (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = (∑ k ∈ Finset.Icc 1 n, k ^ c) at h
  obtain ⟨b, rfl⟩ : ∃ v, b = v + 3 := ⟨b - 3, by omega⟩
  have h1 := S_pow_lt a n b ha hn
  generalize a * (b + 3) = m at h1 ⊢
  by_contra hne
  have h2 := S_mono n (show m + b + 2 ≤ c by omega)
  omega

theorem cube_case (a c n : ℕ) (ha : 0 < a) (hn : 2 ≤ n)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : c ≤ 3 * a + 1 := by
  have := delta_bound a 3 c n ha le_rfl hn h
  omega

lemma succ_pow_le (a n : ℕ) : (n + 1) ^ (a + 1) ≤ n ^ (a + 1) + (a + 1) * (n + 1) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hm : n ^ (a + 1) ≤ (n + 1) ^ (a + 1) := Nat.pow_le_pow_left (by omega) _
    have e1 : (n + 1) ^ (a + 1 + 1) = (n + 1) * (n + 1) ^ (a + 1) := by ring
    have e2 : n ^ (a + 1 + 1) = n * n ^ (a + 1) := by ring
    have e3 : (n + 1) ^ (a + 1) = (n + 1) * (n + 1) ^ a := by ring
    rw [e1, e2]
    nlinarith

lemma bernoulli_nat (t n : ℕ) : n ^ (t + 1) + (t + 1) * n ^ t ≤ (n + 1) ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have e1 : (n + 1) ^ (t + 1 + 1) = (n + 1) * (n + 1) ^ (t + 1) := by ring
    have e2 : n ^ (t + 1 + 1) = n * n ^ (t + 1) := by ring
    have e3 : n ^ (t + 1) = n * n ^ t := by ring
    have h := Nat.mul_le_mul_left (n + 1) ih
    rw [e1, e2]
    rw [e3] at h ⊢
    nlinarith [h, Nat.zero_le (n ^ t)]

lemma S_lower (a n : ℕ) : n ^ (a + 1) ≤ (a + 1) * (∑ k ∈ Finset.Icc 1 n, k ^ a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    have := succ_pow_le a n
    nlinarith

lemma S_upper (t n : ℕ) : (t + 1) * (∑ k ∈ Finset.Icc 1 n, k ^ t) ≤ n ^ (t + 1) + (t + 1) * n ^ t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [S_succ]
    have := bernoulli_nat t n
    nlinarith

lemma sq_le_two_pow (a : ℕ) (ha : 3 ≤ a) : (a + 1) ^ 2 ≤ 2 ^ (a + 1) := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have e : 2 ^ (a + 1 + 1) = 2 * 2 ^ (a + 1) := by ring
    rw [e]
    nlinarith

lemma small_a_key (a n : ℕ) (ha : 0 < a) (h : 2 ^ (a + 1) + 2 ≤ n) :
    (a + 1) ^ 3 * (n + (3 * a + 2)) < (3 * a + 2) * n ^ 2 := by
  have h1 : 3 * a + 2 ≤ n ∧ 2 * (a + 1) ^ 3 < (3 * a + 2) * n := by
    rcases (show a = 1 ∨ a = 2 ∨ 3 ≤ a by omega) with rfl | rfl | h3
    · norm_num at h ⊢; omega
    · norm_num at h ⊢; omega
    · have hp := sq_le_two_pow a h3
      constructor
      · nlinarith
      · have e : (a + 1) ^ 3 = (a + 1) * (a + 1) ^ 2 := by ring
        rw [e]
        nlinarith
  obtain ⟨h1, h2⟩ := h1
  have e : (a + 1) ^ 3 * (n + (3 * a + 2)) ≤ (a + 1) ^ 3 * (2 * n) :=
    Nat.mul_le_mul_left _ (by omega)
  have e2 : (a + 1) ^ 3 * (2 * n) = (2 * (a + 1) ^ 3) * n := by ring
  have hn : 0 < n := by omega
  have e3 : (3 * a + 2) * n ^ 2 = ((3 * a + 2) * n) * n := by ring
  rw [e3]
  calc (a + 1) ^ 3 * (n + (3 * a + 2)) ≤ (2 * (a + 1) ^ 3) * n := e2 ▸ e
    _ < ((3 * a + 2) * n) * n := Nat.mul_lt_mul_of_pos_right h2 hn

theorem cube_small_a (a n : ℕ) (ha : 0 < a) (h : 2 ^ (a + 1) + 2 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1)) < (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by
  have hL := S_lower a n
  have hU := S_upper (3 * a + 1) n
  have hK := small_a_key a n ha h
  have hn : 0 < n := by have : 0 < 2 ^ (a + 1) := by positivity
                        omega
  have hL3 : n ^ (3 * a + 3) ≤ (a + 1) ^ 3 * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by
    have := Nat.pow_le_pow_left hL 3
    calc n ^ (3 * a + 3) = (n ^ (a + 1)) ^ 3 := by ring
      _ ≤ ((a + 1) * (∑ k ∈ Finset.Icc 1 n, k ^ a)) ^ 3 := this
      _ = (a + 1) ^ 3 * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by ring
  have hK' : (a + 1) ^ 3 * (n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1))
      < (3 * a + 2) * n ^ (3 * a + 3) := by
    have hp : 0 < n ^ (3 * a + 1) := pow_pos hn _
    have := Nat.mul_lt_mul_of_pos_right hK hp
    calc (a + 1) ^ 3 * (n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1))
        = (a + 1) ^ 3 * (n + (3 * a + 2)) * n ^ (3 * a + 1) := by ring
      _ < (3 * a + 2) * n ^ 2 * n ^ (3 * a + 1) := this
      _ = (3 * a + 2) * n ^ (3 * a + 3) := by ring
  have hU' : (3 * a + 2) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1)) ≤ n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1) := by
    simpa [show 3 * a + 1 + 1 = 3 * a + 2 by ring] using hU
  have hfin : ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1))
      < ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by
    calc ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1))
        = (a + 1) ^ 3 * ((3 * a + 2) * (∑ k ∈ Finset.Icc 1 n, k ^ (3 * a + 1))) := by ring
      _ ≤ (a + 1) ^ 3 * (n ^ (3 * a + 2) + (3 * a + 2) * n ^ (3 * a + 1)) :=
          Nat.mul_le_mul_left _ hU'
      _ < (3 * a + 2) * n ^ (3 * a + 3) := hK'
      _ ≤ (3 * a + 2) * ((a + 1) ^ 3 * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3) := Nat.mul_le_mul_left _ hL3
      _ = ((3 * a + 2) * (a + 1) ^ 3) * (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 := by ring
  exact Nat.lt_of_mul_lt_mul_left hfin

/-- H4 of mo-144208.R1 in the case `n ≡ 0, 3 (mod 4)` follows. -/
theorem mod4_case
    (a b c n : ℕ) (ha : 0 < a) (hb : 2 ≤ b) (hc : a * b < c) (hn : 2 ≤ n)
    (hmod : n % 4 = 0 ∨ n % 4 = 3)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b = ∑ k ∈ Finset.Icc 1 n, k ^ c) :
    (a, b, c) = (1, 2, 3) := by
  have heven : 2 ∣ n * (n + 1) / 2 := by
    rcases hmod with h0 | h3
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q := ⟨n / 4, by omega⟩
      refine ⟨q * (4 * q + 1), ?_⟩
      rw [show 4 * q * (4 * q + 1) = 2 * (2 * (q * (4 * q + 1))) by ring]
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
    · obtain ⟨q, rfl⟩ : ∃ q, n = 4 * q + 3 := ⟨n / 4, by omega⟩
      refine ⟨(4 * q + 3) * (q + 1), ?_⟩
      rw [show (4 * q + 3) * (4 * q + 3 + 1) = 2 * (2 * ((4 * q + 3) * (q + 1))) by ring]
      rw [Nat.mul_div_cancel_left _ (by norm_num)]
  have hm : n * (n + 1) / 2 ≠ 0 := by
    have : 2 ≤ n * (n + 1) := by nlinarith
    omega
  set T := padicValNat 2 (n * (n + 1) / 2) with hT
  have hT1 : 1 ≤ T := one_le_padicValNat_of_dvd hm heven
  have d1 := pow_two_dvd_powersum a n T ha pow_padicValNat_dvd
  have d2 : 2 ^ (T * b) ∣ ∑ k ∈ Finset.Icc 1 n, k ^ c := by
    rw [← h, pow_mul]; exact pow_dvd_pow_of_dvd d1 b
  have d3 := not_pow_two_dvd_powersum c n T (by omega) (by omega) (pow_succ_padicValNat_not_dvd hm)
  have hlt : T * b < 2 * T + 1 := by
    by_contra hh
    exact d3 (dvd_trans (pow_dvd_pow 2 (Nat.le_of_not_lt hh)) d2)
  have hb2 : b = 2 := by
    by_contra hne
    have h3 : 3 ≤ b := by omega
    have := Nat.mul_le_mul_left T h3
    omega
  subst hb2
  obtain ⟨rfl, rfl⟩ := sq_case a c n ha hn (by omega) h
  rfl

/-- The case b = 3 for every n ≥ 5 outside the class 2 (mod 8). -/
theorem cube_solved (a c n : ℕ) (ha : 0 < a) (hc : a * 3 < c) (hn : 5 ≤ n) (hmod : n % 8 ≠ 2)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : False := by
  have hc1 := cube_case a c n ha (by omega) h
  obtain rfl : c = 3 * a + 1 := by omega
  by_cases h1 : n % 4 = 1
  · exact cube_mod4_one a n ha hn h1 h
  by_cases h6 : n % 8 = 6
  · by_cases ha1 : a = 1
    · subst ha1
      have := cube_gt n (by omega)
      rw [h] at this
      exact lt_irrefl _ this
    · exact cube_mod8_six a n (by omega) h6 h
  · have h3 := mod4_case a 3 (3 * a + 1) n ha (by norm_num) (by omega) (by omega) (by omega) h
    have : (3 : ℕ) = 2 := congrArg (fun p : ℕ × ℕ × ℕ => p.2.1) h3
    omega

/-- The case b = 3, complete: every n ≥ 5. -/
theorem cube_all (a c n : ℕ) (ha : 0 < a) (hc : a * 3 < c) (hn : 5 ≤ n)
    (h : (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ 3 = ∑ k ∈ Finset.Icc 1 n, k ^ c) : False := by
  by_cases h2 : n % 8 = 2
  · have hc1 := cube_case a c n ha (by omega) h
    obtain rfl : c = 3 * a + 1 := by omega
    obtain ⟨i, m, hm, hnm⟩ := decomp (n - 1) (by omega) (by omega)
    obtain rfl : n = 2 ^ (i + 2) * m + 2 := by omega
    by_cases hbig : i + 2 ≤ a
    · exact cube_two_mod8 a i m hm hbig (by omega) h
    · have hm1 : 1 ≤ m := hm.pos
      have h1 : 2 ^ (a + 1) ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : 2 ^ (i + 2) ≤ 2 ^ (i + 2) * m := Nat.le_mul_of_pos_right _ hm1
      have := cube_small_a a (2 ^ (i + 2) * m + 2) ha (by omega)
      rw [h] at this
      exact lt_irrefl _ this
  · exact cube_solved a c n ha hc hn h2 h

lemma F1 (i t m : ℕ) (ht : 0 < t) : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ t) := by
  have hb : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 2) t m)
  have hE : (2 : ℤ) ^ (i + 2) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) := E_dvd (i + 2) t
  have hN : (2 : ℤ) ^ (i + 2) ∣ ((2 ^ (i + 3) * m : ℕ) : ℤ) ^ t := by
    push_cast
    exact (dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega)) _).trans (dvd_pow_self _ (by omega))
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right hE (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)

lemma F3 (i t m : ℕ) (ht : Odd t) (ht3 : 3 ≤ t) :
    (2 : ℤ) ^ (i + 4) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m + 1), (k : ℤ) ^ t) := by
  have hb : (2 : ℤ) ^ (i + 4) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3) * m), (k : ℤ) ^ t) - m * (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) :=
    (pow_dvd_pow 2 (by omega)).trans (block (i + 2) t m)
  have hod : (2 : ℤ) ^ (i + 4) ∣ (∑ k ∈ Finset.range (2 ^ (i + 3)), (k : ℤ) ^ t) - t * 2 ^ (2 * (i + 2)) :=
    (pow_dvd_pow 2 (by omega)).trans (Od (i + 2) t ht ht3)
  have h2 : (2 : ℤ) ^ (i + 4) ∣ (t : ℤ) * 2 ^ (2 * (i + 2)) :=
    dvd_mul_of_dvd_right (pow_dvd_pow 2 (by omega)) _
  have hN : (2 : ℤ) ^ (i + 4) ∣ ((2 ^ (i + 3) * m : ℕ) : ℤ) ^ t := by
    push_cast
    have e : ((2 : ℤ) ^ (i + 3) * m) ^ t = 2 ^ (i + 4) * (2 ^ (i + 2) * m ^ 2 * ((2 : ℤ) ^ (i + 3) * m) ^ (t - 2)) := by
      rw [show t = (t - 2) + 2 by omega, pow_add]
      rw [show t - 2 + 2 - 2 = t - 2 by omega]; ring
    rw [e]; exact dvd_mul_right _ _
  rw [P_succ]
  have := dvd_add (dvd_add hb (dvd_mul_of_dvd_right (dvd_add hod h2) (m : ℤ))) hN
  exact dvd_of_eq _ _ _ this (by ring)
end EarlyPower

open EarlyPower

/-! The short interval. We first eliminate the larger exponent a from
the endpoint bound by cancelling a common power. -/

lemma sizeBounds (A B b t n : ℕ) (ha : 2 ≤ A) (hn : 5 ≤ n) (ht : B-1=(A-1)*b+t)
    (he : (∑ i ∈ Icc 1 n, i^(A-1))^b = ∑ i ∈ Icc 1 n, i^(B-1)) :
    A^b*n^t ≤ (n+A)^b ∧ 2^b*n^t ≤ (n+1)^b := by
  let S := ∑ i ∈ Icc 1 n, i^(A-1)
  have hl : n^((A-1)*b+t) ≤ S^b := by
    dsimp only [S]
    rw [he, ← ht]
    exact single_le_sum (f:=fun i => i^(B-1)) (fun _ _ => Nat.zero_le _)
      (show n ∈ Icc 1 n from mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have lift (c d : ℕ) (hu : c*S ≤ d*n^(A-1)) : c^b*n^t ≤ d^b := by
    apply le_of_mul_le_mul_right _ (pow_pos (pow_pos (show 0<n by omega) (A-1)) b)
    calc
      _ = c^b*n^((A-1)*b+t) := by rw [pow_add, pow_mul]; ring
      _ ≤ c^b*S^b := Nat.mul_le_mul_left _ hl
      _ = (c*S)^b := (mul_pow _ _ _).symm
      _ ≤ (d*n^(A-1))^b := Nat.pow_le_pow_left hu b
      _ = _ := mul_pow _ _ _
  constructor
  · apply lift
    have := S_upper (A-1) n
    rw [pow_succ, Nat.sub_add_cancel (by omega)] at this
    dsimp only [S]
    nlinarith only [this]
  · apply lift
    dsimp only [S]
    obtain ⟨s,rfl⟩ : ∃ s, A=s+2 := ⟨A-2, by omega⟩
    obtain ⟨m,rfl⟩ : ∃ m, n=m+1 := ⟨n-1, by omega⟩
    rw [show s+2-1=s+1 by omega, S_succ]
    nlinarith only [two_S_le s m]

lemma exponentCubic (A n t b : ℕ) (ht : 0 < t) (hb : b ≤ 3*t)
    (h : A^b*n^t ≤ (n+A)^b) :
    A^3*n ≤ (n+A)^3 := by
  apply (Nat.pow_le_pow_iff_left ht.ne').mp
  rw [mul_pow, ← pow_mul, ← pow_mul]
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hb
  rw [hu, pow_add, pow_add]
  calc
    _ = A^b*n^t*A^u := by ring
    _ ≤ _ := Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) u)

lemma smallScaled (A n t b : ℕ) (ha : 0 < A) (hs : 2*n ≤ b*A)
    (h : A^b*n^t ≤ (n+A)^b) : 2^b*n^t ≤ (b+2)^b := by
  apply le_of_mul_le_mul_left _ (pow_pos ha b)
  calc
    _ = 2^b*(A^b*n^t) := by ring
    _ ≤ 2^b*(n+A)^b := Nat.mul_le_mul_left _ h
    _ = (2*(n+A))^b := (mul_pow _ _ _).symm
    _ ≤ (A*(b+2))^b := Nat.pow_le_pow_left (by nlinarith) _
    _ = _ := mul_pow _ _ _

lemma smallScaleTwo (n t b : ℕ) (hn : 5 ≤ n) (ht : b ≤ t+4)
    (h : 2^b*n^t ≤ (n+1)^b) : 5^b ≤ 3^b*n^4 := by
  have hp : 0 < n := by omega
  apply le_of_mul_le_mul_left _ (show 0 < 2^b*n^t by positivity)
  calc
    _ ≤ (n+1)^b*5^b := Nat.mul_le_mul_right _ h
    _ = ((n+1)*5)^b := (mul_pow _ _ _).symm
    _ ≤ (2*3*n)^b := Nat.pow_le_pow_left (by omega) _
    _ = 2^b*3^b*n^b := by rw [mul_pow, mul_pow]
    _ ≤ 2^b*3^b*n^(t+4) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp ht)
    _ = _ := by rw [pow_add]; ring

set_option maxHeartbeats 1200000 in
lemma exponentCut (b n t : ℕ) (hb : 5 ≤ b) (ht : b ≤ t+4)
    (hu : 2^b*n^t ≤ (b+2)^b) (hl : 5^b ≤ 3^b*n^4) : b ≤ 24 := by
  have cmp : 16*5^t ≤ 3^t*(b+2)^4 := by
    apply (Nat.pow_le_pow_iff_left (show b≠0 by omega)).mp
    calc
      _ = (2^b)^4*(5^b)^t := by
        rw [mul_pow,show 16=2^4 by decide, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
          mul_comm 4 b, mul_comm t b]
      _ ≤ (2^b)^4*(3^b*n^4)^t := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hl t)
      _ = (3^t)^b*(2^b*n^t)^4 := by
        rw [mul_pow _ _ t, mul_pow _ _ 4, ← pow_mul 3, ← pow_mul 3,
          ← pow_mul n 4, ← pow_mul n t, mul_comm t b, mul_comm t 4]
        ring
      _ ≤ (3^t)^b*((b+2)^b)^4 := by gcongr
      _ = _ := by rw [mul_pow, ← pow_mul _ b 4, ← pow_mul _ 4 b, mul_comm b 4]
  by_contra! h25
  have hgo (k : ℕ) (hk : 21 ≤ k) : 3^k*(k+6)^4 < 16*5^k := by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have step : 3*(k+1+6)^4 ≤ 5*(k+6)^4 := by
        apply le_of_mul_le_mul_right _ (show (0:ℕ)<27^4 by decide)
        calc
          _ = 3*((k+1+6)*27)^4 := by rw [mul_pow, mul_assoc]
          _ ≤ 3*(28*(k+6))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
          _ = 3*28^4*(k+6)^4 := by rw [mul_pow,mul_assoc]
          _ ≤ 5*27^4*(k+6)^4 := Nat.mul_le_mul_right _ (by decide)
          _ = _ := by ring
      rw [pow_succ 3, pow_succ 5]
      calc
        _ = 3^k*(3*(k+1+6)^4) := by ring
        _ ≤ 3^k*(5*(k+6)^4) := Nat.mul_le_mul_left _ step
        _ = 3^k*(k+6)^4*5 := by ring
        _ < _ := by nlinarith only [ih]
  have hi := hgo t (by omega)
  exact hi.not_ge (cmp.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))

lemma cubeLimit (M N A n : ℕ) (hn : 5 ≤ n) (hu : n < N)
    (h : A^3*n ≤ (n+A)^3)
    (check : (List.range N).all (fun i => decide (5 ≤ i → (i+M)^3<M^3*i)) = true) :
    A < M := by
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at check
  by_contra! ha
  have hp : 0 < A := by
    by_contra! ha'
    have hm : M=0 := by omega
    specialize check n hu hn
    simp [hm] at check
  have hl := check n hu hn
  have e : M*(n+A) ≤ A*(n+M) := by nlinarith
  apply (Nat.mul_lt_mul_of_pos_left hl (pow_pos hp 3)).not_ge
  calc
    _ = M^3*(A^3*n) := by ring
    _ ≤ M^3*(n+A)^3 := Nat.mul_le_mul_left _ h
    _ ≤ _ := by rw [← mul_pow, ← mul_pow]; exact Nat.pow_le_pow_left e _

set_option maxHeartbeats 1500000 in
lemma smallBounds (A b n t : ℕ) (ha : 2 ≤ A) (hb : 5 ≤ b) (hn : 5 ≤ n)
    (ht : b ≤ t+4) (ht2 : 2 ≤ t) (hs : 2*n ≤ b*A)
    (h : A^b*n^t ≤ (n+A)^b ∧ 2^b*n^t ≤ (n+1)^b) :
    b ≤ 24 ∧ n ≤ 64 ∧ A ≤ 21 := by
  have hu := smallScaled A n t b (by omega) hs h.1
  have bu := exponentCut b n t hb ht hu (smallScaleTwo n t b hn ht h.2)
  have cut : (List.range 25).all (fun k => decide (5 ≤ k →
      (k+2)^k < 2^k*65^(max 2 (k-4)))) = true := by decide +kernel
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at cut
  have nu : n ≤ 64 := by
    by_contra! h65
    apply (cut b (by omega) hb).not_ge
    apply le_trans _ hu
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h65 _).trans
      (Nat.pow_le_pow_right (by omega) (by omega)))
  have hc := exponentCubic A n t b (by omega) (by omega) h.1
  exact ⟨bu, nu, Nat.le_of_lt_succ (cubeLimit 22 65 A n hn (by omega) hc (by decide +kernel))⟩

/- The exact small range after cancellation. Check the two necessary
inequalities before asking the kernel to evaluate any finite power sum. -/
set_option maxHeartbeats 20000000 in
set_option maxRecDepth 8192 in
lemma lowRange (A b d n : ℕ) (ha : 2 ≤ A) (hb : 5 ≤ b) (hd : d ≤ 3) (hd1 : 1 ≤ d)
    (ht : d+3 ≤ b) (hn : 5 ≤ n) (hs : 2*n+1 < A*b-d)
    (h : A^b*n^(b-d-1) ≤ (n+A)^b ∧ 2^b*n^(b-d-1) ≤ (n+1)^b) :
    (∑ i ∈ Icc 1 n, i^(A-1))^b ≠ ∑ i ∈ Icc 1 n, i^(A*b-d-1) := by
  obtain ⟨bu,nu,au⟩ := smallBounds A b n (b-d-1) ha hb hn (by omega) (by omega)
    (by rw [mul_comm b]; omega) h
  have check : (List.range 25).all (fun k => (List.range 4).all fun j =>
      if 5 ≤ k ∧ 1 ≤ j ∧ j+3 ≤ k then
        (List.range 65).all fun m =>
          if 5 ≤ m ∧ 2^k*m^(k-j-1) ≤ (m+1)^k then
            (List.range 22).all fun u =>
              if 2 ≤ u ∧ 2*m+1 < u*k-j ∧ u^k*m^(k-j-1) ≤ (m+u)^k then
                decide ((∑ i ∈ Icc 1 m, i^(u-1))^k ≠ ∑ i ∈ Icc 1 m, i^(u*k-j-1))
              else true
          else true
      else true) = true := by decide +kernel
  simp only [List.all_eq_true,List.mem_range] at check
  have c := check b (by omega) d (by omega)
  rw [if_pos ⟨hb,hd1,ht⟩] at c
  simp only [List.all_eq_true,List.mem_range] at c
  specialize c n (by omega)
  rw [if_pos ⟨hn,h.2⟩] at c
  simp only [List.all_eq_true,List.mem_range] at c
  specialize c A (by omega)
  rw [if_pos ⟨ha,hs,h.1⟩, decide_eq_true_eq] at c
  exact c

lemma coarse (A B b d n : ℕ) (ha : 2 ≤ A) (hb : 5 ≤ b) (hd : d ≤ 3) (hd1 : 1 ≤ d)
    (ht : d+3 ≤ b) (hn : 5 ≤ n) (heq : A*b=B+d)
    (he : (∑ i ∈ Icc 1 n, i^(A-1))^b = ∑ i ∈ Icc 1 n, i^(B-1)) :
    B ≤ 2*n+1 ∧ (6 ≤ b → 7 ≤ b ∨ A ≤ 80 ∨ 2*B ≤ 2*n+1) := by
  have ht' : B-1=(A-1)*b+(b-d-1) := by
    have := Nat.le_mul_of_pos_left b (by omega : 0 < A)
    rw [Nat.sub_mul]
    omega
  have h := sizeBounds A B b (b-d-1) n ha hn ht' he
  constructor
  · by_contra! hlow
    have hx : A*b-d=B := by omega
    apply lowRange A b d n ha hb hd hd1 ht hn (by omega) h
    rwa [hx]
  · intro h6
    by_contra! hbad
    have eb : b=6 := by omega
    subst b
    have s : n < 6*A := by omega
    have hpow : n^2 ≤ 343^2 := by
      apply le_of_mul_le_mul_left _ (pow_pos (by omega : 0<A) 6)
      calc
        _ ≤ A^6*n^(6-d-1) := Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) (by omega))
        _ ≤ (n+A)^6 := h.1
        _ ≤ (7*A)^6 := Nat.pow_le_pow_left (by omega) _
        _ = _ := by ring
    have u := (Nat.pow_le_pow_iff_left (by decide : (2:ℕ)≠0)).mp hpow
    have hc := exponentCubic A n (6-d-1) 6 (by omega) (by omega) h.1
    have := cubeLimit 58 344 A n hn (by omega) hc (by decide +kernel)
    omega

/-- All solutions on the top diagonal with n at least five have b below five. -/
theorem firstDiagonal (A b B n : ℕ) (ha : 2 ≤ A) (hb : 5 ≤ b) (hn : 5 ≤ n)
    (hd : A*b=B+1) :
    (∑ i ∈ Icc 1 n, i^(A-1))^b ≠ ∑ i ∈ Icc 1 n, i^(B-1) := by
  intro he
  have hl := coarse A B b 1 n ha hb (by decide) le_rfl (by omega) hn hd he
  exact oneImpossibleHigh A b B n ha hb hn hd hl.1 he

/-! The second diagonal. -/

lemma twoLimits (A b B : ℕ) (ha : 2 ≤ A) (hb : 7 ≤ b)
    (hd : A*b=B+2) (h : 100*A^b < 6*B^6) :
    b ≤ 31 ∧ A < (if b=7 then 7059 else 126) := by
  have ht : 100*A^b < 6*A^6*b^6 := by
    rw [mul_assoc, ← mul_pow]
    exact h.trans_le (by gcongr;omega)
  have bu : b ≤ 31 := by
    by_contra! h32
    have gh := grow (C:=6*2^6) (D:=100) (A:=2) (k:=32) (r:=6) (by decide)
      h32 (by decide) (by decide)
    have gt : 6*b^6 ≤ 100*A^(b-6) := by
      apply le_trans _ (Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left ha (b-6)))
      apply le_of_mul_le_mul_right _ (show (0:ℕ)<2^6 by decide)
      rw [mul_assoc 100, ← pow_add, Nat.sub_add_cancel (by omega)]
      nlinarith only [gh]
    apply ht.not_ge
    calc
      _ = 6*b^6*A^6 := by ring
      _ ≤ 100*A^(b-6)*A^6 := Nat.mul_le_mul_right _ gt
      _ = _ := by rw [mul_assoc 100, ← pow_add, Nat.sub_add_cancel (by omega)]
  refine ⟨bu, ?_⟩
  by_contra! hu
  split_ifs at hu with h7
  · subst b
    rw [show A^7=A^6*A by ring] at ht
    nlinarith only [ht,Nat.mul_le_mul_left (A^6) hu, Nat.zero_le (A^6)]
  · have gh := grow (C:=6*A^6) (D:=100) (A:=A) (k:=8) (r:=6) (by decide)
      (by omega : 8 ≤ b)
      (by rw [show A^8=A^6*A^2 by ring]
          have : 126^2 ≤ A^2 := Nat.pow_le_pow_left hu 2
          nlinarith only [Nat.mul_le_mul_left (A^6) this, Nat.zero_le (A^6)])
      (by norm_num;omega)
    exact ht.not_ge gh

lemma twoReduced (A b B n : ℕ) (ha : 2 ≤ A) (hb : 6 ≤ b) (hn : 5 ≤ n) (hd : A*b=B+2)
    (he : (∑ i ∈ Icc 1 n, i^(A-1))^b = ∑ i ∈ Icc 1 n, i^(B-1)) :
    let X := 2*n+1
    let W := 24*A^b + b*(if A=2 then 6 else A*(A-1))*B - B*(B-1)*B
    let R := W - 6*B*X^2
    B ≤ X ∧ 0 < R ∧ 100*A^b*R < 6*B^6 := by
  intro X W R
  obtain ⟨hx,hcase⟩ := coarse A B b 2 n ha (by omega) (by decide) (by decide) (by omega) hn hd he
  have H := moreHigh A B b n 0 ha hb (by decide) hd hx (hcase hb) he
  dsimp only at H
  simp only [pow_zero,mul_one] at H
  let L := b*(if A=2 then 6 else A*(A-1))
  have er : R=6*(2^(0+2)*A^b)+L*B-(6*X^2+B*(B-1))*B := by
    dsimp only [R,W,L]
    rw [Nat.sub_sub]
    congr 1 <;> ring
  have hp : 0 < R := er.symm ▸ H.2.2.1
  have hi : 5*X^2*R < B^5 := by rw [er];exact H.2.2.2
  have h0 : B^3 ≤ B*X^2 := by rw [show B^3=B*B^2 by ring];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hx _)
  have h1 : 20*A^b < 6*B*X^2 := by
    have h : 5*(2^(0+2)*A^b) < 5*B*X^2+B^3 := H.2.1
    norm_num at h
    nlinarith only [h,h0]
  have h2 := Nat.mul_lt_mul_of_pos_right h1 (show 0 < 5*R by positivity)
  have h3 := Nat.mul_le_mul_left (6*B) hi.le
  exact ⟨hx,hp,by nlinarith only [h2,h3]⟩

/- The possible squares are floor(W/(6B)) minus a short nonnegative
offset. The offset is bounded before any root computations. -/
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 12288 in
lemma twoList :
    (List.range 32).all (fun t =>
      if 7 ≤ t then
        (List.range (if t=7 then 71 else 2)).all fun i =>
          (List.range 100).all fun j =>
            let a := 100*i+j
            let k := a*t-2
            let w := 24*a^t+t*(if a=2 then 6 else a*(a-1))*k-k*(k-1)*k
            if 2 ≤ a ∧ 100*a^t < 6*k^6 ∧ 100*a^t*(w%(6*k)) < 6*k^6 then
              (List.range (k^5/(100*a^t)+1)).all fun s =>
                let z := w/(6*k)-s
                let r := w-6*k*z
                decide (0 < r → 100*a^t*r < 6*k^6 → z.sqrt % 2 = 1 →
                  11 ≤ z.sqrt → k ≤ z.sqrt → z.sqrt^2 ≠ z)
            else true
      else true) = true := by decide +kernel

lemma twoLarge (A B b n : ℕ) (ha : 2 ≤ A) (hb : 7 ≤ b) (hn : 5 ≤ n) (hd : A*b=B+2) :
    (∑ i ∈ Icc 1 n, i^(A-1))^b ≠ ∑ i ∈ Icc 1 n, i^(B-1) := by
  intro he
  let X := 2*n+1
  let W := 24*A^b + b*(if A=2 then 6 else A*(A-1))*B - B*(B-1)*B
  let R := W-6*B*X^2
  obtain ⟨hl,hr,hu⟩ := twoReduced A b B n ha (by omega) hn hd he
  change B ≤ X at hl
  change 0 < R at hr
  change 100*A^b*R < 6*B^6 at hu
  have cap := (Nat.le_mul_of_pos_right _ hr).trans_lt hu
  have bp : 0 < B := by nlinarith
  obtain ⟨bu,au⟩ := twoLimits A b B ha hb hd cap
  let j := R/(6*B)
  have heq : R+6*B*X^2=W := Nat.sub_add_cancel (Nat.lt_of_sub_pos hr).le
  have mod : W%(6*B) ≤ R := by
    rw [← heq, Nat.add_mul_mod_self_left]
    exact Nat.mod_le _ _
  have mj := (Nat.mul_le_mul_left _ mod).trans_lt hu
  have hj : j < B^5/(100*A^b)+1 := by
    apply Nat.lt_succ_of_le
    have h0 : 0 < A := by omega
    rw [Nat.le_div_iff_mul_le (by positivity)]
    apply le_of_mul_le_mul_left _ (show 0 < 6*B by positivity)
    have h : 6*B*j ≤ R := Nat.mul_div_le _ _
    nlinarith only [Nat.mul_le_mul_left (100*A^b) h, hu]
  have hz : W/(6*B)-j=X^2 := by
    rw [← heq, Nat.add_mul_div_left _ _ (by positivity)]
    dsimp only [j]
    omega
  have c := twoList
  simp only [List.all_eq_true,List.mem_range] at c
  specialize c b (by omega)
  rw [if_pos hb] at c
  simp only [List.all_eq_true,List.mem_range] at c
  have ai : A/100 < (if b=7 then 71 else 2) := by split_ifs at * <;> omega
  specialize c (A/100) ai (A%100) (Nat.mod_lt _ (by decide))
  rw [show 100*(A/100)+A%100=A by omega, show A*b-2=B by omega] at c
  change (if 2 ≤ A ∧ 100*A^b < 6*B^6 ∧ 100*A^b*(W%(6*B)) < 6*B^6 then _ else _) = true at c
  rw [if_pos ⟨ha,cap,mj⟩] at c
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at c
  specialize c j hj
  change 0 < W-6*B*(W/(6*B)-j) → _ at c
  rw [hz] at c
  simp only [Nat.sqrt_eq'] at c
  exact c hr hu (by dsimp only [X];omega) (by dsimp only [X];omega) hl rfl

/- The sixth power is the borderline exponent. Its remainder has a
constant bound, and 3A-1 divides 729r-2, so the search is over divisors. -/
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma sixthTable :
    (List.range 234).all (fun r => (List.range 413).all fun i =>
      let N := 729*r-2
      if 0 < r ∧ 0 < i ∧ N % i = 0 then
        [i,N/i].all fun f =>
          let a := (f+1)/3
          let h := 5*a^2+1-4*a
          let z := (2*a^6-r)/f-h
          let x := z.sqrt
          decide (3 ≤ a → f+1=3*a → x%2=1 → 11 ≤ x → 6*a-2 ≤ x →
            f*(h+x^2)+r=2*a^6 → a=6 ∧ x=73)
      else true) = true := by decide +kernel

lemma tableSix (A F H r X : ℕ) (ha : 3 ≤ A) (hf : F+1=3*A)
    (hh : H=5*A^2+1-4*A) (hr : 0 < r) (hu : r < 234) (hx : X%2=1)
    (hl : 11 ≤ X) (hb : 6*A-2 ≤ X) (he : F*(H+X^2)+r=2*A^6)
    (hd : F ∣ 729*r-2) : A=6 ∧ X=73 := by
  let N := 729*r-2
  have hp : 0 < F := by omega
  have hn : 0 < N := by dsimp [N];omega
  obtain ⟨i,hi,hpos,hdiv,hmem⟩ :
      ∃ i < 413, 0 < i ∧ N%i=0 ∧ F ∈ [i,N/i] := by
    by_cases h : F < 413
    · exact ⟨F,h,hp,Nat.mod_eq_zero_of_dvd hd,by simp⟩
    · obtain ⟨z,hz⟩ := hd
      change N=F*z at hz
      have l : z < 413 := by
        by_contra! h413
        have := Nat.mul_le_mul (show 413 ≤ F by omega) h413
        dsimp only [N] at *
        omega
      have zp : 0 < z := Nat.pos_of_mul_pos_left (hz ▸ hn)
      refine ⟨z,l,zp,Nat.mod_eq_zero_of_dvd ⟨F,by rw [hz,mul_comm]⟩, ?_⟩
      rw [hz, Nat.mul_div_cancel _ zp]
      simp
  have c := sixthTable
  simp only [List.all_eq_true, List.mem_range] at c
  specialize c r hu i hi
  rw [if_pos ⟨hr,hpos,hdiv⟩] at c
  simp only [List.all_eq_true,decide_eq_true_eq] at c
  specialize c F hmem
  have ez : (2*A^6-r)/F-(5*A^2+1-4*A)=X^2 := by
    rw [← hh, ← he, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ hp, Nat.add_sub_cancel_left]
  rw [show (F+1)/3=A by omega, ez, Nat.sqrt_eq', ← hh] at c
  exact c ha hf hx hl hb he

lemma sixthDivisor (A F T r : ℕ) (hf : F+1=3*A) (he : F*T+r=2*A^6) :
    F ∣ 729*r-2 := by
  have e : 1 ≡ 3*A [MOD F] := by
    rw [← hf,add_comm]
    exact (Nat.add_mod_right _ _).symm
  have g : 2*A^6 ≡ r [MOD F] := by
    rw [← he,add_comm]
    exact Nat.add_mul_mod_self_left _ _ _
  apply Nat.ModEq.dvd'
  calc
    2 = 2*1^6 := by norm_num
    _ ≡ 2*(3*A)^6 [MOD F] := (e.pow 6).mul_left 2
    _ = 729*(2*A^6) := by ring
    _ ≡ 729*r [MOD F] := g.mul_left _

set_option maxHeartbeats 1300000 in
lemma twoSix (A B n : ℕ) (ha : 2 ≤ A) (hn : 5 ≤ n) (hd : A*6=B+2) :
    (∑ i ∈ Icc 1 n, i^(A-1))^6 ≠ ∑ i ∈ Icc 1 n, i^(B-1) := by
  intro he
  let X := 2*n+1
  let W := 24*A^6 + 6*(if A=2 then 6 else A*(A-1))*B - B*(B-1)*B
  let R := W-6*B*X^2
  obtain ⟨hl,hr,hu⟩ := twoReduced A 6 B n ha (by decide) hn hd he
  change B ≤ X at hl
  change 0 < R at hr
  change 100*A^6*R < 6*B^6 at hu
  have a3 : 3 ≤ A := by
    by_contra! h
    obtain rfl : A=2 := by omega
    obtain rfl : B=10 := by omega
    have := (moreHigh 2 10 6 n 0 (by decide) (by decide) (by decide) (by decide)
      hl (by omega) he).1
    norm_num at this
    nlinarith
  let F := 3*A-1
  let H := 5*A^2+1-4*A
  have hf : F+1=3*A := by dsimp [F];omega
  have hH : H+4*A=5*A^2+1 := Nat.sub_add_cancel (by nlinarith)
  have he' : R+12*(F*(H+X^2))=24*A^6 := by
    have eq : R+6*B*X^2=W := Nat.sub_add_cancel (Nat.lt_of_sub_pos hr).le
    have wp : 0 < W := by omega
    dsimp only [W] at wp eq
    rw [if_neg (by omega)] at wp eq
    have l := Nat.sub_add_cancel (Nat.lt_of_sub_pos wp).le
    rw [← eq] at l
    have hb : B=2*F := by omega
    rw [hb] at l
    zify [show 1 ≤ A by omega, show 1 ≤ 2*F by omega] at l hH hf ⊢
    linear_combination l + 12*(F:ℤ)*hH - (8*(F:ℤ)^2+24*(A:ℤ)*F-12*F)*hf
  let r := 2*A^6-F*(H+X^2)
  have er : F*(H+X^2)+r=2*A^6 := by
    dsimp only [r]
    omega
  have heq : R=12*r := by omega
  have up : r < 234 := by
    have aa : 0<A := by omega
    have l : 6*B^6 ≤ 6*(6*A)^6 := by gcongr;omega
    rw [heq] at hu
    by_contra! h
    nlinarith only [hu,l,Nat.mul_le_mul_left (A^6) h,Nat.zero_le (A^6)]
  have out := tableSix A F H r X a3 hf rfl (by omega) up (by dsimp only [X];omega)
    (by dsimp only [X];omega) (by omega) er (sixthDivisor A F _ r hf er)
  dsimp only [X] at out
  obtain rfl : A=6 := by omega
  obtain rfl : n=36 := by omega
  obtain rfl : B=34 := by omega
  exact absurd he (by decide +kernel)

theorem secondDiagonal (A b B n : ℕ) (ha : 2 ≤ A) (hb : 6 ≤ b) (hn : 5 ≤ n)
    (hd : A*b=B+2) :
    (∑ i ∈ Icc 1 n, i^(A-1))^b ≠ ∑ i ∈ Icc 1 n, i^(B-1) := by
  rcases hb.eq_or_lt with rfl|h
  · exact twoSix A B n ha hn hd
  · exact twoLarge A B b n ha h hn hd

/-! When the diagonal index is odd, the first-order 2-adic term is
incompatible with a small endpoint. This is independent of the size of b. -/

lemma nearOne (i m t n : ℕ) (hm : Odd m) (ht : 2 ≤ t)
    (hn : n=2^(i+2)*m+1 ∨ (n=2^(i+2)*m+2 ∧ i+2 ≤ t)) :
    2*(2:ℤ)^(i+1) ∣ ((∑ k ∈ Icc 1 n, k^t : ℕ) : ℤ) - (1+2^(i+1)*((t:ℤ)+1)) := by
  let M := (2:ℤ)^(i+1)
  let Y := ∑ k ∈ Finset.range (2^(i+2)*m+1), (k:ℤ)^t
  have pm : 2*M=(2:ℤ)^(i+2) := (pow_succ' _ _).symm
  have h : 2*M ∣ Y-M*((t:ℤ)+1) := by
    rcases Nat.even_or_odd t with ev|od
    · have hY : 2*M ∣ Y-m*M := by rw [pm]; exact YE i t m ev (by omega)
      have hd : (2:ℤ) ∣ (m:ℤ)-(t+1) := by
        obtain ⟨d,hd⟩ := hm
        obtain ⟨e,he⟩ := ev
        omega
      exact dvd_of_eq _ _ _ (dvd_add hY (mul_dvd_mul hd (dvd_refl M))) (by ring)
    · have hY : 2*M ∣ Y := by
        rw [pm]
        apply YO i t m od
        obtain ⟨d,hd⟩ := od
        omega
      have hd : (2:ℤ) ∣ (t:ℤ)+1 := by obtain ⟨d,hd⟩ := od; omega
      exact dvd_sub hY (dvd_of_eq _ _ _ (mul_dvd_mul hd (dvd_refl M)) (by ring))
  rw [icc_eq_P t n (by omega)]
  rcases hn with rfl|⟨rfl,hi⟩
  · rw [P_succ t (2^(i+2)*m+1)]
    have l := npow i t m
    rw [← pm] at l
    exact dvd_of_eq _ _ _ (dvd_add h l) (by dsimp only [M,Y];ring)
  · rw [S_split]
    have l := nsum i t m hi
    rw [← pm] at l
    exact dvd_of_eq _ _ _ (dvd_add h l) (by dsimp only [M,Y];ring)

lemma powerNear {M S T : ℤ} (hm : (2:ℤ) ∣ M)
    (h : 2*M ∣ S-(1+M*T)) (b : ℕ) : 2*M ∣ S^b-(1+M*(T*b)) := by
  have hd : M ∣ S-1 := by
    have := (dvd_mul_left M 2).trans h
    exact dvd_of_eq _ _ _ (dvd_add this (dvd_mul_right M T)) (by ring)
  have he : 2*M ∣ (S-1)^2 :=
    (dvd_of_eq _ _ _ (mul_dvd_mul hm (dvd_refl M)) (by ring : M*M=M^2)).trans (pow_dvd_pow_of_dvd hd 2)
  have e := he.trans (sq_dvd_add_pow_sub_sub (S-1) 1 b)
  simp only [one_pow] at e
  rw [show 1+(S-1)=S by ring] at e
  exact dvd_of_eq _ _ _ (dvd_add e (dvd_mul_of_dvd_left h (b:ℤ))) (by ring)

theorem oddIndex (A B b d n : ℕ) (ha : 2 ≤ A) (hb : 3 ≤ b) (hn : 5 ≤ n)
    (hc : (A-1)*b<B-1) (hd : A*b=B+d) (ho : Odd d)
    (he : (∑ i ∈ Icc 1 n, i^(A-1))^b = ∑ i ∈ Icc 1 n, i^(B-1)) : 2^A ≤ n := by
  by_contra! hsmall
  have ha3 : 3 ≤ A := by
    by_contra! h
    obtain rfl : A=2 := by omega
    norm_num at hsmall
    omega
  have hca : A-1 ≤ B-1 := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hc.le
  have good : n%4=1 ∨ n%4=2 := by
    by_contra! h
    have e := mod4_case (A-1) b (B-1) n (by omega) (by omega) hc (by omega)
      (by omega) he
    simp only [Prod.mk.injEq] at e
    omega
  obtain ⟨i,m,hm,hform⟩ : ∃ i m : ℕ, Odd m ∧
      (n=2^(i+2)*m+1 ∨ (n=2^(i+2)*m+2 ∧ i+2 ≤ A-1)) := by
    rcases good with h|h
    · obtain ⟨i,m,hm,e⟩ := decomp n hn h
      exact ⟨i,m,hm,.inl e⟩
    · obtain ⟨i,m,hm,e⟩ := decomp (n-1) (by omega) (by omega)
      refine ⟨i,m,hm,.inr ⟨by omega,?_⟩⟩
      by_contra! hu
      have l := Nat.pow_le_pow_right (show 0<2 by decide) (by omega : A ≤ i+2)
      have := Nat.le_mul_of_pos_right (2^(i+2)) hm.pos
      omega
  have h1 := nearOne i m (A-1) n hm (by omega) hform
  have h2 := nearOne i m (B-1) n hm (by omega) (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_one, sub_add_cancel] at h1 h2
  have p := powerNear (dvd_pow_self _ (by omega)) h1 b
  rw [← Nat.cast_pow, he] at p
  let M := (2:ℤ)^(i+1)
  have heq : (A:ℤ)*b=B+d := by exact_mod_cast hd
  have h3 : 2*M ∣ (d:ℤ)*M := by
    apply dvd_of_eq _ _ _ (dvd_sub h2 p)
    dsimp only [M]
    rw [heq]
    ring
  have l : (2:ℤ) ∣ d := (mul_dvd_mul_iff_right (show M≠0 by dsimp [M];positivity)).mp h3
  obtain ⟨t,ht⟩ := ho
  omega

/- The table contains only upper brackets for cube roots. Every bracket is
certified in the kernel by the two inequalities before the loop of length two.
Zeros outside the active range have no mathematical significance. -/
set_option maxHeartbeats 42000000 in
set_option maxRecDepth 8192 in
lemma thirdTable : ∃ table : ℕ → ℕ → ℕ,
    (List.range 61).all (fun a =>
      (List.range 117).all fun t =>
        let k := a*t-3
        let y := 8*a^t
        let M := max 11 (max k (2^(a+1)+1))
        if 2 ≤ a ∧ 6 ≤ t ∧ 625*y < 6*k^16 ∧ 5*2^(a+1) < k^5 ∧ k*M^3 < y then
          let s := table a t
          decide (y ≤ k*(s+1)^3 ∧ 5*k*(s-2)^3+k^3*(s-2) ≤ 5*y ∧
            (List.range 2).all (fun j =>
              let x := s-j
              let r := 6*y + t*(if a=2 then 6 else a*(a-1))*k*x-(6*x^2+k*(k-1))*k*x
              decide (M ≤ x → x%2=1 → 5*y < 5*k*x^3+k^3*x → 0 < r → k^5 ≤ 5*x*r)) = true)
        else true) = true := by
  refine ⟨fun a t => (([
    [],
    [],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32,39,49,60,75,93,115,143,178,222,276,343,427,532,662,825,1029,1283,1600,1997,2492,3111,3885,4852,6061,7573,9464,11830,14790,18493,23128,28930,36191,45283,56666,70921,88772,111132,139139,174226,218185,273264,342284,428780,537185,673061,843383,1056898,1324581,1660198,2081019,2608711,3270458,4100369,5141244,6446789,8084401,10138659,12715714,15948792,20005108,25094549,31480574,39493897,49549678,62169100,78006478,97883290,122830923,154144359,193449598,242788344,304724367,382477104,480089477,602638681,756500985,949684355,1192246316,1496818890,1879268062,2359522289,2962613395,3719984318,4671132188,5865672741,7365934186,9250216376,11616886033,14589522577,18323384258,23013533483,28905047328,36305848583,45602830230,57282119095,71954541690,90387628409,113545835520],
    [0,0,0,0,0,0,0,0,0,0,0,36,50,70,99,139,197,278,393,556,788,1117,1585,2251,3199,4549,6472,9213,13121,18697,26652,38007,54220,77376,110456,157728,225296,321897,460035,657614,940267,1344704,1923501,2751974,3938025,5636257,8068224,11551453,16541073,23689523,33932182,48610218,69646816,99800020,143025521,204997230,293854335,421273435,604007340,866093785,1242025944,1781303850,2554968577,3664983552,5257704353,7543219956,10823126364,15530411185,22286733342,31984688962,45905968813,65891074911],
    [0,0,0,0,0,0,0,0,0,39,60,93,143,222,343,532,825,1283,1997,3111,4852,7573,11830,18493,28930,45283,70921,111132,174226,273264,428780,673061,1056898,1660198,2608711,4100369,6446789,10138659,15948792,25094549,39493897,62169100,97883290,154144359,242788344,382477104,602638681,949684355,1496818890,2359522289,3719984318,5865672741,9250216376,14589522577,23013533483,36305848583,57282119095,90387628409],
    [0,0,0,0,0,0,0,0,0,71,118,195,324,540,899,1502,2512,4206,7052,11837,19887,33441,56279,94782,159733,269356,454466,767188,1295716,2189326,3700760,6258047,10586282,17914101,30323864,51345678,86965225,147333979,249671813,423194137,717476990,1216661032,2063573495,3500699002,5939777104,10080043413,17109137230,29044510975,49313665280,83740383311,142221225588],
    [0,0,0,0,0,0,0,0,0,0,203,358,631,1116,1978,3509,6237,11100,19779,35281,62995,112578,201345,360366,645406,1156603,2073848,3720422,6677496,11990207,21538630,38705785,69580796,125126379,225084443,405015025,728984787,1312443789,2363478528,4257215068,7670032757,13821706280,24912332134,44910841339,80978208681,146036583548,263407590614],
    [0,0,0,0,0,0,0,0,0,0,323,597,1109,2065,3851,7194,13461,25221,47313,88852,167023,314240,591684,1114882,2102098,3965861,7486209,14138653,26715251,50501124,95503718,180677948,341936134,647336586,1225890920,2322212760,4400209558,8339867818,15810778446,29981263253,56864855448,107877389663,204693896345,388475064835],
    [0,0,0,0,0,0,0,0,0,0,0,931,1808,3518,6859,13399,26214,51355,100731,197790,388743,764713,1505478,2965926,5846948,11533412,22762777,44948307,88798531,175504413,347014069,686390345,1358156083,2688270812,5322705301,10541924969,20884698960,41385730796,82031565362,162634869954,322510160570,639683817503],
    [0,0,0,0,0,0,0,0,0,0,0,1377,2781,5629,11416,23194,47197,96170,196194,400678,819072,1675804,3431338,7030925,14415958,29575578,60710119,124683456,256188895,526624449,1082973931,2227919864,4584955691,9438764621,19437074225,40038187382,82497052376,170026376223,350511186130,722752390978],
    [0,0,0,0,0,0,0,0,0,0,0,0,4089,8572,18007,37895,79872,168574,356209,753499,1595418,3380958,7170400,15217899,32318203,68674843,146011015,310593890,661002962,1407351877,2997628753,6387298369,13614767886,29030025107,61918443236,132105278429,281929544901,601831120078,1285038715567],
    [0,0,0,0,0,0,0,0,0,0,0,0,5795,12541,27197,59086,128560,280101,611000,1334221,2916271,6379703,13967233,30600410,67084879,147156484,322976647,709221215,1558099221,3424498061,7529640873,16562104055,36442667760,80213727595,176612914574,388976652832,856928724537,1888336223767],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,17752,39632,88636,198537,445305,999979,2247934,5058116,11391098,25673138,57902680,130676755,295090274,666726885,1507160601,3408580440,7712153690,17456334317,39527020845,89534063411,202873903427,459831914222,1042555493961,2364390382767],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,24438,56037,128720,296126,682166,1573328,3632519,8394753,19416854,44945453,104111441,241318520,559679381,1298745672,3015276098,7003775497,16275157518,37834952847,87988241686,204695865009,476361884500,1108918975503,2582198518626],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,32857,77228,181836,428794,1012510,2393674,5664857,13419107,31814754,75486445,179231652,425833218,1012326179,2407893295,5730227891,13642955467,32496205951,77433995240,184583952349,440158445479,1049947280343,2505305468896],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,104103,250823,605248,1462447,3537858,8567581,20767596,50382990,122325399,297203746,722554587,1757692263,4278096590,10417799052,25380668797,61861092308,150836603730,367924758981,897767678638,2191351999228,5350507106045],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,137655,338880,835531,2062809,5098803,12616369,31247129,77456011,192147494,477000580,1184899542,2945097534,7324081383,18223176246,45362449402,112968194097,281442942393,701435125381,1748788209453,4361441353545],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,449580,1131115,2849608,7187468,18147766,45864800,116012474,293673065,743922711,1885687370,4782630805,12136658748,30814042260,78270759548,198901263667,505649858062,1285952975213,3271543771723,8325750609644],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,586888,1504995,3864500,9934896,25567560,65860338,169795864,438090850,1131111090,2922296463,7554371944,19539227473,50563077358,130906376385,339058856019,878544204401,2277271900418,5904981066452,15316694781254],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1971788,5155258,13494341,35359690,92741379,243448334,639548822,1681296697,4422753511,11641153183,30657309611,80777240392,212934017036,561549379954,1481511358736,3910071210200,10323254027170],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2547828,6776259,18043490,48095692,128321609,342658319,915706193,2448807024,6552854142,17545314739,47003093698,125982008544,337824822152,906277815925,2432232992552,6529975665559,17537599120850],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,8788975,23786762,64444689,174761840,474322458,1288350197,3501849759,9524417951,25919937546,70577121264,192269595933,524032381912,1428868635668,3897628384614,10635821482710],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,11262476,30957691,85183917,234614071,646722344,1784081252,4925094337,13604784734,37603063411,103989416340,287721045299,796443291454,2205589413300,6110381798554,16934580365123],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,39821389,111209796,310868584,869716618,2435070081,6822572463,19127662592,53657440527,150602524747,422912993102,1188147764775,3339461062561,9389794986880,26411811248773],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,50677091,143549535,407004128,1154948925,3279890415,9320919001,26505442276,75416359832,214699099929,611520845994,1742580617204,4967763596557,14167809027468,40420972428754],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,183373279,527041229,1516072215,4364430852,12572975015,36243095883,104536175298,301676844852,871031075279,2516087946579,7271170810339,21021153738611],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,232006793,675598693,1968989899,5742889481,16761775059,48953781606,143056128793,418273794940,1223576335134,3580980102338,10484773357610,30710706141705],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,290944695,857953324,2532114324,7478854873,22104941124,65376279858,193466127759,572827105113,1696908139594,5029137029789,14911277354683,44229272129294],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1080102918,3226643068,9646477018,28859505997,86394389581,258783151510,775568684602,2325522892163,6976237813894,20936694920871,62859147929099],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1348832569,4076853506,12331731829,37327189060,113058417080,342636989542,1038961206343,3151958149974,9566692222981,29048873977261,88240970406268],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5110416128,15633782790,47860147878,146608893112,449366042822,1378078203245,4228277121331,12979358267864,39859247197360,122455527987393],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6358727060,19666443361,60867229188,188502657398,584123946606,1811032151485,5617760540827,17434136245953,54128214254807],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,24559743722,76820743226,240441453038,752997800902,2359454631182,7396826239710,23199536433005,72794607466104],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,30461605472,96263785555,304403176656,963138822298,3049032847122,9657197930428,30601324517283,97009728600490],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,37539627862,119818130869,382675933364,1222906258413,3910106986865,12508345953000,40032356041964,128176484044650],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,148192723491,477895048877,1542025433853,4978333090231,16080223986738,51963718531772,167994186686261],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,182192789548,593083194319,1931760824104,6295416302989,20526327013585,66957307628876,218509635836642],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,731693782435,2405105081371,7909919588461,26027097128679,85679971451267,282175131267434],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,897657797065,2976984963971,9878153173580,32793705129395,108919365513887],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3664485148451,12265150210837,41072237175832,137601668918947],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4487090931171,15145734344277,51148317203273,172811321126987],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5466950853712,18605685076424,63352197180220,215812947464363],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,22743007043523,78064348744115,268075650605982],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,27669309518855,95721591210399,331299854594273],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,116823792439119,407446897516489],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,141941180556465,498771578762634],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,171722306066348,607857876825441],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,737658063881996],
    [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,891535453913772],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    [],
    []
  ] : List (List ℕ)).getD a []).getD t 0, ?_⟩
  decide +kernel

lemma threeLimits (A b B : ℕ) (ha : 2 ≤ A) (hd : A*b=B+3)
    (hu : 625*(8*A^b) < 6*B^16) (hl : 5*2^(A+1)<B^5) :
    b ≤ 116 ∧ A ≤ 60 := by
  have bu : b ≤ 116 := by
    by_contra! h117
    have gh := grow (C:=6*2^16) (D:=5000) (A:=2) (k:=117) (r:=16)
      (by decide) h117 (by decide) (by decide)
    have gt : 6*b^16 ≤ 5000*A^(b-16) := by
      apply le_trans _ (Nat.mul_le_mul_left 5000 (Nat.pow_le_pow_left ha (b-16)))
      apply le_of_mul_le_mul_right _ (show (0:ℕ)<2^16 by decide)
      rw [mul_assoc 5000, ← pow_add, Nat.sub_add_cancel (by omega)]
      nlinarith only [gh]
    apply hu.not_ge
    calc
      _ ≤ 6*(A*b)^16 := by gcongr;omega
      _ = 6*b^16*A^16 := by ring
      _ ≤ 5000*A^(b-16)*A^16 := Nat.mul_le_mul_right _ gt
      _ = _ := by rw [mul_assoc 5000, ← pow_add, Nat.sub_add_cancel (by omega)];ring
  refine ⟨bu, ?_⟩
  by_contra! h61
  have gh := grow (C:=116^5) (D:=10) (A:=2) (k:=61) (r:=5)
    (by decide) h61 (by decide) (by decide)
  apply hl.not_ge
  calc
    _ ≤ (116*A)^5 := Nat.pow_le_pow_left (by nlinarith) _
    _ = 116^5*A^5 := mul_pow _ _ _
    _ ≤ 10*2^A := gh
    _ = _ := by rw [pow_succ];ring

lemma threeList (A b B X : ℕ) (ha : 2 ≤ A) (hb : 6 ≤ b) (hd : A*b=B+3)
    (hodd : X%2=1) (hm : max 11 (max B (2^(A+1)+1)) ≤ X)
    (hy : B*X^3 < 8*A^b) (hy' : 5*(8*A^b) < 5*B*X^3+B^3*X)
    (hr : let R := 6*(8*A^b)+b*(if A=2 then 6 else A*(A-1))*B*X-(6*X^2+B*(B-1))*B*X
          0 < R ∧ 5*X*R < B^5) : False := by
  let Y := 8*A^b
  let M := max 11 (max B (2^(A+1)+1))
  have xb : B ≤ X := by omega
  have xu : 5*X < B^5 := (Nat.le_mul_of_pos_right _ hr.1).trans_lt hr.2
  have hl : 5*2^(A+1)<B^5 := by omega
  have bp : 0 < B := by nlinarith
  have hu : 625*Y < 6*B^16 := by
    have lt : 5*Y < 6*B*X^3 := by
      have le : B^3*X ≤ B*X^3 := by
        calc
          _ = B*B^2*X := by ring
          _ ≤ B*X^2*X := by gcongr
          _ = _ := by ring
      dsimp only [Y]
      nlinarith only [hy',le]
    calc
      _ = 125*(5*Y) := by ring
      _ < 125*(6*B*X^3) := Nat.mul_lt_mul_of_pos_left lt (by decide)
      _ = 6*B*(5*X)^3 := by ring
      _ ≤ 6*B*(B^5)^3 := by gcongr
      _ = _ := by ring
  obtain ⟨bu,au⟩ := threeLimits A b B ha hd hu hl
  have h0 : B*M^3 < Y := lt_of_le_of_lt (Nat.mul_le_mul_left B (Nat.pow_le_pow_left hm _)) hy
  obtain ⟨tab,check⟩ := thirdTable
  simp only [List.all_eq_true, List.mem_range] at check
  specialize check A (by omega) b (by omega)
  rw [show A*b-3=B by omega, if_pos ⟨ha,hb,hu,hl,h0⟩, decide_eq_true_eq] at check
  obtain ⟨up,lo,cut⟩ := check
  let s := tab A b
  have xh : X ≤ s := by
    by_contra! l
    exact hy.not_ge (up.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left l _)))
  have xl : s-X < 2 := by
    by_contra! l
    have : X ≤ s-2 := by omega
    apply hy'.not_ge
    apply le_trans _ lo
    change 5*B*X^3+B^3*X ≤ 5*B*(s-2)^3+B^3*(s-2)
    gcongr
  simp only [decide_eq_true_eq] at cut
  specialize cut (s-X) xl
  rw [show tab A b - (s-X) = X from Nat.sub_sub_self xh] at cut
  exact hr.2.not_ge (cut hm hodd hy' hr.1)

theorem thirdDiagonal (A b B n : ℕ) (ha : 2 ≤ A) (hb : 6 ≤ b) (hn : 5 ≤ n)
    (hd : A*b=B+3) :
    (∑ i ∈ Icc 1 n, i^(A-1))^b ≠ ∑ i ∈ Icc 1 n, i^(B-1) := by
  intro he
  have hc : (A-1)*b < B-1 := by
    have := Nat.le_mul_of_pos_left b (by omega : 0 < A)
    rw [Nat.sub_mul]
    omega
  have ml := oddIndex A B b 3 n ha (by omega) hn hc hd (by decide) he
  obtain ⟨hl,hh⟩ := coarse A B b 3 n ha (by omega) (by decide) (by decide) hb hn hd he
  have h := moreHigh A B b n 1 ha hb (by decide) hd hl (hh hb) he
  dsimp only at h
  simp only [pow_one, show 2^(1+2)=8 by decide] at h
  let X := 2*n+1
  let R := 6*(8*A^b)+b*(if A=2 then 6 else A*(A-1))*B*X-(6*X^2+B*(B-1))*B*X
  have hi : B*X^3 < 8*A^b := by
    rw [show B*X^3=B*X*X^2 by ring]
    exact h.1
  have hj : 5*(8*A^b) < 5*B*X^3+B^3*X := by
    rw [show 5*B*X^3=5*B*X*X^2 by ring]
    exact h.2.1
  have maj : 5*X*R < B^5 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le X)
    rw [show 5*X*R*X=5*X^2*R by ring]
    exact h.2.2.2
  have hm : max 11 (max B (2^(A+1)+1)) ≤ X := by
    dsimp only [X]
    rw [pow_succ]
    omega
  exact threeList A b B X ha hb hd (by dsimp only [X];omega) hm hi hj ⟨h.2.2.1,maj⟩

/-! Expanding at the nearest multiple of eight. -/

lemma binTwo (t : ℕ) :
    2 * ((t.choose 2 : ℕ) : ℤ) = (t:ℤ)*((t:ℤ)-1) := by
  induction t with
  | zero => norm_num
  | succ t ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

lemma shiftThird (x p : ℤ) (t : ℕ) :
    p^3 ∣ (x+p)^(t+2) - (x^(t+2) + (↑t+2)*p*x^(t+1) +
      (↑((t+2).choose 2):ℤ)*p^2*x^t) := by
  induction t with
  | zero => norm_num; exact dvd_of_eq _ _ _ (dvd_zero _) (by ring)
  | succ t ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r*(x+p)+↑((t+2).choose 2)*x^t, ?_⟩
    rw [show t.succ+2=t+2+1 by omega, pow_succ (x+p), eq_add_of_sub_eq hr,
      Nat.choose_succ_succ (t+2) 1, Nat.choose_one_right]
    push_cast
    ring

lemma eightPowers (j : ℕ) (hj : j < 8) :
    (128:ℤ) ∣ (j:ℤ)^7*((j:ℤ)^32-1) := by
  interval_cases j <;> decide +kernel

lemma eightBase (t : ℕ) (ht : 6 ≤ t) :
    (128:ℤ) ∣ (∑ j ∈ range 8, (j:ℤ)^t) -
      (if t%2=0 then (1-6*(t:ℤ))*4 else (t:ℤ)*(7-6*(t:ℤ))*4^2) := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t < 39
    · simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      interval_cases t <;> decide +kernel
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 39 ≤ t by omega)
    have old := ih (7+r) (by omega) (by omega)
    have hsum : (128:ℤ) ∣ (∑ j ∈ range 8, (j:ℤ)^(39+r)) -
        (∑ j ∈ range 8, (j:ℤ)^(7+r)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.dvd_sum
      intro j hj
      exact dvd_of_eq _ _ _ (dvd_mul_of_dvd_left (eightPowers j (mem_range.mp hj)) ((j:ℤ)^r))
        (by ring)
    rw [show (39+r)%2=(7+r)%2 by omega]
    split_ifs at old ⊢
    · exact dvd_of_eq _ _ _ (dvd_add (dvd_add hsum old) (show (128:ℤ) ∣ 768 by decide))
        (by push_cast; ring)
    · apply dvd_of_eq _ _ _ (dvd_add (dvd_add hsum old) (dvd_mul_right (128:ℤ)
        (4*(6*(46+2*r)-7))))
      push_cast; ring

lemma twoBlockShift (t i m : ℕ) (ht : 6 ≤ t) :
    let z := (2:ℤ)^(i+2)
    let p := 2*z*m
    64*z ∣ (∑ j ∈ range (2^(i+3)), ((j:ℤ)+p)^t) -
      ((∑ j ∈ range (2^(i+3)), (j:ℤ)^t) +
      (t:ℤ)*p*(∑ j ∈ range (2^(i+3)), (j:ℤ)^(t-1))) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
  rw [add_comm 2 r, show r+2-1=r+1 by omega]
  intro z p
  let l := (↑((r+2).choose 2):ℤ)*p^2
  have a : 64*z ∣ (∑ j ∈ range (2^(i+3)), ((j:ℤ)+p)^(r+2)) -
      ((∑ j ∈ range (2^(i+3)), (j:ℤ)^(r+2)) +
      (↑(r+2:ℕ):ℤ)*p*(∑ j ∈ range (2^(i+3)), (j:ℤ)^(r+1)) +
      l*(∑ j ∈ range (2^(i+3)), (j:ℤ)^r)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib,
      ← sum_sub_distrib]
    apply Finset.dvd_sum
    intro j _
    push_cast
    have d : 64*z ∣ p^3 := ⟨2*((2:ℤ)^i)^2*m^3, by dsimp [p,z]; ring⟩
    exact d.trans (shiftThird j p r)
  have b : 64*z ∣ l*(∑ j ∈ range (2^(i+3)), (j:ℤ)^r) := by
    obtain ⟨v,hv⟩ := E_dvd (i+2) r
    rw [hv]
    exact ⟨↑((r+2).choose 2)*((2:ℤ)^i)^2*m^2*v, by dsimp [l,p,z]; ring⟩
  exact dvd_of_eq _ _ _ (dvd_add a b) (by ring)

lemma doubleBlock (t i m : ℕ) (ht : 6 ≤ t)
    (ih : ∀ t : ℕ, 6 ≤ t →
      (32:ℤ)*2^(i+2) ∣ (∑ j ∈ range (2^(i+3)), (j:ℤ)^t) -
        (if t%2=0 then (1-6*(t:ℤ))*(2^(i+2)) else (t:ℤ)*(7-6*(t:ℤ))*(2^(i+2))^2)) :
    let z := (2:ℤ)^(i+2)
    64*z ∣ (∑ j ∈ range (2^(i+3)*(m+1)), (j:ℤ)^t) -
      ((∑ j ∈ range (2^(i+3)*m), (j:ℤ)^t) +
      (∑ j ∈ range (2^(i+3)), (j:ℤ)^t) +
      (if t%2=0 then 0 else 2*m*z^2*t*(7-6*(t:ℤ)))) := by
  intro z
  let p := 2*z*m
  have h : 64*z ∣ (t:ℤ)*p*(∑ j ∈ range (2^(i+3)), (j:ℤ)^(t-1)) -
      (if t%2=0 then 0 else 2*m*z^2*t*(7-6*(t:ℤ))) := by
    split_ifs with he
    · have hodd : Odd (t-1) := by rw [Nat.odd_iff]; omega
      obtain ⟨r, hr⟩ := Od (i+2) (t-1) hodd (by omega)
      have hd : z^2 ∣ (∑ j ∈ range (2^(i+3)), (j:ℤ)^(t-1)) := by
        exact ⟨↑(t-1)+2*r, by rw [eq_add_of_sub_eq hr]; dsimp [z]; ring⟩
      obtain ⟨v,hv⟩ := hd
      obtain ⟨u,hu⟩ := Nat.even_iff.mpr he
      rw [hv,hu]
      exact ⟨(u:ℤ)*((2:ℤ)^i)^2*m*v, by dsimp [p,z]; ring⟩
    · have hi := ih (t-1) (by omega)
      rw [if_pos (show (t-1)%2=0 by omega), Nat.cast_sub (by omega : 1 ≤ t)] at hi
      obtain ⟨v,hv⟩ := hi
      rw [eq_add_of_sub_eq hv]
      exact ⟨(t:ℤ)*z*m*v, by dsimp [p,z]; ring⟩
  have h1 := twoBlockShift t i m ht
  dsimp only at h1
  have hs : (∑ j ∈ range (2^(i+3)*(m+1)), (j:ℤ)^t) =
      (∑ j ∈ range (2^(i+3)*m), (j:ℤ)^t) +
      ∑ j ∈ range (2^(i+3)), ((j:ℤ)+p)^t := by
    rw [Nat.mul_succ, Finset.sum_range_add]
    congr 1; apply sum_congr rfl; intro j _
    dsimp [p,z]; ring
  exact dvd_of_eq _ _ _ (dvd_add h1 h) (by rw [hs]; dsimp only [p,z]; ring)

lemma pureEight (i : ℕ) :
    ∀ t : ℕ, 6 ≤ t →
      (32:ℤ)*2^(i+2) ∣ (∑ j ∈ range (2^(i+3)), (j:ℤ)^t) -
        (if t%2=0 then (1-6*(t:ℤ))*(2^(i+2)) else (t:ℤ)*(7-6*(t:ℤ))*(2^(i+2))^2) := by
  induction i with
  | zero =>
    intro t ht
    simpa only [show (32:ℤ)*4=128 by norm_num, show (2:ℕ)^(0+3)=8 by norm_num, show (2:ℤ)^(0+2)=4 by norm_num]
      using eightBase t ht
  | succ i ih =>
    intro t ht
    have d := doubleBlock t i 1 ht ih
    simp only [mul_one, show (2:ℕ)^(i+3)*(1+1)=2^(i+1+3) by ring] at d
    obtain ⟨v,hv⟩ := d
    obtain ⟨r, hr⟩ := ih t ht
    refine ⟨r+v, ?_⟩
    rw [eq_add_of_sub_eq hv, eq_add_of_sub_eq hr]
    split_ifs <;> push_cast <;> ring

lemma eightBlocks (t i m : ℕ) (ht : 6 ≤ t) :
    let z := (2:ℤ)^(i+2)
    32*z ∣ (∑ j ∈ range (2^(i+3)*m), (j:ℤ)^t) -
      (if t%2=0 then (1-6*(t:ℤ))*(z*m) else (t:ℤ)*(7-6*(t:ℤ))*(z*m)^2) := by
  induction m with
  | zero => intro z; simp
  | succ m ih =>
    intro z
    obtain ⟨v,hv⟩ := doubleBlock t i m ht (pureEight i)
    obtain ⟨r,hr⟩ := pureEight i t ht
    obtain ⟨w,hw⟩ := ih
    refine ⟨r+w+2*v, ?_⟩
    rw [eq_add_of_sub_eq hv, eq_add_of_sub_eq hw, eq_add_of_sub_eq hr]
    dsimp only [z]
    split_ifs <;> push_cast <;> ring

lemma addUnit (t i : ℕ) (u : ℤ) (ht : 6 ≤ t) :
    let z := (2:ℤ)^(i+2)
    let y := z*u
    let V := (if t%2=0 then 1-4*(t:ℤ)+2*(t:ℤ)*((t:ℤ)-1)*y
      else 2*(t:ℤ)+(t:ℤ)*(5-4*(t:ℤ))*y)
    32*z ∣ (if t%2=0 then (1-6*(t:ℤ))*y else (t:ℤ)*(7-6*(t:ℤ))*y^2) + (1+2*y)^t - (1+y*V) := by
  intro z y V
  have aux : 32*z ∣ (1+2*y)^t - (1+(t:ℤ)*(2*y) + ↑(t.choose 2)*(2*y)^2) := by
    have d : 32*z ∣ (2*y)^3 := ⟨4*((2:ℤ)^i)^2*u^3, by dsimp [y,z];ring⟩
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ t by omega)
    rw [add_comm 2 r]
    have h := shiftThird 1 (2*y) r
    simp only [one_pow, mul_one] at h
    push_cast
    exact d.trans h
  apply dvd_of_eq _ _ _ aux
  dsimp only [V]
  split_ifs <;> linear_combination (-2*y^2)*binTwo t

lemma awayEven (i m t : ℕ) (ht : i+7 ≤ t) :
    (32:ℤ)*2^(i+2) ∣ ((2:ℤ)*m)^t := by
  rw [mul_pow, show (32:ℤ)*2^(i+2)=2^(i+7) by ring]
  exact dvd_mul_of_dvd_left (pow_dvd_pow _ ht) _

lemma signedEnd (t i m n N : ℕ) (u : ℤ) (ht : 6 ≤ t) (hN : N=2^(i+3)*m)
    (hu : ((u=(m:ℤ) ∧ (n=N+1 ∨ (n=N+2 ∧ i+7 ≤ t))) ∨
      (u= -(m:ℤ) ∧ (N=n+2 ∨ (N=n+3 ∧ i+7 ≤ t))))) :
    let z := (2:ℤ)^(i+2)
    let y := z*u
    let V := (if t%2=0 then 1-4*(t:ℤ)+2*(t:ℤ)*((t:ℤ)-1)*y
      else 2*(t:ℤ)+(t:ℤ)*(5-4*(t:ℤ))*y)
    ∃ s : ℤ, (s=1 ∨ s= -1) ∧
      32*z ∣ s*(↑(∑ j ∈ Icc 1 n, j^t : ℕ):ℤ) - (1+y*V) := by
  intro z y V
  rw [icc_eq_P t n (by omega)]
  have he : N%2=0 := by
    rw [hN, pow_succ', mul_assoc]
    omega
  have hn : (N:ℤ)=2*(z*m) := by rw [hN]; dsimp [z]; ring
  have aux (k : ℕ) (hk : k%2=0) (hl : i+7 ≤ t) : (32:ℤ)*z ∣ (k:ℤ)^t := by
    obtain ⟨r, hr⟩ := Nat.even_iff.mpr hk
    rw [hr, ← two_mul]
    push_cast
    exact awayEven i r t hl
  have base : 32*z ∣ (N:ℤ)^t := by
    refine dvd_trans ?_ (pow_dvd_pow _ (show 3 ≤ t by omega))
    exact ⟨4*((2:ℤ)^i)^2*m^3, by rw [hn];dsimp [z];ring⟩
  have a := eightBlocks t i m ht
  rw [← hN] at a
  have b := addUnit t i u ht
  rcases hu with ⟨h,hh⟩|⟨h,hh⟩
  · have g : 32*z ∣ (∑ j ∈ range (n+1), (j:ℤ)^t) -
        ((∑ j ∈ range N, (j:ℤ)^t) + (1+2*y)^t) := by
      have hy : 1+2*y=((N+1:ℕ):ℤ) := by dsimp [y]; rw [h]; rw [hn];ring
      rw [hy]
      rcases hh with rfl|⟨rfl,hl⟩
      · exact dvd_of_eq _ _ _ base (by rw [P_succ t (N+1),P_succ t N];ring)
      · exact dvd_of_eq _ _ _ (dvd_add base (aux (N+2) (by omega) hl))
          (by rw [P_succ t (N+2), P_succ t (N+1),P_succ t N];ring)
    refine ⟨1,.inl rfl,dvd_of_eq _ _ _ (dvd_add (dvd_add g a) b) ?_⟩
    dsimp only [V,y,z]; rw [h];ring
  · have g : 32*z ∣ (∑ j ∈ range (n+1), (j:ℤ)^t) -
        ((∑ j ∈ range N, (j:ℤ)^t) - ((N:ℤ)-1)^t) := by
      rcases hh with e|⟨e,hl⟩
      · apply dvd_of_eq _ _ _ (dvd_zero _)
        rw [e, P_succ t (n+1)]
        push_cast
        rw [show (n:ℤ)+2-1=n+1 by ring];ring
      · apply dvd_of_eq _ _ _ (dvd_neg.mpr (aux (n+1) (by omega) hl))
        rw [e, P_succ t (n+2),P_succ t (n+1)]
        push_cast
        rw [show (n:ℤ)+3-1=n+2 by ring];ring
    have hy : 1+2*y= -((N:ℤ)-1) := by dsimp only [y]; rw [h,hn]; ring
    change 32*z ∣ (if t%2=0 then (1-6*(t:ℤ))*y else (t:ℤ)*(7-6*(t:ℤ))*y^2) + (1+2*y)^t - (1+y*V) at b
    change 32*z ∣ (∑ j ∈ range N, (j:ℤ)^t) - (if t%2=0 then (1-6*(t:ℤ))*(z*m) else (t:ℤ)*(7-6*(t:ℤ))*(z*m)^2) at a
    rw [hy] at b
    by_cases hpar : t%2=0
    · refine ⟨-1,.inr rfl,dvd_of_eq _ _ _ (dvd_sub b (dvd_add g a)) ?_⟩
      rw [(Nat.even_iff.mpr hpar).neg_pow _, if_pos hpar, if_pos hpar]
      dsimp only [V,y]; rw [h]; ring
    · refine ⟨1,.inl rfl,dvd_of_eq _ _ _ (dvd_add b (dvd_add g a)) ?_⟩
      rw [(Nat.odd_iff.mpr (show t%2=1 by omega)).neg_pow _, if_neg hpar, if_neg hpar]
      dsimp only [V,y]; rw [h]; ring

lemma signPower (s : ℤ) (hs : s=1 ∨ s= -1) (b : ℕ) :
    s^b=1 ∨ s^b= -1 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [pow_succ]
    rcases ih with h|h <;> rcases hs with e|e <;> rw [h,e] <;> norm_num

lemma signMatch (z s r x A C y : ℤ) (b : ℕ) (hz : z ∣ y) (hz4 : 4 ∣ z)
    (hs : s=1 ∨ s= -1) (hr : r=1 ∨ r= -1)
    (ha : 32*z ∣ s*x - (1+y*A)) (hc : 32*z ∣ r*x^b - (1+y*C)) :
    32*z ∣ (1+y*A)^b - (1+y*C) := by
  have hp := ha.trans (sub_dvd_pow_sub_pow (s*x) (1+y*A) b)
  rw [mul_pow] at hp
  by_cases e : s^b = r
  · rw [e] at hp
    exact dvd_of_eq _ _ _ (dvd_sub hc hp) (by ring)
  have he : s^b = -r := by rcases signPower s hs b with h|h <;> omega
  rw [he] at hp
  have ht : 4 ∣ 32*z := dvd_mul_of_dvd_right hz4 _
  have q : 4 ∣ (1+y*A)^b-1 := by
    have d : 4 ∣ 1+y*A-1 := by simpa using dvd_mul_of_dvd_left (hz4.trans hz) A
    simpa using d.trans (sub_dvd_pow_sub_pow (1+y*A) 1 b)
  have w := dvd_add (dvd_add (ht.trans hp) (ht.trans hc))
    (dvd_add q (dvd_mul_of_dvd_left (hz4.trans hz) C))
  have no : (4:ℤ) ∣ -2 := dvd_of_eq _ _ _ w (by ring)
  omega

lemma powerThree (b : ℕ) (x : ℤ) :
    x^4 ∣ (1+x)^b - (1+(b:ℤ)*x+↑(b.choose 2)*x^2+↑(b.choose 3)*x^3) := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨(1+x)*r+↑(b.choose 3), ?_⟩
    rw [pow_succ, eq_add_of_sub_eq hr, Nat.choose_succ_succ b 2,
      Nat.choose_succ_succ b 1, Nat.choose_one_right]
    push_cast; ring

lemma oddCancel (u a : ℤ) (hu : Odd u) (k : ℕ) (hd : 2^k ∣ u*a) :
    2^k ∣ a := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    obtain ⟨v,hv⟩ := hu
    have d : 2 ∣ u*a := dvd_trans (dvd_pow_self _ (by omega)) hd
    rw [hv,add_mul,mul_assoc,one_mul] at d
    obtain ⟨t,rfl⟩ : (2:ℤ) ∣ a := by omega
    rw [pow_succ', mul_left_comm] at hd
    rw [pow_succ']
    exact mul_dvd_mul_left 2 (ih _ ((mul_dvd_mul_iff_left (by decide : (2:ℤ) ≠ 0)).mp hd))

lemma normalizedObstruction (a b c n i m N : ℕ) (u : ℤ)
    (ha : 6 ≤ a) (hc : a ≤ c) (hN : N=2^(i+3)*m) (ho : Odd u)
    (hu : ((u=(m:ℤ) ∧ (n=N+1 ∨ (n=N+2 ∧ i+7 ≤ a))) ∨
      (u= -(m:ℤ) ∧ (N=n+2 ∨ (N=n+3 ∧ i+7 ≤ a)))))
    (he : (∑ j ∈ Icc 1 n, j^a)^b = ∑ j ∈ Icc 1 n, j^c) :
    let y := (2:ℤ)^(i+2)*u
    let A := (if a%2=0 then 1-4*(a:ℤ)+2*(a:ℤ)*((a:ℤ)-1)*y
      else 2*(a:ℤ)+(a:ℤ)*(5-4*(a:ℤ))*y)
    let C := (if c%2=0 then 1-4*(c:ℤ)+2*(c:ℤ)*((c:ℤ)-1)*y
      else 2*(c:ℤ)+(c:ℤ)*(5-4*(c:ℤ))*y)
    (32:ℤ) ∣ (b:ℤ)*A+↑(b.choose 2)*y*A^2+↑(b.choose 3)*y^2*A^3-C := by
  intro y A C
  let z := (2:ℤ)^(i+2)
  have hz : 4 ∣ z := ⟨2^i,by dsimp [z];ring⟩
  obtain ⟨s,hs,hh⟩ := signedEnd a i m n N u ha hN hu
  obtain ⟨r,hr,hk⟩ := signedEnd c i m n N u (by omega) hN (by omega)
  rw [← he, Nat.cast_pow] at hk
  have hp := signMatch z s r _ A C y b (dvd_mul_right _ u) hz hs hr hh hk
  have hd : 32*z ∣ (y*A)^4 :=
    ⟨2*((2:ℤ)^i)^3*u^4*A^4,by dsimp [z,y];ring⟩
  have hm := dvd_sub hp (hd.trans (powerThree b (y*A)))
  let F := (b:ℤ)*A+↑(b.choose 2)*y*A^2+↑(b.choose 3)*y^2*A^3-C
  have hf : z*32 ∣ z*(u*F) := by
    rw [mul_comm z 32]
    apply dvd_of_eq _ _ _ hm
    dsimp only [F,z,y]; ring
  have hn : z≠0 := by dsimp [z]; positivity
  exact oddCancel u F ho 5 ((mul_dvd_mul_iff_left hn).mp hf)

lemma reduceV (t r : ℕ) (x y : ℤ)
    (ht : (t:ℤ) ≡ (r:ℤ) [ZMOD 32]) (hy : x ≡ y [ZMOD 32]) :
    (if t%2=0 then 1-4*(t:ℤ)+2*(t:ℤ)*((t:ℤ)-1)*x
      else 2*(t:ℤ)+(t:ℤ)*(5-4*(t:ℤ))*x) ≡
      (if r%2=0 then 1-4*(r:ℤ)+2*(r:ℤ)*((r:ℤ)-1)*y
      else 2*(r:ℤ)+(r:ℤ)*(5-4*(r:ℤ))*y) [ZMOD 32] := by
  have hp : t%2=r%2 := by
    have := ht.of_dvd (by decide : (2:ℤ) ∣ 32)
    unfold Int.ModEq at this; omega
  rw [hp]
  split_ifs <;> gcongr

set_option maxHeartbeats 60000000 in
set_option maxRecDepth 8192 in
lemma residueTable : (List.range 17).all (fun b => (List.range 12).all fun e =>
    if (4 ≤ b ∧ 1 ≤ e ∧ (b ≤ 5 ∧ e ≤ 2 ∨ e+5 ≤ b)) then
      (List.range 32).all fun a => (List.range 8).all fun k =>
        let y := 4*(k:ℤ)
        let c := a*b+e
        let A := (if a%2=0 then 1-4*(a:ℤ)+2*(a:ℤ)*((a:ℤ)-1)*y
      else 2*(a:ℤ)+(a:ℤ)*(5-4*(a:ℤ))*y)
        let C := (if c%2=0 then 1-4*(c:ℤ)+2*(c:ℤ)*((c:ℤ)-1)*y
      else 2*(c:ℤ)+(c:ℤ)*(5-4*(c:ℤ))*y)
        decide ((32:ℤ) ∣ (b:ℤ)*A+↑(b.choose 2)*y*A^2+↑(b.choose 3)*y^2*A^3-C →
          ((b=10 ∧ ((e=1 ∧ a%8=6) ∨ (e=5 ∧ a%8=0))) ∨
      (b=14 ∧ (e=3 ∨ e=7) ∧ a%2=0) ∨ (b=15 ∧ e=8 ∧ a%2=1)))
    else true) = true := by decide +kernel

lemma indexCut (a b e : ℕ) (hb : b ≤ 16) (he : (4 ≤ b ∧ 1 ≤ e ∧ (b ≤ 5 ∧ e ≤ 2 ∨ e+5 ≤ b)))
    (y : ℤ) (hy : 4 ∣ y) (hf :
    let c := a*b+e
    let A := (if a%2=0 then 1-4*(a:ℤ)+2*(a:ℤ)*((a:ℤ)-1)*y
      else 2*(a:ℤ)+(a:ℤ)*(5-4*(a:ℤ))*y)
    let C := (if c%2=0 then 1-4*(c:ℤ)+2*(c:ℤ)*((c:ℤ)-1)*y
      else 2*(c:ℤ)+(c:ℤ)*(5-4*(c:ℤ))*y)
    (32:ℤ) ∣ (b:ℤ)*A+↑(b.choose 2)*y*A^2+↑(b.choose 3)*y^2*A^3-C) :
    ((b=10 ∧ ((e=1 ∧ a%8=6) ∨ (e=5 ∧ a%8=0))) ∨
      (b=14 ∧ (e=3 ∨ e=7) ∧ a%2=0) ∨ (b=15 ∧ e=8 ∧ a%2=1)) := by
  let k := (y%32).toNat/4
  have hk : k < 8 := by dsimp [k];omega
  have hx : 4*(k:ℤ) ≡ y [ZMOD 32] := by
    rw [show 4*(k:ℤ)=y%32 by dsimp [k];omega]; exact Int.mod_modEq _ _
  let r := a%32
  have hr : (r:ℤ) ≡ (a:ℤ) [ZMOD 32] := by unfold Int.ModEq; dsimp [r];omega
  have tr := residueTable
  simp only [List.all_eq_true, List.mem_range] at tr
  specialize tr b (by omega) e (by omega)
  rw [if_pos he] at tr
  simp only [List.all_eq_true, List.mem_range,decide_eq_true_eq] at tr
  specialize tr r (by dsimp [r];omega) k hk
  suffices hh : ((b=10 ∧ ((e=1 ∧ r%8=6) ∨ (e=5 ∧ r%8=0))) ∨
      (b=14 ∧ (e=3 ∨ e=7) ∧ r%2=0) ∨ (b=15 ∧ e=8 ∧ r%2=1)) by dsimp [r] at hh;omega
  apply tr
  have hA := reduceV r a _ _ hr hx
  have hC := reduceV (r*b+e) (a*b+e) _ _ (by push_cast;gcongr) hx
  apply Int.modEq_zero_iff_dvd.mp
  apply Int.ModEq.trans _ (Int.modEq_zero_iff_dvd.mpr hf)
  gcongr

lemma splitEight (N : ℕ) (hn : 0 < N) (he : N%8=0) :
    ∃ i m : ℕ, Odd (m:ℤ) ∧ N=2^(i+3)*m := by
  obtain ⟨d,rfl⟩ := Nat.dvd_of_mod_eq_zero he
  obtain ⟨i,m,h,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show d≠0 by omega)
  exact ⟨i,m, by exact_mod_cast h, by ring⟩

lemma nearEight (a b e n : ℕ) (hb : b ≤ 16) (he : (4 ≤ b ∧ 1 ≤ e ∧ (b ≤ 5 ∧ e ≤ 2 ∨ e+5 ≤ b)))
    (hn : 5 ≤ n) (hm : n%4=1 ∨ n%4=2) (ha : 6 ≤ a)
    (hs : (∑ j ∈ Icc 1 n, j^a)^b = ∑ j ∈ Icc 1 n, j^(a*b+e)) :
    ((b=10 ∧ ((e=1 ∧ a%8=6) ∨ (e=5 ∧ a%8=0))) ∨
      (b=14 ∧ (e=3 ∨ e=7) ∧ a%2=0) ∨ (b=15 ∧ e=8 ∧ a%2=1)) ∨
    (2^a ∣ 8*(n-2) ∨ 2^a ∣ 8*(n+3)) := by
  by_cases h : 2^a ∣ 8*(n-2) ∨ 2^a ∣ 8*(n+3)
  · exact .inr h
  left
  have aux (N i m : ℕ) (hN : N=2^(i+3)*m) (hne : ¬2^a ∣ 8*N) : i+7 ≤ a := by
    by_contra! no
    apply hne
    rw [hN,show 8*(2^(i+3)*m)=2^(i+6)*m by ring]
    exact dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  obtain ⟨N,i,m,u,ho,hN,hu⟩ : ∃ (N i m : ℕ) (u : ℤ),
      Odd u ∧ N=2^(i+3)*m ∧
      ((u=(m:ℤ) ∧ (n=N+1 ∨ (n=N+2 ∧ i+7 ≤ a))) ∨
      (u= -(m:ℤ) ∧ (N=n+2 ∨ (N=n+3 ∧ i+7 ≤ a)))) := by
    rcases (show n%8=1 ∨ n%8=2 ∨ n%8=6 ∨ n%8=5 by omega) with ht|ht|ht|ht
    · obtain ⟨i,m,ho,eq⟩ := splitEight (n-1) (by omega) (by omega)
      exact ⟨n-1,i,m,m,ho,eq,.inl ⟨rfl,.inl (by omega)⟩⟩
    · obtain ⟨i,m,ho,eq⟩ := splitEight (n-2) (by omega) (by omega)
      exact ⟨n-2,i,m,m,ho,eq,.inl ⟨rfl,.inr ⟨by omega,aux _ i m eq (fun v => h (.inl v))⟩⟩⟩
    · obtain ⟨i,m,ho,eq⟩ := splitEight (n+2) (by omega) (by omega)
      exact ⟨n+2,i,m,-m,ho.neg,eq,.inr ⟨rfl,.inl rfl⟩⟩
    · obtain ⟨i,m,ho,eq⟩ := splitEight (n+3) (by omega) (by omega)
      exact ⟨n+3,i,m,-m,ho.neg,eq,.inr ⟨rfl,.inr ⟨rfl,aux _ i m eq (fun v => h (.inr v))⟩⟩⟩
  have hc : a ≤ a*b+e := by have := Nat.le_mul_of_pos_right a (show 0<b by omega);omega
  exact indexCut a b e hb he _ ⟨2^i*u,by ring⟩
    (normalizedObstruction a b _ n i m N u ha hc hN ho hu hs)

lemma screenHigh (A B b d n : ℕ) (ha : 2 ≤ A) (hb : 4 ≤ b)
    (hB : b*(A-1)+2 ≤ B) (hd : A*b=B+d)
    (he : (∑ i ∈ Icc 1 n, i^(A-1))^b = ∑ i ∈ Icc 1 n, i^(B-1)) :
    let X := 2*n+1
    let Y := 2^d*A^b
    B ≤ X → B*X^d < Y ∧ 5*X^2*Y < (B^2+5*X^2)*B*X^d := by
  intro X Y hx
  have h := (comparison A B b d n ha hb hB hd hx he).1
  let W := (Y:ℚ)/(B*(X:ℚ)^d)
  have heq : W*((B:ℚ)*X^d)=Y := by
    have pb : (0:ℚ)<B := by exact_mod_cast (show 0<B by omega)
    have px : (0:ℚ)<X := by exact_mod_cast (show 0<X by dsimp [X];omega)
    exact div_mul_cancel₀ _ (by positivity)
  have hw : 0 < W-1 ∧ 5*(X:ℚ)^2*(W-1) < B^2 := by
    dsimp only [W,Y,X]
    push_cast
    exact h
  have pos : (0:ℚ)<B*(X:ℚ)^d := by
    exact_mod_cast (show 0<B*X^d by dsimp [X]; have : 0<B := (by omega); positivity)
  have h1 : (B:ℚ)*X^d < Y := by
    linear_combination ((B:ℚ)*X^d)*hw.1 + heq
  have h2 : 5*(X:ℚ)^2*Y < ((B:ℚ)^2+5*X^2)*B*X^d := by
    linear_combination ((B:ℚ)*X^d)*hw.2 - (5*(X:ℚ)^2)*heq
  exact ⟨by exact_mod_cast h1,by exact_mod_cast h2⟩

lemma allSmall (A B b d n a : ℕ) (ha : 2 ≤ A) (he : a+1=A) (_hn : 5 ≤ n)
    (hb : b ≤ 16) (hd : 1 ≤ d) (hd4 : b ≤ 4*d) (hab : A*b=B+d)
    (hbp : 0<B) (hu : 2^a ≤ 8*(n+3)) (hs : B ≤ 2*n+1 → B*(2*n+1)^d < 2^d*A^b) :
    a ≤ 20 := by
  have h : n ≤ A^4 := by
    by_cases h : B ≤ 2*n+1
    · by_contra! hno
      apply (hs h).not_ge
      calc
        _ ≤ 2^d*A^(4*d) := by gcongr;omega
        _ = (2*A^4)^d := by rw [mul_pow,pow_mul]
        _ ≤ (2*n+1)^d := by gcongr;omega
        _ ≤ _ := Nat.le_mul_of_pos_left _ hbp
    · have h1 := Nat.mul_le_mul_left A hb
      have h2 : 8 ≤ A^3 := by exact le_trans (by decide : 8 ≤ 2^3) (Nat.pow_le_pow_left ha 3)
      have := Nat.mul_le_mul_left A h2
      rw [← pow_succ',show 3+1=4 by decide] at this
      omega
  by_contra! hno
  have growA : 17*A^4 ≤ 2^A :=
    by simpa using (grow (C:=17) (D:=1) (A:=2) (k:=22) (r:=4) (b:=A)
      (by decide) (by omega) (by decide) (by decide))
  rw [← he,pow_succ 2] at growA
  have h4 := Nat.pow_le_pow_left (show 22 ≤ A by omega) 4
  rw [he] at growA
  omega

/- Compute upper brackets by bisection. The bracket inequality itself is
also part of the checked proposition. A failed bisection cannot yield a proof. -/
set_option maxHeartbeats 135000000 in
set_option maxRecDepth 8192 in
lemma finiteRanges : ∃ U : ℕ → ℕ → ℕ → ℕ,
    (List.range 21).all (fun a => (List.range 17).all fun b =>
      (List.range 12).all fun e =>
      if 1 ≤ a ∧ (4 ≤ b ∧ 1 ≤ e ∧ (b ≤ 5 ∧ e ≤ 2 ∨ e+5 ≤ b)) ∧
          (a ≤ 5 ∨ ¬((b=10 ∧ ((e=1 ∧ a%8=6) ∨ (e=5 ∧ a%8=0))) ∨
      (b=14 ∧ (e=3 ∨ e=7) ∧ a%2=0) ∨ (b=15 ∧ e=8 ∧ a%2=1))) then
        let A := a+1
        let B := a*b+e+1
        let d := b-e-1
        let Y := 2^d*A^b
        let z := 2^(max a 5 - 3)
        let r := U a b e
        decide (B ≤ 2*r+1 ∧ Y ≤ B*(2*r+1)^d) &&
        (List.range ((r+3)/z+1)).all fun j => [j*z+2,j*z-3].all fun n =>
          let X := 2*n+1
          if 5 ≤ n ∧ A^b*n^e ≤ (n+A)^b ∧ 2^b*n^e ≤ (n+1)^b ∧
              (B ≤ X → B*X^d < Y ∧ 5*X^2*Y < (B^2+5*X^2)*B*X^d) then
            decide ((∑ i ∈ Icc 1 n, i^a)^b ≠ ∑ i ∈ Icc 1 n, i^(a*b+e))
          else true
      else true) = true := by
  refine ⟨fun a b e =>
    let B := a*b+e+1
    let d := b-e-1
    let Y := 2^d*(a+1)^b
    ((List.range 16).foldl (fun u i =>
      let r := u + 2^(15-i)
      if B ≤ 2*r+1 ∧ Y ≤ B*(2*r+1)^d then u else r) 0)+1,?_⟩
  decide +kernel

set_option maxHeartbeats 3300000 in
theorem lowB (a b e n : ℕ) (ha : 1 ≤ a) (hb : b ≤ 16) (he : (4 ≤ b ∧ 1 ≤ e ∧ (b ≤ 5 ∧ e ≤ 2 ∨ e+5 ≤ b)))
    (hn : 5 ≤ n) (hm : n%4=1 ∨ n%4=2)
    (hs : (∑ j ∈ Icc 1 n, j^a)^b = ∑ j ∈ Icc 1 n, j^(a*b+e)) :
    6 ≤ a ∧ ((b=10 ∧ ((e=1 ∧ a%8=6) ∨ (e=5 ∧ a%8=0))) ∨
      (b=14 ∧ (e=3 ∨ e=7) ∧ a%2=0) ∨ (b=15 ∧ e=8 ∧ a%2=1)) := by
  by_contra hno
  have hnR : a ≤ 5 ∨ ¬((b=10 ∧ ((e=1 ∧ a%8=6) ∨ (e=5 ∧ a%8=0))) ∨
      (b=14 ∧ (e=3 ∨ e=7) ∧ a%2=0) ∨ (b=15 ∧ e=8 ∧ a%2=1)) := by
    by_cases h : a ≤ 5
    · exact .inl h
    · exact .inr (fun r => hno ⟨by omega,r⟩)
  clear hno
  let z := 2^(max a 5 - 3)
  have hz : z ∣ n-2 ∨ z ∣ n+3 := by
    by_cases h : a ≤ 5
    · clear hnR he
      have h4 : z=4 := by dsimp [z];rw [max_eq_right h];decide
      rw [h4];omega
    have hnR' := hnR.resolve_left h
    clear hnR
    have hu : 8*z=2^a := by
      dsimp [z]; rw [max_eq_left (by omega), mul_comm,show 8=2^3 by decide,
        ← pow_add,Nat.sub_add_cancel (by omega)]
    rcases nearEight a b e n hb he hn hm (by omega) hs with v|v|v
    · exact False.elim (hnR' v)
    · rw [← hu] at v
      exact .inl ((mul_dvd_mul_iff_left (by decide : (8:ℕ) ≠ 0)).mp v)
    · rw [← hu] at v
      exact .inr ((mul_dvd_mul_iff_left (by decide : (8:ℕ) ≠ 0)).mp v)
  have H := And.intro ha (And.intro he hnR)
  clear hnR
  have hup : 2^a ≤ 8*(n+3) := by
    have ht : 2^a ≤ 8*z := by
      dsimp [z]; rw [mul_comm,show 8=2^3 by decide, ← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    have h : z ≤ n+3 := by
      rcases hz with h|h
      · have := Nat.le_of_dvd (show 0<n-2 by omega) h;omega
      · exact Nat.le_of_dvd (by omega) h
    omega
  let A := a+1
  let B := a*b+e+1
  let d := b-e-1
  have hd : A*b=B+d := by dsimp [A,B,d];rw [Nat.succ_mul];omega
  have hp : b*(A-1)+2 ≤ B := by dsimp [A,B]; rw [mul_comm b];omega
  have hh : (∑ i ∈ Icc 1 n, i^(A-1))^b = ∑ i ∈ Icc 1 n, i^(B-1) := hs
  have ha2 : 2 ≤ A := by dsimp [A];omega
  have hb4 : 4 ≤ b := by omega
  have h := screenHigh A B b d n ha2 hb4 hp hd hh
  have hu := allSmall A B b d n a ha2 rfl hn hb (by dsimp [d];omega)
    (by dsimp [d];omega) hd (by omega) hup (fun v => (h v).1)
  obtain ⟨U,check⟩ := finiteRanges
  simp only [List.all_eq_true,List.mem_range] at check
  specialize check a (by omega) b (by omega) e (by omega)
  rw [if_pos H] at check
  simp only [Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true,List.mem_range] at check
  obtain ⟨⟨hl,hr⟩,tab⟩ := check
  let r := U a b e
  have hrn : n < r := by
    by_contra! hnr
    have hx : B ≤ 2*n+1 := hl.trans (by change 2*r+1 ≤ 2*n+1;omega)
    apply (h hx).1.not_ge
    apply le_trans hr
    change B*(2*r+1)^d ≤ B*(2*n+1)^d
    gcongr
  obtain ⟨j,hj,hij⟩ : ∃ j : ℕ, j*z ≤ r+3 ∧ n ∈ [j*z+2,j*z-3] := by
    rcases hz with ⟨j,hj⟩|⟨j,hj⟩ <;> rw [mul_comm] at hj <;>
      exact ⟨j,by omega,by simp only [List.mem_cons,List.not_mem_nil];omega⟩
  have jp : j < (r+3)/z+1 :=
    Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le (by dsimp [z];positivity)).mpr hj)
  specialize tab j jp n hij
  obtain ⟨s,t⟩ := sizeBounds A B b e n ha2 hn rfl hh
  rw [if_pos ⟨hn,s,t,h⟩,decide_eq_true_eq] at tab
  exact tab hs

end CenteredSum

namespace CenteredSum

open Finset EarlyPower

/-! A second local obstruction at three. It is important to retain
the valuation of the exponent in the Taylor remainder. -/

lemma shift3 (x p : ℤ) (hp : 3 ∣ p) (t r : ℕ) (ht : 0 < t) (hd : 3^r ∣ t) :
    3^r*p^2 ∣ (x+p)^t - x^t - (t:ℤ)*p*x^(t-1) := by
  induction r generalizing t with
  | zero =>
    rw [pow_zero,one_mul]
    exact dvd_of_eq _ _ _ (sq_dvd_add_pow_sub_sub p x t) (by ring)
  | succ r ih =>
    rw [pow_succ'] at hd
    obtain ⟨m,hm⟩ : (3:ℕ) ∣ t := dvd_trans (dvd_mul_right _ _) hd
    rw [hm] at hd
    have hu := (mul_dvd_mul_iff_left (by decide : (3:ℕ) ≠ 0)).mp hd
    have hm0 : 0 < m := by omega
    obtain ⟨v,hv⟩ := ih m hm0 hu
    obtain ⟨q,hq⟩ := hu
    let B := x^m
    let D := (x+p)^m - B
    have deq : D=3^r*p*(p*v+q*x^(m-1)) := by
      dsimp [D,B]
      rw [eq_add_of_sub_eq hv]
      have hq' : (m:ℤ) = 3^r*q := by exact_mod_cast hq
      rw [hq']; ring
    let E := p*v+q*x^(m-1)
    have h3 : 3 ∣ 3*B+D := by
      rw [deq]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hp _) _)
    obtain ⟨w,hw⟩ := h3
    have xid : x^(3*m-1)=x^(m-1)*B^2 := by
      dsimp only [B]; rw [← pow_mul,← pow_add]; congr 1;omega
    refine ⟨B^2*v+3^r*E^2*w,?_⟩
    rw [hm, mul_comm 3 m, pow_mul,pow_mul,mul_comm m 3,xid]
    push_cast
    change ((x+p)^m)^3-B^3-3*m*p*(x^(m-1)*B^2) = _
    have a1 : (x+p)^m = B+D := by dsimp [D];ring
    have a2 : D - (m:ℤ)*p*x^(m-1)=3^r*p^2*v := hv
    have a3 : D=3^r*p*E := deq
    rw [a1]
    calc
      _ = 3*B^2*(D-(m:ℤ)*p*x^(m-1))+D^2*(3*B+D) := by ring
      _ = _ := by rw [a2,hw,a3]; ring

lemma threeBase (t m : ℕ) (ht : 0 < t) (he : Even t) :
    (3:ℤ) ∣ (∑ j ∈ range (3*m), (j:ℤ)^t) + m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : (3:ℤ) ∣ (∑ j ∈ range 3, (((3*m+j:ℕ):ℤ)^t)) -
        (∑ j ∈ range 3, (j:ℤ)^t) := by
      rw [← sum_sub_distrib]
      apply Finset.dvd_sum
      intro j _
      push_cast
      rw [add_comm]
      exact dvd_trans (dvd_mul_right _ _) (shift_dvd _ _ t)
    have h2 : (3:ℤ) ∣ (2:ℤ)^t - 1 := by
      have h := (show (3:ℤ) ∣ 2-(-1) by decide).trans (sub_dvd_pow_sub_pow 2 (-1) t)
      simpa only [he.neg_pow,one_pow] using h
    rw [Nat.mul_succ,sum_range_add]
    apply dvd_of_eq _ _ _ (dvd_add (dvd_add ih step) (dvd_add h2 (dvd_refl (3:ℤ))))
    simp only [sum_range_succ _ 2, sum_range_succ _ 1, sum_range_succ _ 0,
      sum_range_zero, Nat.cast_zero, Nat.cast_one,one_pow, zero_pow ht.ne']
    push_cast; ring

lemma tripleShift (p x : ℤ) (hp : 3 ∣ p) (t : ℕ) :
    3*p ∣ (x+p)^t+(x+(p+p))^t-2*x^t := by
  have ha : 3*p ∣ p^2 := by rw [pow_two];exact mul_dvd_mul_right hp _
  have hb : 3*p ∣ (p+p)^2 := by
    rw [← two_mul, mul_pow]
    exact dvd_mul_of_dvd_right ha _
  have l := ha.trans (sq_dvd_add_pow_sub_sub p x t)
  have r := hb.trans (sq_dvd_add_pow_sub_sub (p+p) x t)
  exact dvd_of_eq _ _ _ (dvd_add (dvd_add l r)
    (dvd_mul_right (3*p) ((t:ℤ)*x^(t-1)))) (by ring)

lemma threeEven (t m i : ℕ) (ht : 0 < t) (he : Even t) :
    3*(3:ℤ)^i ∣ (∑ j ∈ range (3*3^i*m), (j:ℤ)^t) + (3:ℤ)^i*m := by
  induction i with
  | zero => simpa using threeBase t m ht he
  | succ i ih =>
    let K := 3*3^i*m
    have d : 3*(3:ℤ)^(i+1) ∣ ∑ j ∈ range K,
        ((((K+j:ℕ):ℤ)^t)+(((K+K+j:ℕ):ℤ)^t)-2*(j:ℤ)^t) := by
      apply Finset.dvd_sum; intro j _
      have hk : (3:ℤ) ∣ K := ⟨(3:ℤ)^i*m,by dsimp [K];ring⟩
      have hx : 3*(3:ℤ)^(i+1) ∣ 3*(K:ℤ) := ⟨m,by dsimp [K];ring⟩
      apply dvd_of_eq _ _ _ (hx.trans (tripleShift _ (j:ℤ) hk t))
      push_cast
      rw [add_comm (j:ℤ),add_comm (j:ℤ)]
    have l := mul_dvd_mul_left (3:ℤ) ih
    rw [show (3:ℤ)*(3*3^i)=3*3^(i+1) by ring] at l
    rw [show 3*3^(i+1)*m=K+K+K by dsimp [K];ring,
      sum_range_add,sum_range_add]
    rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at d
    exact dvd_of_eq _ _ _ (dvd_add l d) (by dsimp [K];ring)

lemma pair3 (q c r : ℕ) (hc : Odd c) (hd : 3^r ∣ c) (hq : (3:ℤ) ∣ q) :
    3^r * (q : ℤ) ^ 2 ∣ 2 * ∑ k ∈ range (q + 1), (k : ℤ) ^ c
    - c * q * ∑ k ∈ range (q + 1), (k : ℤ) ^ (c - 1) := by
  have e : 2 * ∑ k ∈ range (q + 1), (k : ℤ) ^ c - c * q * ∑ k ∈ range (q + 1), (k : ℤ) ^ (c - 1)
      = ∑ k ∈ range (q + 1), (((q : ℤ) - k) ^ c + (k : ℤ) ^ c - c * q * (k : ℤ) ^ (c - 1)) := by
    rw [two_mul]
    nth_rewrite 1 [← reflect_sum q c]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  rw [e]
  apply Finset.dvd_sum
  intro k _
  have hs := shift3 (-(k : ℤ)) (q:ℤ) hq c r hc.pos hd
  have e1 : (-(k : ℤ)) ^ c = -(k : ℤ) ^ c := hc.neg_pow _
  have e2 : (-(k : ℤ)) ^ (c - 1) = (k : ℤ) ^ (c - 1) := (Nat.Odd.sub_odd hc odd_one).neg_pow _
  rw [e1, e2] at hs
  rw [add_comm (-(k:ℤ)), ← sub_eq_add_neg] at hs
  exact dvd_of_eq _ _ _ hs (by ring)

lemma thirdEvenN (t m i N : ℕ) (ht : 0 < t) (he : Even t) (hN : N=3*3^i*m) :
    let z := (3:ℤ)^i
    3*z ∣ (∑ j ∈ range (N+1), (j:ℤ)^t) + z*m := by
  intro z
  have hn : (N:ℤ)=3*z*m := by rw [hN];dsimp [z]
  have e : 3*z ∣ (N:ℤ)^t := dvd_trans ⟨m,hn⟩ (dvd_pow_self _ ht.ne')
  have h := threeEven t m i ht he
  rw [← hN] at h
  rw [sum_range_succ]
  exact dvd_of_eq _ _ _ (dvd_add h e) (by dsimp only [z];ring)

lemma thirdOddN (t m i r N : ℕ) (ht : 3 ≤ t) (ho : Odd t)
    (hd : 3^r ∣ t) (hN : N=3*3^i*m) :
    let z := (3:ℤ)^i
    9*z^2*3^r ∣ 2*(∑ j ∈ range (N+1), (j:ℤ)^t) + 3*z^2*m^2*t ∧
    9*z^2*3^r ∣ (N:ℤ)^t := by
  intro z
  have hn : (N:ℤ)=3*z*m := by rw [hN];dsimp [z]
  have hn3 : (3:ℤ) ∣ N := ⟨z*m, by rw [hn];ring⟩
  have hm : 9*z^2*3^r ∣ 3^r*(N:ℤ)^2 := ⟨(m:ℤ)^2,by rw [hn];ring⟩
  refine ⟨?_,?_⟩
  · have a := hm.trans (pair3 N t r ho hd hn3)
    obtain ⟨u,hu⟩ := thirdEvenN (t-1) m i N (by omega) (Nat.Odd.sub_odd ho odd_one) hN
    have d : 9*z^2*3^r ∣ (t:ℤ)*N*((∑ j ∈ range (N+1), (j:ℤ)^(t-1))+z*m) := by
      obtain ⟨v,hv⟩ := hd
      have ht' : (t:ℤ)=3^r*v := by exact_mod_cast hv
      change _ + z*m=3*z*u at hu
      rw [hu,ht',hn]
      exact ⟨(v:ℤ)*m*u,by ring⟩
    exact dvd_of_eq _ _ _ (dvd_add a d) (by rw [hn];ring)
  · have h := hm.trans (shift3 0 _ hn3 t r ho.pos hd)
    simpa [zero_pow ho.pos.ne',zero_pow (show t-1≠0 by omega)] using h

lemma thirdAll (t m i : ℕ) :
    (3:ℤ)^i ∣ (∑ j ∈ range (3*3^i*m), (j:ℤ)^t) := by
  induction i with
  | zero => simp
  | succ i ih =>
    let K := 3*3^i*m
    have d : (3:ℤ)^(i+1) ∣ ∑ j ∈ range K,
        ((((K+j:ℕ):ℤ)^t)+(((K+K+j:ℕ):ℤ)^t)-2*(j:ℤ)^t) := by
      apply Finset.dvd_sum; intro j _
      have hk : (3:ℤ) ∣ K := ⟨(3:ℤ)^i*m,by dsimp [K];ring⟩
      have hx : (3:ℤ)^(i+1) ∣ 3*(K:ℤ) := ⟨3*m,by dsimp [K];ring⟩
      apply dvd_of_eq _ _ _ (hx.trans (tripleShift _ (j:ℤ) hk t))
      push_cast
      rw [add_comm (j:ℤ),add_comm (j:ℤ)]
    have l := mul_dvd_mul_left (3:ℤ) ih
    rw [← pow_succ'] at l
    rw [show 3*3^(i+1)*m=K+K+K by dsimp [K];ring,
      sum_range_add,sum_range_add]
    rw [sum_sub_distrib,sum_add_distrib,← Finset.mul_sum] at d
    exact dvd_of_eq _ _ _ (dvd_add l d) (by dsimp [K];ring)

lemma thirdAllEnd (t m i n N : ℕ) (ht : 0 < t)
    (hN : N=3*3^i*m) (hn : N=n ∨ N=n+1) :
    (3:ℤ)^i ∣ (↑(∑ k ∈ Icc 1 n, k^t : ℕ):ℤ) := by
  rw [icc_eq_P _ _ ht]
  have h := thirdAll t m i
  rw [← hN] at h
  rcases hn with rfl|e
  · rw [sum_range_succ]
    apply dvd_add h
    apply dvd_trans _ (dvd_pow_self _ ht.ne')
    exact ⟨3*m, by rw [hN];push_cast;ring⟩
  · rw [e] at h; exact h

lemma thirdOddEnd (c m i r n N : ℕ) (hc : 3 ≤ c) (ho : Odd c)
    (hd : 3^r ∣ c) (hN : N=3*3^i*m) (hn : N=n ∨ N=n+1) :
    let z := (3:ℤ)^i
    9*z^2*3^r ∣ 2*(↑(∑ k ∈ Icc 1 n, k^c : ℕ):ℤ) + 3*z^2*m^2*c := by
  rw [icc_eq_P _ _ ho.pos]
  obtain ⟨h,g⟩ := thirdOddN c m i r N hc ho hd hN
  rcases hn with rfl|e
  · exact h
  · rw [sum_range_succ,e] at h
    rw [e] at g
    exact dvd_of_eq _ _ _ (dvd_sub h (dvd_mul_of_dvd_right g 2)) (by ring)

lemma threeDecomp (N : ℕ) (hn : 0 < N) (hd : 3 ∣ N) :
    ∃ i m : ℕ, ¬3 ∣ m ∧ N=3*3^i*m := by
  obtain ⟨r,rfl⟩ := hd
  obtain ⟨i,m,hu,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show r ≠ 0 by omega) 3 (by decide)
  exact ⟨i,m,hu,by ring⟩

lemma thirdDeep (c m i k n N : ℕ) (hc : 3 ≤ c) (ho : Odd c)
    (hm : ¬3 ∣ m) (hN : N=3*3^i*m) (hn : N=n ∨ N=n+1)
    (hd : 3^(k+1)*((3:ℤ)^i)^2 ∣ 2*(↑(∑ j ∈ Icc 1 n, j^c : ℕ):ℤ)) :
    3^k ∣ c := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (dvd_trans (mul_dvd_mul_right
      (pow_dvd_pow (3:ℤ) (show k+1 ≤ k+1+1 by omega)) _) hd)
    have a := thirdOddEnd c m i k n N hc ho h hN hn
    rw [show (3:ℤ)^(k+1+1)*(3^i)^2=9*(3^i)^2*3^k by ring] at hd
    have d : 3*((3:ℤ)^i)^2*3^(k+1) ∣ 3*((3:ℤ)^i)^2*((m:ℤ)^2*c) := by
      rw [show 3*((3:ℤ)^i)^2*3^(k+1)=9*(3^i)^2*3^k by ring]
      exact dvd_of_eq _ _ _ (dvd_sub a hd) (by ring)
    have g : (3:ℤ)^(k+1) ∣ (m:ℤ)^2*c :=
      (mul_dvd_mul_iff_left (by positivity : 3*((3:ℤ)^i)^2 ≠ 0)).mp d
    have v := Nat.prime_three.coprime_iff_not_dvd.mpr hm
    exact ((v.pow_left (k+1)).pow_right 2).dvd_of_dvd_mul_left (by exact_mod_cast g)

lemma thirdInside (a b c n : ℕ) (ha : 0 < a) (hb : 4 ≤ b) (hc : 3 ≤ c)
    (ho : Odd c) (hn : 5 ≤ n) (h3 : n%3≠1)
    (he : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    3^(b-3) ∣ c := by
  obtain ⟨N,hN,hd⟩ : ∃ N : ℕ, (N=n ∨ N=n+1) ∧ 3 ∣ N := by
    rcases (show n%3=0 ∨ n%3=2 by omega) with h|h
    · exact ⟨n,.inl rfl,by omega⟩
    · exact ⟨n+1,.inr rfl,by omega⟩
  obtain ⟨i,m,hm,hu⟩ := threeDecomp N (by omega) hd
  let S := (∑ k ∈ Icc 1 n, k^a)
  have st : 3 ∣ S := by
    apply Nat.prime_three.dvd_of_dvd_pow (n:=b)
    dsimp only [S]; rw [he]
    have h := thirdOddEnd c m i 0 n N hc ho (by simp) hu hN
    have h1 : (3:ℤ) ∣ 2*(↑(∑ j ∈ Icc 1 n, j^c : ℕ):ℤ) := by
      have h2 := dvd_trans (show (3:ℤ) ∣ 9*(3^i)^2*3^0 by
        exact ⟨3*((3:ℤ)^i)^2, by ring⟩) h
      have d : (3:ℤ) ∣ 3*(3^i)^2*m^2*c := ⟨((3:ℤ)^i)^2*m^2*c, by ring⟩
      exact dvd_of_eq _ _ _ (dvd_sub h2 d) (by ring)
    omega
  apply thirdDeep c m i _ n N hc ho hm hu hN
  rw [← he,Nat.cast_pow]
  apply dvd_mul_of_dvd_right
  have st' : (3:ℤ) ∣ (S:ℤ) := by exact_mod_cast st
  have si := thirdAllEnd a m i n N ha hu hN
  have dz := mul_dvd_mul (pow_dvd_pow_of_dvd st' (b-3+1)) (pow_dvd_pow_of_dvd si 2)
  change _ ∣ (S:ℤ)^(b-3+1)*(S:ℤ)^2 at dz
  rw [← pow_add,show b-3+1+2=b by omega] at dz
  exact dz

lemma thirdSign (n : ℕ) (hn : 5 ≤ n) (h3 : n%3=1) :
    ∃ (N m i : ℕ) (s : ℤ), N=3*3^i*m ∧ ¬3 ∣ m ∧
      ((s=1 ∧ n=N+1) ∨ (s= -1 ∧ N=n+2)) ∧
      ((3:ℤ) ∣ 3^i ∨ ((3:ℤ)^i=1 ∧ s=1 ∧ (3:ℤ) ∣ (m:ℤ)-1)) := by
  by_cases h : n%9=7
  · obtain ⟨i,m,hm,hu⟩ := threeDecomp (n+2) (by omega) (by omega)
    have hi : i ≠ 0 := by
      intro hi
      rw [hi,pow_zero] at hu
      omega
    exact ⟨n+2,m,i,-1,hu,hm,.inr ⟨rfl,rfl⟩,.inl (dvd_pow_self _ hi)⟩
  · obtain ⟨i,m,hm,hu⟩ := threeDecomp (n-1) (by omega) (by omega)
    refine ⟨n-1,m,i,1,hu,hm,.inl ⟨rfl,by omega⟩,?_⟩
    by_cases hi : i=0
    · rw [hi,pow_zero] at hu
      exact .inr ⟨by rw [hi,pow_zero], rfl, by omega⟩
    · exact .inl (dvd_pow_self _ hi)

lemma thirdAwayOdd (t i m r n N : ℕ) (s : ℤ)
    (ht : 3 ≤ t) (ho : Odd t) (hd : 3^r ∣ t) (hN : N=3*3^i*m)
    (hs : ((s=1 ∧ n=N+1) ∨ (s= -1 ∧ N=n+2))) :
    let z := (3:ℤ)^i
    9*z^2*3^r ∣ 2*((↑(∑ k ∈ Icc 1 n, k^t : ℕ):ℤ)-1) -
      3*z*m*t*(2*s-z*m) := by
  intro z
  rw [icc_eq_P t n ho.pos]
  have hq : (N:ℤ)=3*z*m := by rw [hN];dsimp [z]
  have hn3 : (3:ℤ) ∣ N := ⟨z*m, by rw [hq];ring⟩
  have hm : 9*z^2*3^r ∣ 3^r*(N:ℤ)^2 := ⟨(m:ℤ)^2,by rw [hq];ring⟩
  obtain ⟨a,b⟩ := thirdOddN t m i r N ht ho hd hN
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,e⟩
  · have d := hm.trans (shift3 1 _ hn3 t r ho.pos hd)
    simp only [one_pow,mul_one] at d
    rw [P_succ t (N+1),Nat.cast_add,Nat.cast_one,add_comm (N:ℤ)]
    apply dvd_of_eq _ _ _ (dvd_add a (dvd_mul_of_dvd_right d 2))
    rw [hq];dsimp only [z];ring
  · have d := hm.trans (shift3 (-1) _ hn3 t r ho.pos hd)
    rw [ho.neg_pow,(Nat.Odd.sub_odd ho odd_one).neg_pow,
      one_pow,one_pow,mul_one] at d
    have e' : ((n+1:ℕ):ℤ)= -1+N := by rw [e];push_cast;ring
    have split : (∑ k ∈ range (N+1), (k:ℤ)^t) =
        (∑ k ∈ range (n+1), (k:ℤ)^t) + (-1+N:ℤ)^t + (N:ℤ)^t := by
      rw [← e',e,P_succ t (n+2),P_succ t (n+1)]
    apply dvd_of_eq _ _ _
      (dvd_sub a (dvd_mul_of_dvd_right (dvd_add d b) 2))
    rw [split,hq];dsimp only [z];ring

lemma thirdAwayEven (t i m n N : ℕ) (s : ℤ)
    (ht : 0 < t) (he : Even t) (hN : N=3*3^i*m)
    (hs : ((s=1 ∧ n=N+1) ∨ (s= -1 ∧ N=n+2))) :
    let z := (3:ℤ)^i
    3*z ∣ (↑(∑ k ∈ Icc 1 n, k^t : ℕ):ℤ)-s+z*m := by
  intro z
  rw [icc_eq_P t n ht]
  have hq : (N:ℤ)=3*z*m := by rw [hN];dsimp [z]
  have hn3 : 3*z ∣ (N:ℤ) := ⟨m,hq⟩
  have a := thirdEvenN t m i N ht he hN
  rcases hs with ⟨rfl,rfl⟩|⟨rfl,e⟩
  · have d := hn3.trans (shift_dvd _ 1 t)
    rw [one_pow] at d
    rw [P_succ t (N+1),Nat.cast_add,Nat.cast_one,add_comm (N:ℤ)]
    exact dvd_of_eq _ _ _ (dvd_add a d) (by dsimp only [z];ring)
  · have d := hn3.trans (shift_dvd _ (-1) t)
    rw [he.neg_pow,one_pow] at d
    have e' : ((n+1:ℕ):ℤ)= -1+N := by rw [e];push_cast;ring
    have split : (∑ k ∈ range (N+1), (k:ℤ)^t) =
        (∑ k ∈ range (n+1), (k:ℤ)^t) + (-1+N:ℤ)^t + (N:ℤ)^t := by
      rw [← e',e,P_succ t (n+2),P_succ t (n+1)]
    have b := hn3.trans (dvd_pow_self _ ht.ne')
    exact dvd_of_eq _ _ _ (dvd_sub a (dvd_add d b)) (by rw [split];dsimp only [z];ring)

lemma cancelTwo3 (v : ℤ) (i : ℕ) (h : 3*(3:ℤ)^i ∣ 2*v) :
    3*(3:ℤ)^i ∣ v := by
  obtain ⟨u,hu⟩ := h
  have ho : Odd (3*(3:ℤ)^i) := Odd.mul (by decide) (Odd.pow (by decide))
  have he : Even u := by
    rcases Int.even_or_odd u with he|ho'
    · exact he
    · have hno := ho.mul ho'
      rw [← hu] at hno
      obtain ⟨k,hk⟩ := hno
      omega
  obtain ⟨r,hr⟩ := he
  rw [hr] at hu
  exact ⟨r,by linarith⟩

lemma thirdAwayBase (t i m n N : ℕ) (s : ℤ)
    (ho : Odd t) (hN : N=3*3^i*m)
    (hs : ((s=1 ∧ n=N+1) ∨ (s= -1 ∧ N=n+2))) :
    let z := (3:ℤ)^i
    3*z ∣ (↑(∑ k ∈ Icc 1 n, k^t : ℕ):ℤ)-1 := by
  intro z
  apply cancelTwo3
  rcases (show t=1 ∨ 3 ≤ t by have := Nat.odd_iff.mp ho;omega) with rfl|ht
  · rw [mul_sub,← Nat.cast_ofNat (n:=2),← Nat.cast_mul,two_S_one]
    have hn : (N:ℤ)=3*z*m := by rw [hN];dsimp [z]
    rcases hs with ⟨_,e⟩|⟨_,e⟩
    · exact ⟨(m:ℤ)*(n+2), by rw [e];push_cast;rw [hn];dsimp [z];ring⟩
    · have e' : (n:ℤ)+2=3*z*m := by rw [e] at hn;push_cast at hn;exact hn
      exact ⟨(m:ℤ)*(n-1),by push_cast;dsimp [z] at *;linear_combination ((n:ℤ)-1)*e'⟩
  · have h := thirdAwayOdd t i m 0 n N s ht ho (by simp) hN hs
    have v : 3*z ∣ 9*z^2*3^0 := ⟨3*z,by ring⟩
    have g : 3*z ∣ 3*z*m*t*(2*s-z*m) := ⟨(m:ℤ)*t*(2*s-z*m),by ring⟩
    exact dvd_of_eq _ _ _ (dvd_add (v.trans h) g) (by dsimp only [z];ring)

lemma cancel3Power (x u : ℤ) (i : ℕ) (hu : ¬3 ∣ u)
    (h : 3^i ∣ x*u) : 3^i ∣ x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    have d : 3 ∣ x*u := dvd_trans (dvd_pow_self _ (by omega)) h
    obtain ⟨v,hv⟩ := (Int.prime_three.dvd_or_dvd d).resolve_right hu
    rw [pow_succ',hv,mul_assoc] at h
    rw [pow_succ',hv]
    exact mul_dvd_mul_left _ (ih _ ((mul_dvd_mul_iff_left (by decide : (3:ℤ) ≠ 0)).mp h))

lemma thirdUnit (m i : ℕ) (s : ℤ) (hm : ¬3 ∣ m) (hs : s=1 ∨ s= -1)
    (h3 : (3:ℤ) ∣ 3^i ∨ ((3:ℤ)^i=1 ∧ s=1 ∧ (3:ℤ) ∣ (m:ℤ)-1)) :
    ¬(3:ℤ) ∣ (m:ℤ)*(2*s-3^i*m) := by
  intro h
  rcases Int.prime_three.dvd_or_dvd h with h|h
  · omega
  · rcases h3 with h3|⟨h3,_,_⟩
    · have h4 := dvd_mul_of_dvd_left h3 (m:ℤ)
      omega
    · rw [h3] at h
      omega

lemma ordinaryPower (x M : ℤ) (b : ℕ) (h : M ∣ x-1) :
    M^2 ∣ x^b - 1 - b*(x-1) := by
  have a := (pow_dvd_pow_of_dvd h 2).trans (sq_dvd_add_pow_sub_sub (x-1) 1 b)
  rw [show 1+(x-1)=x by ring,one_pow,one_pow] at a
  exact dvd_of_eq _ _ _ a (by ring)

lemma thirdAwayGap (a b e n : ℕ) (ha : 3 ≤ a) (hoa : Odd a)
    (hc : 3 ≤ a*b+e) (hoc : Odd (a*b+e)) (hn : 5 ≤ n) (hn3 : n%3=1)
    (he : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^(a*b+e)) :
    ∃ i m : ℕ, ¬3 ∣ m ∧ (n-1=3^(i+1)*m ∨ n+2=3^(i+1)*m) ∧ 3^(i+1) ∣ e := by
  obtain ⟨N,m,i,s,hN,hm,hs,hh⟩ := thirdSign n hn hn3
  have hs' : s=1 ∨ s= -1 := by omega
  have hu := thirdUnit m i s hm hs' hh
  let z := (3:ℤ)^i
  let S := (↑(∑ k ∈ Icc 1 n, k^a : ℕ):ℤ)
  have f := thirdAwayBase a i m n N s hoa hN hs
  have r := ordinaryPower S (3*z) b f
  have u := thirdAwayOdd a i m 0 n N s ha hoa (by simp) hN hs
  have v := thirdAwayOdd (a*b+e) i m 0 n N s hc hoc (by simp) hN hs
  rw [← he,Nat.cast_pow] at v
  simp only [pow_zero,mul_one] at u v
  rw [show (3*z)^2=9*((3:ℤ)^i)^2 by dsimp [z];ring] at r
  have d : 3*z*(3*z) ∣ 3*z*((e:ℤ)*((m:ℤ)*(2*s-z*m))) := by
    rw [show 3*z*(3*z)=9*((3:ℤ)^i)^2 by dsimp [z];ring]
    apply dvd_of_eq _ _ _
      (dvd_sub (dvd_add (dvd_mul_of_dvd_right r 2) (dvd_mul_of_dvd_right u (b:ℤ))) v)
    dsimp only [S,z];push_cast;ring
  have w := (mul_dvd_mul_iff_left (show 3*z≠0 by dsimp [z];positivity)).mp d
  rw [show 3*z=(3:ℤ)^(i+1) by dsimp [z];ring] at w
  refine ⟨i,m,hm,?_,by exact_mod_cast cancel3Power e _ (i+1) hu w⟩
  have h : N=3^(i+1)*m := by rw [hN]; ring
  omega

lemma thirdAwayParity (a b c n : ℕ) (ha : 0 < a) (hea : Even a) (hb : 0 < b)
    (hoc : Odd c) (hn : 5 ≤ n) (hn3 : n%3=1)
    (he : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) : 3 ∣ b := by
  obtain ⟨N,m,i,s,hN,hm,hs,hh⟩ := thirdSign n hn hn3
  have hs' : s=1 ∨ s= -1 := by omega
  let z := (3:ℤ)^i
  let S := (↑(∑ k ∈ Icc 1 n, k^a : ℕ):ℤ)
  have f : 3*z ∣ S-s+z*m := thirdAwayEven a i m n N s ha hea hN hs
  have g : 3*z ∣ S^b-1 := by
    have hu := thirdAwayBase c i m n N s hoc hN hs
    rw [← he,Nat.cast_pow] at hu
    exact hu
  rcases hh with hz|⟨hz,es,h3⟩
  · have d : z ∣ S-s := by
      have u : z ∣ S-s+z*m := dvd_trans (dvd_mul_left _ _) f
      exact dvd_of_eq _ _ _ (dvd_sub u (dvd_mul_right z (m:ℤ))) (by ring)
    have hsq : 3*z ∣ (S-s)^2 := by
      rw [pow_two]
      exact mul_dvd_mul (dvd_trans hz d) d
    have h := hsq.trans (sq_dvd_add_pow_sub_sub (S-s) s b)
    rw [show s+(S-s)=S by ring] at h
    have k : 3*z ∣ s^b-1-z*m*b*s^(b-1) := by
      apply dvd_of_eq _ _ _ (dvd_sub (dvd_sub g h) (dvd_mul_of_dvd_right f ((b:ℤ)*s^(b-1))))
      ring
    have ht : 3 ∣ s^b-1 := by
      have k' := dvd_trans (dvd_mul_right _ _) k
      have xx : (3:ℤ) ∣ z*m*b*s^(b-1) :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hz _) _) _
      exact dvd_of_eq _ _ _ (dvd_add k' xx) (by ring)
    have heq : s^b=1 := by have := signPower s hs' b;omega
    have k' : z*3 ∣ z*((m:ℤ)*b*s^(b-1)) := by
      rw [mul_comm z 3]
      exact dvd_of_eq _ _ _ (dvd_neg.mpr k) (by rw [heq];ring)
    have hh := (mul_dvd_mul_iff_left (by dsimp [z];positivity : z≠0)).mp k'
    rcases Int.prime_three.dvd_or_dvd hh with u|u
    · rcases Int.prime_three.dvd_or_dvd u with v|v <;> omega
    · have hpm := signPower s hs' (b-1)
      omega
  · change z=1 at hz
    rw [hz] at f g
    have st : 3 ∣ S := by omega
    have st' := st.trans (dvd_pow_self _ hb.ne')
    omega

lemma thirdOddZero (a m i n N : ℕ) (ho : Odd a)
    (hN : N=3*3^i*m) (hn : N=n ∨ N=n+1) :
    3*(3:ℤ)^i ∣ (↑(∑ k ∈ Icc 1 n, k^a : ℕ):ℤ) := by
  apply cancelTwo3
  rcases (show a=1 ∨ 3 ≤ a by have := Nat.odd_iff.mp ho;omega) with rfl|ha
  · rw [← Nat.cast_ofNat (n:=2),← Nat.cast_mul,two_S_one]
    have h : 3*(3:ℤ)^i ∣ (N:ℤ) := ⟨m,by rw [hN];push_cast;rfl⟩
    rw [Nat.cast_mul]
    rcases hn with rfl|rfl
    · exact dvd_mul_of_dvd_left h _
    · exact dvd_mul_of_dvd_right h _
  · have h := thirdOddEnd a m i 0 n N ha ho (by simp) hN hn
    have d : 3*(3:ℤ)^i ∣ 9*(3^i)^2*3^0 := ⟨3*(3:ℤ)^i,by ring⟩
    have u : 3*(3:ℤ)^i ∣ 3*(3^i)^2*m^2*a := ⟨(3:ℤ)^i*m^2*a,by ring⟩
    exact dvd_of_eq _ _ _ (dvd_sub (d.trans h) u) (by ring)

lemma thirdEvenEnd (a m i n N : ℕ) (ha : 0 < a) (he : Even a)
    (hN : N=3*3^i*m) (hn : N=n ∨ N=n+1) :
    let z := (3:ℤ)^i
    3*z ∣ (↑(∑ k ∈ Icc 1 n, k^a : ℕ):ℤ) + z*m := by
  intro z
  rw [icc_eq_P a n ha]
  rcases hn with rfl|e
  · exact thirdEvenN a m i N ha he hN
  · have h := threeEven a m i ha he
    rw [← hN,e] at h;exact h

theorem oddToOdd (a b c n : ℕ) (ha : Odd a) (hb : 0 < b) (hc : 0 < c)
    (hn : 5 ≤ n) (he : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    Odd c := by
  rcases Nat.even_or_odd c with ev|od
  · exfalso
    by_cases h3 : n%3=1
    · obtain ⟨N,m,i,s,hN,hm,hs,hh⟩ := thirdSign n hn h3
      have g := thirdAwayEven c i m n N s hc ev hN hs
      have u := thirdAwayBase a i m n N s ha hN hs
      rw [← he,Nat.cast_pow] at g
      have v := u.trans (sub_dvd_pow_sub_pow _ _ b)
      rw [one_pow] at v
      let z := (3:ℤ)^i
      have d : 3*z ∣ 1-s+z*m :=
        dvd_of_eq _ _ _ (dvd_sub g v) (by dsimp only [z];ring)
      rcases (show s=1 ∨ s= -1 by omega) with rfl|rfl
      · have d' : 3*z ∣ (m:ℤ)*z := dvd_of_eq _ _ _ d (by ring)
        have := (mul_dvd_mul_iff_right (by dsimp [z];positivity : z≠0)).mp d'
        omega
      · have hz : (3:ℤ) ∣ z := by rcases hh with h|h;exact h;omega
        have g' := dvd_trans (dvd_mul_right _ _) d
        have := dvd_mul_of_dvd_left hz (m:ℤ)
        omega
    · obtain ⟨N,hN,hd⟩ : ∃ N : ℕ, (N=n ∨ N=n+1) ∧ 3 ∣ N := by
        rcases (show n%3=0 ∨ n%3=2 by omega) with h|h
        · exact ⟨n,.inl rfl,by omega⟩
        · exact ⟨n+1,.inr rfl,by omega⟩
      obtain ⟨i,m,hm,hu⟩ := threeDecomp N (by omega) hd
      have g := thirdEvenEnd c m i n N hc ev hu hN
      have f := thirdOddZero a m i n N ha hu hN
      rw [← he,Nat.cast_pow] at g
      let z := (3:ℤ)^i
      have d : 3*z ∣ (m:ℤ)*z :=
        dvd_of_eq _ _ _ (dvd_sub g (f.trans (dvd_pow_self _ hb.ne'))) (by dsimp only [z];ring)
      have := (mul_dvd_mul_iff_right (by dsimp [z];positivity : z≠0)).mp d
      omega
  · exact od

lemma orderBound (a b c d n : ℕ) (hn : 5 ≤ n) (hd : (a+1)*b=c+1+d)
    (he : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    n^d ≤ (a+1)^b := by
  have sm : (∑ k ∈ Icc 1 n,k^c) ≤ n^(c+1) := by
    calc
      _ ≤ ∑ _k ∈ Icc 1 n,n^c := sum_le_sum fun k hk =>
        Nat.pow_le_pow_left (mem_Icc.mp hk).2 _
      _ = _ := by rw [sum_const,Nat.card_Icc,nsmul_eq_mul,pow_succ',Nat.add_sub_cancel,Nat.cast_id]
  have h := Nat.pow_le_pow_left (S_lower a n) b
  rw [← pow_mul,hd,pow_add,mul_pow,he] at h
  apply le_of_mul_le_mul_left _ (pow_pos (show 0<n by omega) (c+1))
  rw [mul_comm (n^(c+1)) ((a+1)^b)]
  exact h.trans (Nat.mul_le_mul_left _ sm)

lemma slowPower (b A : ℕ) (hb : 17 ≤ b) (ha : b^2 ≤ A) : 2*A^b ≤ 2^A := by
  have h : 2*b^2 ≤ 2^b := by
    simpa using (grow (C:=2) (D:=1) (A:=2) (r:=2) (k:=17) (b:=b)
      (by decide) hb (by decide) (by decide))
  have start : 2*(b^2)^b ≤ 1*2^(b^2) := by
    rw [one_mul,show (2:ℕ)^(b^2)=(2^b)^b by rw [sq b,pow_mul]]
    apply le_trans _ (Nat.pow_le_pow_left h b)
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (le_self_pow₀ (by decide) (by omega))
  have rate : (b^2+1)^b ≤ 2*(b^2)^b := by
    have hu := succ_pow_le (b-1) (b^2)
    rw [Nat.sub_add_cancel (by omega)] at hu
    have hm : 2*b*(b^2+1)^(b-1) ≤ (b^2+1)^b := by
      calc
        _ ≤ (b^2+1)*(b^2+1)^(b-1) := Nat.mul_le_mul_right _ (by nlinarith)
        _ = _ := by rw [← pow_succ',Nat.sub_add_cancel (by omega)]
    linarith
  simpa using (grow (by positivity) ha start rate)

theorem oddBound (a b c d n : ℕ) (ha : 0 < a) (hb : 17 ≤ b) (hn : 5 ≤ n)
    (hc : a*b<c) (hd : (a+1)*b=c+1+d) (ho : Odd d)
    (he : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    2^((a+1)*d) ≤ (a+1)^b ∧ a+1 < b^2 ∧ c < 3^(b-3) := by
  have g : 2^(a+1) ≤ n :=
    oddIndex (a+1) (c+1) b d n (by omega) (by omega) hn hc hd ho he
  have u := orderBound a b c d n hn hd he
  have e : 2^((a+1)*d) ≤ (a+1)^b := by
    rw [pow_mul];exact (Nat.pow_le_pow_left g d).trans u
  have h : a+1 < b^2 := by
    by_contra! hno
    have w := slowPower b (a+1) hb hno
    have t : n ≤ n^d := le_self_pow₀ (by omega) ho.pos.ne'
    omega
  have h3 : 27*b^3 ≤ 3^b := by
    simpa using (grow (C:=27) (D:=1) (A:=3) (r:=3) (k:=17) (b:=b)
      (by decide) hb (by decide) (by decide))
  have hu : b^3 ≤ 3^(b-3) := by
    apply le_of_mul_le_mul_left _ (show 0<27 by decide)
    rwa [show 27*3^(b-3)=3^b by rw [show 27=3^3 by decide,← pow_add];congr 1;omega]
  have h' : (a+1)*b < b^3 := by
    rw [show b^3=b^2*b by ring]
    exact (Nat.mul_lt_mul_of_pos_right h (by omega))
  exact ⟨e,h,by omega⟩

lemma nearPower (M X S T : ℤ) (b : ℕ) (hm : 2 ∣ M) (hx : 2 ∣ X)
    (hs : 2*M ∣ S-(1+X+M*T)) :
    2*M ∣ S^b-((1+X)^b+M*T*b) := by
  have l := hs.trans (sub_dvd_pow_sub_pow _ _ b)
  have h : 2*M ∣ (M*T)^2 := by
    rw [mul_pow,pow_two M]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hm (dvd_refl _)) _
  have g := h.trans (sq_dvd_add_pow_sub_sub (M*T) (1+X) b)
  have q : 2 ∣ (1+X)^(b-1)-1 := by
    have d : 2 ∣ 1+X-1 := by simpa
    simpa using d.trans (sub_dvd_pow_sub_pow _ _ (b-1))
  have p := mul_dvd_mul q (dvd_mul_right M (T*b))
  exact dvd_of_eq _ _ _ (dvd_add (dvd_add l g) p) (by ring)

lemma oddTwoLTE (a r q : ℕ) (ha : 2 ≤ a) (hq : Odd q) :
    ∃ w : ℤ, Odd w ∧ (1+(2:ℤ)^a)^(2^r*q)-1=2^(a+r)*w := by
  induction r with
  | zero =>
    rw [pow_zero,one_mul,add_zero]
    have h := powerNear (M:=(2:ℤ)^a) (S:=1+2^a) (T:=1)
      (dvd_pow_self _ (by omega)) (by simp) q
    obtain ⟨v,hv⟩ := h
    exact ⟨q+2*v, by obtain ⟨u,hu⟩ := hq;exact ⟨u+v,by omega⟩,
      by rw [eq_add_of_sub_eq hv];ring⟩
  | succ r ih =>
    obtain ⟨w,hw,h⟩ := ih
    obtain ⟨v,hv⟩ : (4:ℤ) ∣ 2^(a+r) :=
      by simpa using (pow_dvd_pow (2:ℤ) (show 2 ≤ a+r by omega))
    refine ⟨w*(1+2*v*w), hw.mul ⟨v*w,by ring⟩,?_⟩
    rw [show 2^(r+1)*q=2^r*q*2 by ring,pow_mul,eq_add_of_sub_eq h,
      ← Nat.add_assoc, pow_succ (2:ℤ),hv]
    ring

lemma oddEnd (a b c r q : ℕ) (ha : 2 ≤ a) (hc : a*b<c) (hq : Odd q)
    (hb : b=2^r*q) :
    ∃ w : ℤ, Odd w ∧ (1+(2:ℤ)^a)^b-1-2^c=2^(a+r)*w := by
  have h : r+1 ≤ b := by
    have hp := Nat.lt_two_pow_self (n:=r)
    have hq' := Nat.le_mul_of_pos_right (2^r) hq.pos
    omega
  have ht : a+r+1 ≤ c := by nlinarith
  obtain ⟨v,hv⟩ := pow_dvd_pow (2:ℤ) ht
  obtain ⟨w,hw,hh⟩ := oddTwoLTE a r q ha hq
  refine ⟨w-2*v,?_,?_⟩
  · obtain ⟨u,hu⟩ := hw; exact ⟨u-v,by omega⟩
  · rw [hb,hh,hv,pow_succ (2:ℤ) (a+r)]
    ring

lemma orderOfTwo (a b : ℕ) (u v : ℤ) (hu : Odd u) (hv : Odd v)
    (he : 2^a*u=2^b*v) : a=b := by
  have aux (i j : ℕ) (x y : ℤ) (ho : Odd x) (h : 2^i*x=2^j*y) : j ≤ i := by
    by_contra! hlt
    have d : (2:ℤ)^i*2 ∣ 2^i*x := by
      rw [h,← pow_succ]
      exact dvd_mul_of_dvd_left (pow_dvd_pow _ hlt) _
    have := (mul_dvd_mul_iff_left (by positivity : (2:ℤ)^i ≠ 0)).mp d
    obtain ⟨k,hk⟩ := ho
    omega
  exact le_antisymm (aux _ _ _ _ hv he.symm) (aux _ _ _ _ hu he)

lemma plusTwo (t i m n : ℕ) (ht : 2 ≤ t) (hm : Odd m) (hn : n=2^(i+2)*m+2) :
    let M := (2:ℤ)^(i+1)
    2*M ∣ (↑(∑ k ∈ Icc 1 n, k^t : ℕ):ℤ)-(1+2^t+M*(t+1)) := by
  intro M
  have l := nearOne i m t (2^(i+2)*m+1) hm ht (.inl rfl)
  have g : 2*M ∣ (n:ℤ)^t-2^t := by
    apply dvd_trans _ (sub_dvd_pow_sub_pow _ _ _)
    exact ⟨m,by rw [hn];dsimp [M];ring⟩
  rw [hn] at g ⊢
  rw [S_succ _ (2^(i+2)*m+1),Nat.cast_add,Nat.cast_pow]
  exact dvd_of_eq _ _ _ (dvd_add l g) (by dsimp only [M];ring)

theorem exactOddIndex (a b c d n : ℕ) (ha : 2 ≤ a) (hb : 1 ≤ b) (hn : 5 ≤ n)
    (hc : a*b<c) (hd : (a+1)*b=c+1+d) (ho : Odd d) (hm : n%4=1 ∨ n%4=2)
    (he : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    ∃ r q m : ℕ, Odd q ∧ Odd m ∧ b=2^r*q ∧ n=2^(a+r+1)*m+2 := by
  have hc' : 2 ≤ c := by nlinarith
  have gap : ((a:ℤ)+1)*b=c+1+d := by exact_mod_cast hd
  rcases hm with hm|hm
  · obtain ⟨i,m,hu,rfl⟩ := decomp n hn hm
    have h := nearOne i m a _ hu ha (.inl rfl)
    have g := nearOne i m c _ hu hc' (.inl rfl)
    have p := powerNear (dvd_pow_self _ (by omega)) h b
    rw [← Nat.cast_pow, he] at p
    let M := (2:ℤ)^(i+1)
    have v : 2*M ∣ (d:ℤ)*M := by
      apply dvd_of_eq _ _ _ (dvd_sub g p)
      rw [gap];dsimp [M];ring
    have e := (mul_dvd_mul_iff_right (by dsimp [M];positivity : M≠0)).mp v
    obtain ⟨u,ht⟩ := ho;omega
  · obtain ⟨i,m,hmu,hf⟩ := decomp (n-1) (by omega) (by omega)
    have hn' : n=2^(i+2)*m+2 := by omega
    obtain ⟨r,q,hq,eq⟩ := Nat.exists_eq_two_pow_mul_odd (show b≠0 by omega)
    let M := (2:ℤ)^(i+1)
    have l := plusTwo a i m n ha hmu hn'
    have g := plusTwo c i m n hc' hmu hn'
    have p := nearPower M (2^a) _ ((a:ℤ)+1) b
      (dvd_pow_self _ (by omega)) (dvd_pow_self _ (by omega)) l
    rw [← Nat.cast_pow, he] at p
    obtain ⟨w,hw,ew⟩ := oddEnd a b c r q ha hc hq eq
    have v : 2*M ∣ 2^(a+r)*w + M*d := by
      apply dvd_of_eq _ _ _ (dvd_sub g p)
      rw [← ew];dsimp [M]
      linear_combination (2:ℤ)^(i+1)*gap
    obtain ⟨u,eu⟩ := v
    have hodd : Odd (2*u-(d:ℤ)) := by
      obtain ⟨s,es⟩ := ho;exact ⟨u-s-1,by omega⟩
    have h : a+r=i+1 := orderOfTwo _ _ w _ hw hodd
      (show 2^(a+r)*w=M*(2*u-(d:ℤ)) by linarith)
    exact ⟨r,q,m,hq,hmu,eq,by rw [h];exact hn'⟩

lemma thirdMiddle (t n m i : ℕ) (ht : 0 < t) (he : Even t)
    (hN : 2*n+1=3*3^i*m) :
    let z := (3:ℤ)^i
    3*z ∣ (↑(∑ k ∈ Icc 1 n, k^t : ℕ):ℤ)-z*m := by
  intro z
  let N := 2*n+1
  have hn : 3*z ∣ (N:ℤ) := ⟨m,by dsimp only [N];rw [hN];dsimp [z]⟩
  have ref : (∑ k ∈ range n, (↑(n+1+k:ℕ):ℤ)^t) =
      ∑ k ∈ range (n+1), ((N:ℤ)-k)^t - (N:ℤ)^t := by
    rw [Finset.sum_range_succ' (fun k : ℕ => ((N:ℤ)-k)^t) n]
    simp only [Nat.cast_zero,sub_zero,add_sub_cancel_right]
    rw [← Finset.sum_range_reflect (fun k => ((N:ℤ)-↑(k+1:ℕ))^t) n]
    apply sum_congr rfl
    intro k hk
    have hu := mem_range.mp hk
    congr 1
    dsimp [N]
    omega
  have d : 3*z ∣ (∑ k ∈ range (n+1), ((N:ℤ)-k)^t) - (∑ k ∈ range (n+1), (k:ℤ)^t) := by
    rw [← sum_sub_distrib];apply Finset.dvd_sum
    intro k _
    have h := hn.trans (shift_dvd _ (-(k:ℤ)) t)
    rw [he.neg_pow,add_comm,← sub_eq_add_neg] at h; exact h
  have u := threeEven t m i ht he
  rw [← hN,show 2*n+1=n+1+n by omega,sum_range_add,ref] at u
  rw [icc_eq_P t n ht]
  apply cancelTwo3
  have f : 3*z ∣ 3*z*m := dvd_mul_right _ _
  apply dvd_of_eq _ _ _ (dvd_sub (dvd_add (dvd_sub u d) (hn.trans (dvd_pow_self _ ht.ne'))) f)
  dsimp only [N,z];ring

lemma noDouble3 (X Y z u : ℤ) (b : ℕ) (hb : 2 ≤ b) (hu : ¬3 ∣ u)
    (hz : z≠0) (hx : 3*z ∣ X-z*u) (hy : 3*z ∣ Y-z*u)
    (h : X^b=Y) : ¬3 ∣ z := by
  intro hz3
  have xl : z ∣ X := by
    have d := dvd_trans (dvd_mul_left _ _) hx
    exact dvd_of_eq _ _ _ (dvd_add d (dvd_mul_right z u)) (by ring)
  have f : 3*z ∣ Y := by
    rw [← h]
    apply dvd_trans _ (pow_dvd_pow _ hb)
    rw [pow_two]
    exact mul_dvd_mul (hz3.trans xl) xl
  have g : z*3 ∣ z*u := by
    rw [mul_comm];exact dvd_of_eq _ _ _ (dvd_sub f hy) (by ring)
  exact hu ((mul_dvd_mul_iff_left hz).mp g)

lemma evenNotNine (a b c n : ℕ) (ha : 0 < a) (hc : 0 < c) (hb : 2 ≤ b) (hn : 5 ≤ n)
    (ea : Even a) (ec : Even c) (h : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    n%9≠0 ∧ n%9≠4 ∧ n%9≠8 := by
  let X := (↑(∑ k ∈ Icc 1 n, k^a : ℕ):ℤ)
  let Y := (↑(∑ k ∈ Icc 1 n, k^c : ℕ):ℤ)
  have he : X^b=Y := by dsimp [X,Y];exact_mod_cast h
  have aux (N : ℕ) (hu : N=n ∨ N=n+1 ∨ N=2*n+1) : ¬9 ∣ N := by
    intro hd
    obtain ⟨i,m,hm,hN⟩ := threeDecomp N (by omega) (by omega)
    have hz : (3:ℤ) ∣ 3^i := by
      apply dvd_pow_self
      intro hi
      rw [hi,pow_zero] at hN;omega
    rcases (show (N=n ∨ N=n+1) ∨ N=2*n+1 by omega) with hh|rfl
    · have l := thirdEvenEnd a m i n N ha ea hN hh
      have r := thirdEvenEnd c m i n N hc ec hN hh
      exact noDouble3 X Y _ (-(m:ℤ)) b hb (by omega) (by positivity)
        (by simpa only [mul_neg,sub_neg_eq_add] using l)
        (by simpa only [mul_neg,sub_neg_eq_add] using r) he hz
    · exact noDouble3 X Y _ m b hb (by omega) (by positivity)
        (thirdMiddle a n m i ha ea hN) (thirdMiddle c n m i hc ec hN) he hz
  have h1 := aux n (.inl rfl)
  have h2 := aux (n+1) (.inr (.inl rfl))
  have h3 := aux (2*n+1) (.inr (.inr rfl))
  omega

lemma thirdEvenRate (a b c n : ℕ) (ha : 0 < a) (hc : 0 < c) (hb : 2 ≤ b) (hn : 5 ≤ n)
    (ea : Even a) (ec : Even c) (hn3 : n%3=1)
    (h : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^c) :
    b%3=1 := by
  have hn9 := evenNotNine a b c n ha hc hb hn ea ec h
  obtain ⟨N,m,i,s,hN,hm,hs,hh⟩ := thirdSign n hn hn3
  have hs' : s=1 ∨ s= -1 := by omega
  let z := (3:ℤ)^i
  let X := (↑(∑ k ∈ Icc 1 n, k^a : ℕ):ℤ)
  have hz : 3 ∣ z := by
    rcases hh with hh|⟨hh,e,hm'⟩
    · exact hh
    · have hi : (3:ℕ)^i=1 := by exact_mod_cast hh
      rw [hi] at hN
      omega
  have f : 3*z ∣ X-(s+z*(-m:ℤ)) := by
    simpa only [mul_neg,← sub_eq_add_neg,sub_sub_eq_add_sub,sub_add_eq_add_sub] using
      thirdAwayEven a i m n N s ha ea hN hs
  have g : 3*z ∣ X^b-s+z*m := by
    have hu := thirdAwayEven c i m n N s hc ec hN hs
    rw [← h,Nat.cast_pow] at hu;exact hu
  have d : 3*z ∣ X^b-(s-z*m)^b := by
    rw [mul_neg,← sub_eq_add_neg] at f
    exact f.trans (sub_dvd_pow_sub_pow _ _ _)
  have hsq : 3*z ∣ (-(z*(m:ℤ)))^2 := by
    rw [neg_sq,mul_pow,pow_two z]
    exact dvd_mul_of_dvd_left (mul_dvd_mul hz (dvd_refl _)) _
  have u := hsq.trans (sq_dvd_add_pow_sub_sub (-(z*(m:ℤ))) s b)
  rw [← sub_eq_add_neg] at u
  have k : 3*z ∣ s^b-s+z*m*(1-b*s^(b-1)) := by
    exact dvd_of_eq _ _ _ (dvd_sub (dvd_sub g d) u) (by ring)
  have k1 : s^b=s := by
    have h1 := dvd_trans (dvd_mul_right _ _) k
    have h2 := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hz (m:ℤ)) (1-b*s^(b-1))
    have h3 := signPower s hs' b
    omega
  have k2 : s^(b-1)=1 := by
    apply mul_right_cancel₀ (show s≠0 by omega)
    rw [← pow_succ,Nat.sub_add_cancel (by omega),k1,one_mul]
  have z3 : z*3 ∣ z*((m:ℤ)*(1-b)) := by
    rw [mul_comm];exact dvd_of_eq _ _ _ k (by rw [k1,k2];ring)
  have v := (mul_dvd_mul_iff_left (by dsimp [z];positivity : z≠0)).mp z3
  rcases Int.prime_three.dvd_or_dvd v with p|p <;> omega

lemma triangular3 (b c n : ℕ) (hb : 4 ≤ b) (hc : 3 ≤ c) (hu : c+2 ≤ b+b)
    (hoc : Odd c) (hn : 5 ≤ n) (h : (∑ k ∈ Icc 1 n, k^1)^b = ∑ k ∈ Icc 1 n, k^c) :
    n%3=1 ∧ 3 ∣ c := by
  have hn3 : n%3=1 := by
    by_contra h3
    obtain ⟨N,hN,hd⟩ : ∃ N : ℕ, (N=n ∨ N=n+1) ∧ 3 ∣ N := by
      rcases (show n%3=0 ∨ n%3=2 by omega) with hv|hv
      · exact ⟨n,.inl rfl,by omega⟩
      · exact ⟨n+1,.inr rfl,by omega⟩
    obtain ⟨i,m,hm,eq⟩ := threeDecomp N (by omega) hd
    have d := thirdOddZero 1 m i n N odd_one eq hN
    have f : 3^(b-1) ∣ c := by
      apply thirdDeep c m i _ n N hc hoc hm eq hN
      rw [← h, Nat.cast_pow, Nat.sub_add_cancel (by omega)]
      apply dvd_mul_of_dvd_right
      apply dvd_trans _ (pow_dvd_pow_of_dvd d b)
      rw [mul_pow]
      exact mul_dvd_mul (dvd_refl _) (pow_dvd_pow _ (by omega))
    have low : 2*b ≤ 3^(b-1) := by
      have g : 6*b^1 ≤ 1*3^b := grow (k:=4) (by decide) hb (by decide) (by decide)
      rw [pow_one,one_mul,← Nat.sub_add_cancel (show 1 ≤ b by omega),pow_succ] at g
      omega
    have := Nat.le_of_dvd (by omega) f
    omega
  refine ⟨hn3,?_⟩
  obtain ⟨N,m,i,s,hN,hm,hs,hh⟩ := thirdSign n hn hn3
  have gu := thirdUnit m i s hm (by omega) hh
  let z := (3:ℤ)^i
  let S := (↑(∑ k ∈ Icc 1 n, k^1 : ℕ):ℤ)
  have f : 9*z ∣ S-1 := by
    have h2 : 2*(S-1)=((n:ℤ)-1)*((n:ℤ)+2) := by
      dsimp only [S]
      rw [mul_sub,← Nat.cast_ofNat (n:=2),← Nat.cast_mul,two_S_one]
      push_cast;ring
    have hz : 3*(3:ℤ)^(i+1)=9*z := by dsimp [z];ring
    rw [← hz]; apply cancelTwo3; rw [h2,hz]
    have hn' : (N:ℤ)=3*z*m := by rw [hN];dsimp [z]
    rcases hs with ⟨_,e⟩|⟨_,e⟩
    · obtain ⟨k,hk⟩ : (3:ℤ) ∣ (n:ℤ)+2 := by omega
      have q : (n:ℤ)-1=3*z*m := by rw [e];push_cast;rw [hn'];ring
      exact ⟨m*k,by rw [q,hk];ring⟩
    · obtain ⟨k,hk⟩ : (3:ℤ) ∣ (n:ℤ)-1 := by omega
      have q : (n:ℤ)+2=3*z*m := by rw [e] at hn';push_cast at hn';exact hn'
      exact ⟨m*k,by rw [q,hk];ring⟩
  have g := f.trans (sub_dvd_pow_sub_pow S 1 b)
  rw [one_pow] at g
  have u := thirdAwayOdd c i m 0 n N s hc hoc (by simp) hN hs
  rw [← h,Nat.cast_pow] at u
  have v : 9*z ∣ 9*z^2*3^0 := ⟨z,by ring⟩
  have d : 3*z*3 ∣ 3*z*((c:ℤ)*((m:ℤ)*(2*s-z*m))) := by
    rw [show 3*z*3=9*z by ring]
    exact dvd_of_eq _ _ _ (dvd_sub (dvd_mul_of_dvd_right g 2) (v.trans u))
      (by dsimp only [S,z];ring)
  have dv := (mul_dvd_mul_iff_left (by dsimp [z];positivity : 3*z≠0)).mp d
  have := (Int.prime_three.dvd_or_dvd dv).resolve_right gu
  omega

lemma triangularEven (b c n : ℕ) (hc : 3 ≤ c) (hoc : Odd c) (hn : 5 ≤ n)
    (hm : n%4=1 ∨ n%4=2) (h : (∑ k ∈ Icc 1 n, k^1)^b = ∑ k ∈ Icc 1 n, k^c) :
    Even b := by
  obtain ⟨i,m,hu,he⟩ : ∃ i m : ℕ, Odd m ∧
      (n=2^(i+2)*m+1 ∨ n+2=2^(i+2)*m) := by
    rcases hm with hm|hm
    · obtain ⟨i,m,hu,e⟩ := decomp n hn hm
      exact ⟨i,m,hu,.inl e⟩
    · obtain ⟨i,m,hu,e⟩ := decomp (n+3) (by omega) (by omega)
      exact ⟨i,m,hu,.inr (by omega)⟩
  let M := (2:ℤ)^(i+1)
  let N := 2^(i+2)*m
  let X := (↑(∑ k ∈ Icc 1 n, k^1 : ℕ):ℤ)
  have eq : (N:ℤ)=2*M*m := by dsimp [N,M];ring
  have ep : 2*M=(2:ℤ)^(i+2) := by dsimp [M];ring
  have q : 2*(X-1)=((n:ℤ)-1)*((n:ℤ)+2) := by
    dsimp only [X]
    rw [mul_sub,← Nat.cast_ofNat (n:=2),← Nat.cast_mul,two_S_one]
    push_cast;ring
  have hu' : Odd (m:ℤ) := by exact_mod_cast hu
  obtain ⟨v,hv,eqv⟩ : ∃ v : ℤ, Odd v ∧ X=1+M*v := by
    rcases he with e|e
    · change n=N+1 at e
      have nv : (n:ℤ)-1=2*M*m := by rw [e];push_cast;rw [eq];ring
      have od : Odd ((n:ℤ)+2) := ⟨M*m+1,by linarith⟩
      rw [nv] at q
      exact ⟨m*((n:ℤ)+2),hu'.mul od,by linarith⟩
    · change n+2=N at e
      have nv : (n:ℤ)+2=2*M*m := by rw [← eq,← e];push_cast;rfl
      have od : Odd ((n:ℤ)-1) := ⟨M*m-2,by linarith⟩
      rw [nv] at q
      exact ⟨m*((n:ℤ)-1),hu'.mul od,by linarith⟩
  have g : 2*M ∣ X^b-1 := by
    dsimp only [X]
    rw [← Nat.cast_pow,h,icc_eq_P _ _ hoc.pos]
    have w : 2*M ∣ (∑ k ∈ range (N+1), (k:ℤ)^c) := by rw [ep];exact YO i c m hoc hc
    rcases he with e|e
    · change n=N+1 at e
      rw [e,P_succ c (N+1)]
      have z := npow i c m
      rw [← ep] at z
      exact dvd_of_eq _ _ _ (dvd_add w z) (by dsimp only [N];ring)
    · change n+2=N at e
      have r : 2*M ∣ (N:ℤ) := ⟨m,eq⟩
      have p := r.trans (shift_dvd _ (-1) c)
      rw [hoc.neg_pow,one_pow] at p
      have u := r.trans (dvd_pow_self _ hoc.pos.ne')
      apply dvd_of_eq _ _ _ (dvd_sub (dvd_sub w u) p)
      rw [← e,P_succ c (n+2),P_succ c (n+1)]
      push_cast;rw [show -1+((n:ℤ)+2)=n+1 by ring];ring
  have p := powerNear (M:=M) (S:=X) (T:=v)
    (by dsimp only [M];exact dvd_pow_self _ (by omega)) (by rw [eqv];simp) b
  have d : M*2 ∣ M*(v*b) := by
    rw [mul_comm];exact dvd_of_eq _ _ _ (dvd_sub g p) (by ring)
  have f := (mul_dvd_mul_iff_left (by dsimp [M];positivity : M≠0)).mp d
  rw [Nat.even_iff]
  obtain ⟨w,hw⟩ := hv
  rw [hw,add_mul,mul_assoc,one_mul] at f
  omega

lemma gapRanges (a b e n : ℕ) (ha : 0 < a) (hb : 4 ≤ b) (he : 0 < e)
    (hn : 5 ≤ n) (h : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^(a*b+e)) :
    b ≤ 5 ∧ e ≤ 2 ∨ e+5 ≤ b := by
  have hd := delta_bound a b _ n ha (by omega) (by omega) h
  by_contra hno
  have h1 : (a+1)*b = a*b+b := by ring
  rcases (show (e+2=b ∧ 5 ≤ b) ∨ (e+3=b ∧ 6 ≤ b) ∨ (e+4=b ∧ 6 ≤ b) by omega)
    with t|t|t
  · exact firstDiagonal (a+1) b (a*b+e+1) n (by omega) t.2 hn (by omega) h
  · exact secondDiagonal (a+1) b (a*b+e+1) n (by omega) t.2 hn (by omega) h
  · exact thirdDiagonal (a+1) b (a*b+e+1) n (by omega) t.2 hn (by omega) h

theorem shortList (a b e n : ℕ) (ha : 0 < a) (hb : 4 ≤ b) (hu : b ≤ 16) (he : 0 < e)
    (hn : 5 ≤ n) (hm : n%4=1 ∨ n%4=2)
    (h : (∑ k ∈ Icc 1 n, k^a)^b = ∑ k ∈ Icc 1 n, k^(a*b+e)) :
    6 ≤ a ∧ ((b=10 ∧ ((e=1 ∧ a%8=6) ∨ (e=5 ∧ a%8=0))) ∨
      (b=14 ∧ (e=3 ∨ e=7) ∧ a%2=0)) ∧
    n%3≠1 ∧ 3^(b-3) ∣ a*b+e := by
  have hd := gapRanges a b e n ha hb he hn h
  obtain ⟨hl,hr⟩ := lowB a b e n ha hu ⟨hb,he,hd⟩ hn hm h
  have hc : 3 ≤ a*b+e := by nlinarith
  have ho : Odd (a*b+e) := by
    rw [Nat.odd_iff]
    rcases hr with ⟨rfl,_⟩|⟨rfl,_⟩|⟨rfl,_⟩ <;> omega
  have t : ((b=10 ∧ ((e=1 ∧ a%8=6) ∨ (e=5 ∧ a%8=0))) ∨
      (b=14 ∧ (e=3 ∨ e=7) ∧ a%2=0)) := by
    rcases hr with r|r|⟨rfl,rfl,o⟩
    · exact .inl r
    · exact .inr r
    · exfalso
      by_cases h3 : n%3=1
      · obtain ⟨i,m,_,_,hp⟩ :=
          thirdAwayGap a 15 8 n (by omega) (Nat.odd_iff.mpr o) hc ho hn h3 h
        have d : 3 ∣ 8 := (dvd_pow_self _ (by omega)).trans hp
        omega
      · have d : 3 ∣ a*15+8 := dvd_trans (dvd_pow_self _
          (by decide : 15-3≠0)) (thirdInside a 15 _ n ha (by decide) hc ho hn h3 h)
        omega
  have hn3 : n%3≠1 := by
    intro g
    have d := thirdAwayParity a b _ n ha (Nat.even_iff.mpr (by omega)) (by omega) ho hn g h
    omega
  exact ⟨hl,t,hn3,thirdInside a b _ n ha hb hc ho hn hn3 h⟩

end CenteredSum

namespace OMA.R_mo_144208_R1_H4_R2

open Finset CenteredSum CenteredSum.EarlyPower

/-- The four remaining pairs (b,e) for b ≤ 16, where c = ab+e.
Each requires a large power of 3 dividing the exponent on the right. -/
def H1 : Prop :=
  ∀ a b e n : ℕ, 6 ≤ a → 5 ≤ n → (n%4=1 ∨ n%4=2) →
    ((b=10 ∧ ((e=1 ∧ a%8=6) ∨ (e=5 ∧ a%8=0))) ∨
      (b=14 ∧ (e=3 ∨ e=7) ∧ a%2=0)) →
    n%3≠1 → 3^(b-3) ∣ a*b+e →
    (∑ k ∈ Icc 1 n, k^a)^b ≠ ∑ k ∈ Icc 1 n, k^(a*b+e)

/-- Odd index d = (a+1)b-c-1. For each fixed b this range is finite.
The exact 2-part of n-2 is prescribed by a and the 2-part of b. -/
def H2 : Prop :=
  ∀ a b c d n : ℕ, 2 ≤ a → Even a → 17 ≤ b → a*b < c → 5 ≤ n →
    (a+1)*b=c+1+d → 5 ≤ d → Odd d →
    (∃ r q m : ℕ, Odd q ∧ Odd m ∧ b=2^r*q ∧ n=2^(a+r+1)*m+2) →
    a+1 < b^2 → n^d ≤ (a+1)^b →
    (Odd c → n%3=1 ∧ 3 ∣ b) →
    (Even c → n%9≠0 ∧ n%9≠4 ∧ n%9≠8 ∧ (n%3=1 → b%3=1)) →
    (∑ k ∈ Icc 1 n, k^a)^b ≠ ∑ k ∈ Icc 1 n, k^c

/-- The remaining even a with even index. -/
def H3 : Prop :=
  ∀ a b c d n : ℕ, 2 ≤ a → Even a → 17 ≤ b → a*b < c → 5 ≤ n →
    (a+1)*b=c+1+d → 4 ≤ d → Even d → (n%4=1 ∨ n%4=2) →
    (Odd c → (n%3=1 ∧ 3 ∣ b) ∨ (n%3≠1 ∧ 3^(b-3) ∣ c)) →
    (Even c → n%9≠0 ∧ n%9≠4 ∧ n%9≠8 ∧ (n%3=1 → b%3=1)) →
    (∑ k ∈ Icc 1 n, k^a)^b ≠ ∑ k ∈ Icc 1 n, k^c

/-- Odd a. Then c is also odd. For a ≥ 3 and n ≡ 1 modulo 3,
the gap e is divisible by the larger of the 3-parts of n-1 and n+2. -/
def H4 : Prop :=
  ∀ a b e n : ℕ, Odd a → 17 ≤ b → 0 < e → e+5 ≤ b → 5 ≤ n →
    Odd (a*b+e) → (n%4=1 ∨ n%4=2) →
    (a=1 → Even b ∧ n%3=1 ∧ 3 ∣ a*b+e) →
    (n%3≠1 → 3^(b-3) ∣ a*b+e) →
    (3 ≤ a → n%3=1 →
      ∃ i m : ℕ, ¬3 ∣ m ∧ (n-1=3^(i+1)*m ∨ n+2=3^(i+1)*m) ∧ 3^(i+1) ∣ e) →
    (∑ k ∈ Icc 1 n, k^a)^b ≠ ∑ k ∈ Icc 1 n, k^(a*b+e)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_144208_R1.H4 := by
  intro h1 h2 h3 h4 a b c n ha hb hc hn h
  rcases (show b=2 ∨ b=3 ∨ 4 ≤ b by omega) with rfl|rfl|hb4
  · obtain ⟨rfl,rfl⟩ := sq_case a c n ha (by omega) (by omega) h
    rfl
  · exact (cube_all a c n ha hc hn h).elim
  have hm : n%4=1 ∨ n%4=2 := by
    by_contra hno
    have g := mod4_case a b c n ha hb hc (by omega) (by omega) h
    simp only [Prod.mk.injEq] at g
    omega
  exfalso
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le hc.le
  have he : 0 < e := by omega
  by_cases hu : b ≤ 16
  · obtain ⟨hl,ht,h3,hc'⟩ := shortList a b e n ha hb4 hu he hn hm h
    exact h1 a b e n hl hn hm ht h3 hc' h
  have hl : 17 ≤ b := by omega
  have hd : e+5 ≤ b := (gapRanges a b e n ha hb4 he hn h).resolve_left (by omega)
  have hc' : 3 ≤ a*b+e := by nlinarith
  rcases Nat.even_or_odd a with ea|oa
  · let c := a*b+e
    let d := b-e-1
    have hda : (a+1)*b=c+1+d := by dsimp [c,d];rw [Nat.succ_mul];omega
    have ha2 : 2 ≤ a := by rw [Nat.even_iff] at ea;omega
    have ev (ec : Even c) : n%9≠0 ∧ n%9≠4 ∧ n%9≠8 ∧ (n%3=1 → b%3=1) := by
      obtain ⟨u,v,w⟩ := evenNotNine a b c n ha (by omega) hb hn ea ec h
      exact ⟨u,v,w,fun g => thirdEvenRate a b c n ha (by omega) hb hn ea ec g h⟩
    have od (oc : Odd c) : (n%3=1 ∧ 3 ∣ b) ∨ (n%3≠1 ∧ 3^(b-3) ∣ c) := by
      by_cases g : n%3=1
      · exact .inl ⟨g,thirdAwayParity a b c n ha ea (by omega) oc hn g h⟩
      · exact .inr ⟨g,thirdInside a b c n ha hb4 hc' oc hn g h⟩
    rcases Nat.even_or_odd d with ed|odd
    · exact h3 a b c d n ha2 ea hl hc hn hda (by dsimp [d];omega) ed hm od ev h
    · have h5 : 5 ≤ d := by have := Nat.odd_iff.mp odd;dsimp [d] at *;omega
      obtain ⟨_,hs,ht⟩ := oddBound a b c d n ha hl hn hc hda odd h
      refine h2 a b c d n ha2 ea hl hc hn hda h5 odd
        (exactOddIndex a b c d n ha2 (by omega) hn hc hda odd hm h)
        hs (orderBound a b c d n hn hda h) ?_ ev h
      intro oc
      exact (od oc).resolve_right (fun g => ht.not_ge (Nat.le_of_dvd (by omega) g.2))
  · have oc := oddToOdd a b _ n oa (by omega) (by omega) hn h
    refine h4 a b e n oa hl he hd hn oc hm ?_
      (fun g => thirdInside a b _ n ha hb4 hc' oc hn g h)
      (fun g h' => thirdAwayGap a b e n g oa hc' oc hn h' h) h
    rintro rfl
    exact ⟨triangularEven b _ n hc' oc hn hm h,
      triangular3 b _ n hb4 hc' (by simp only [one_mul];omega) oc hn h⟩

end OMA.R_mo_144208_R1_H4_R2
