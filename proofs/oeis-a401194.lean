import OMAStatements.S_oeis_a401194
import Mathlib

/-!
# A finite obstruction test for A401194
Counterexample with 71 * 238364601749 = 16923886724179. The cofactor
238364601749 is prime by a Lucas certificate. Every computation used in
this proof runs in the Lean kernel or is justified by a theorem.

A prime dividing the largest tangent must divide one other tangent or
the semiperimeter. The cases below exploit the classification in notes
536394 (@nijv) and 2486572 (@NotAnonymous33). We obtain a small multiplier
by cancelling a ratio of two integers. The subsequent lattice reduction
uses the norm identity as in PR 288773, in the reverse direction.

Statement by @romechenko, after Felix Huber (https://oeis.org/A401194).
See also @vick33's short-vector constructions in #161544 and
@gabrielmontufar's quadratic certificates in #201939.
-/

namespace TangentTest
open OMA.S_oeis_a401194

private theorem descend {p q k m z : ℕ} (hq : q.Prime)
    (hm : 0 < m) (hmk : m ≤ k) (hkn : k ≤ p*q)
    (he : p*q*k*m*(p*q+k+m) = z^2) (hk : q ∣ k) (hd : q ∣ m) :
    Attained p := by
  obtain ⟨x,rfl⟩ := hk
  obtain ⟨y,rfl⟩ := hd
  have h : q^2 * (q^2 * (p*x*y*(p+x+y))) = z^2 := by rw [← he]; ring
  obtain ⟨z,rfl⟩ := hq.dvd_of_dvd_pow (n:=2) (dvd_trans
    (dvd_pow_self q (by decide : 2 ≠ 0)) (dvd_mul_right _ _ |>.trans (dvd_of_eq h)))
  rw [mul_pow] at h
  have h' := Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) h
  have hh : q ∣ z^2 := by rw [← h']; exact dvd_mul_of_dvd_left (dvd_pow_self q (by decide)) _
  obtain ⟨z,rfl⟩ := hq.dvd_of_dvd_pow hh
  rw [mul_pow] at h'
  rw [Nat.mul_comm p q] at hkn
  exact ⟨x,y,z,Nat.pos_of_mul_pos_left hm,Nat.le_of_mul_le_mul_left hmk hq.pos,
    Nat.le_of_mul_le_mul_left hkn hq.pos,Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 2) h'⟩

/-- The reduced ratio z/Y is r/s. Its denominator already divides the
factor which was cancelled, giving Y = H s² with the same H in D X = H r². -/
private theorem divide_ratio {D X Y z : ℕ} (hD : 0 < D) (hx : 0 < X) (hy : 0 < Y)
    (he : D*X*Y = z^2) :
    ∃ H r s : ℕ, 0 < H ∧ 0 < r ∧ 0 < s ∧ H*r^2=D*X ∧ H*s^2=Y := by
  obtain ⟨g,r,s,hg,hc,rfl,rfl⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_right z hy)
  have hs : 0 < s := Nat.pos_of_mul_pos_right hy
  have hr : 0 < r := by
    have hz : 0 < (r*g)^2 := by rw [← he]; positivity
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hz
  have h : D*X*s = r^2*g := by
    apply Nat.eq_of_mul_eq_mul_right hg
    rw [mul_assoc (D*X),he]
    ring
  obtain ⟨H,rfl⟩ := (hc.symm.pow_right 2).dvd_of_dvd_mul_left
    (show s ∣ r^2*g from ⟨D*X,by rw [←h,mul_comm]⟩)
  refine ⟨H,r,s,Nat.pos_of_mul_pos_left hg,hr,hs,?_,by ring⟩
  apply Nat.eq_of_mul_eq_mul_right hs
  rw [h]
  ring

private theorem split_factor {p q : ℕ} (hp : 0 < p) (hn : ¬ q ∣ p) (hq : q.Prime)
    (hbad : ¬ Attained p) (h : Attained (p*q)) :
    ∃ a d X Y z : ℕ, 0 < a ∧ a ≤ 3*p ∧ 0 < d ∧
      0 < X ∧ X ≤ p*q ∧ 0 < Y ∧ Y ≤ 3*p*q ∧ ¬ q ∣ X ∧ p*a*X*Y=z^2 ∧
      ((a ≤ p ∧ d=p+a ∧ X+d*q=Y) ∨ (p<a ∧ d+p=a ∧ X+Y=d*q ∧ Y≤p*q)) := by
  obtain ⟨k,m,A,hm,hmk,hk,h⟩ := h
  have hdiv : q ∣ A^2 := ⟨p*k*m*(p*q+k+m), by rw [← h]; ring⟩
  obtain ⟨z,rfl⟩ := hq.dvd_of_dvd_pow hdiv
  have he : p*k*m*(p*q+k+m) = q*z^2 := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      _ = p*q*k*m*(p*q+k+m) := by ring
      _ = _ := by rw [h];ring
  have hboth : q ∣ k → q ∣ m → False := fun ha hb => hbad (descend hq hm hmk hk h ha hb)
  by_cases h1 : q ∣ k
  · have hh := hboth h1
    obtain ⟨a,rfl⟩ := h1
    have ha : a ≤ p := Nat.le_of_mul_le_mul_left (by rw [mul_comm q p];exact hk) hq.pos
    refine ⟨a,p+a,m,p*q+q*a+m,z,Nat.pos_of_mul_pos_left (hm.trans_le hmk),by omega,
      by omega,hm,hmk.trans hk,by omega,by rw [mul_assoc];omega,hh,?_,.inl ⟨ha,rfl,by ring⟩⟩
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [← he]
    ring
  by_cases h2 : q ∣ m
  · obtain ⟨a,rfl⟩ := h2
    have ha : a ≤ p := Nat.le_of_mul_le_mul_left (by rw [mul_comm q p];exact hmk.trans hk) hq.pos
    refine ⟨a,p+a,k,p*q+k+q*a,z,Nat.pos_of_mul_pos_left hm,by omega,
      by omega,hm.trans_le hmk,hk,by omega,by rw [mul_assoc];omega,h1,?_,.inl ⟨ha,rfl,by ring⟩⟩
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [← he]
    ring
  have hs : q ∣ p*q+k+m := by
    have hd : q ∣ p*k*m*(p*q+k+m) := ⟨z^2,he⟩
    simpa [hq.dvd_mul,hn,h1,h2] using hd
  obtain ⟨a,hs⟩ := hs
  rw [Nat.mul_comm q] at hs
  have ha : p < a := lt_of_mul_lt_mul_right (by rw [← hs];omega : p*q<a*q) (Nat.zero_le _)
  have ha3 : a ≤ 3*p := Nat.le_of_mul_le_mul_right (by rw [← hs,mul_assoc];omega) hq.pos
  refine ⟨a,a-p,k,m,z,by omega,ha3,by omega,hm.trans_le hmk,hk,hm,
    by rw [mul_assoc];omega,h1,?_,.inr ⟨ha,by omega,?_,hmk.trans hk⟩⟩
  · apply Nat.eq_of_mul_eq_mul_left hq.pos
    rw [← he,hs]
    ring
  · rw [Nat.sub_mul];omega

/-- The factor d is fixed by the small integer a. The multiplier A belongs
to the divisors of d*p*a, a list independent of the larger prime. -/
theorem norm_necessary {p q : ℕ} (hp : 0 < p) (hpq : 3*p < q) (hq : q.Prime)
    (hbad : ¬ Attained p) (h : Attained (p*q)) :
    ∃ a : ℕ, 0 < a ∧ a ≤ 3*p ∧
      let d := if a≤p then p+a else a-p
      ∃ H r s A : ℕ, 0 < H ∧ 0 < r ∧ 0 < s ∧ 0 < A ∧ H*A=d*(p*a) ∧
        H*r^2 ≤ p*a*(p*q) ∧ H*s^2 ≤ (p+(if a≤p then d else 0))*q ∧
        (if a≤p then r^2 + A*q = p*a*s^2 else r^2 + p*a*s^2 = A*q) := by
  have hn : ¬ q ∣ p := Nat.not_dvd_of_pos_of_lt hp (by omega)
  obtain ⟨a,d,X,Y,z,ha,ha3,hd,hx,hx',hy,_,hnx,hsq,hc⟩ :=
    split_factor hp hn hq hbad h
  obtain ⟨H,r,s,hH,hr,hs,h1,h2⟩ := divide_ratio (Nat.mul_pos hp ha) hx hy hsq
  have hna : ¬ q ∣ a := Nat.not_dvd_of_pos_of_lt ha (by omega)
  have hc' : H.Coprime q := by
    apply Nat.coprime_comm.mpr
    apply hq.coprime_iff_not_dvd.mpr
    intro ht
    have hh : q ∣ p*a*X := ht.trans ⟨r^2,h1.symm⟩
    simp [hq.dvd_mul,hnx,hna,hn] at hh
  have h3 : H ∣ d*(p*a)*q := by
    rcases hc with ⟨_,_,he⟩ | ⟨_,_,he,_⟩
    · have h4 : H*r^2 + d*(p*a)*q = H*(p*a*s^2) := by
        linear_combination h1 - p*a*h2 + p*a*he
      exact (Nat.dvd_add_right (dvd_mul_right H (r^2))).mp (h4 ▸ dvd_mul_right _ _)
    · exact ⟨r^2+p*a*s^2,by rw [mul_add,h1];symm;linear_combination p*a*h2 + p*a*he⟩
  obtain ⟨A,hA⟩ := hc'.dvd_of_dvd_mul_right h3
  have haA : 0 < A := Nat.pos_of_mul_pos_left (show 0 < H*A by rw [← hA];positivity)
  have hd' : (if a≤p then p+a else a-p) = d := by
    rcases hc with ⟨h0,h1,_⟩|⟨h0,h1,_⟩ <;> split <;> omega
  refine ⟨a,ha,ha3,?_⟩
  dsimp only
  rw [hd']
  refine ⟨H,r,s,A,hH,hr,hs,haA,hA.symm,by rw [h1];gcongr,?_,?_⟩
  · rw [h2]
    rcases hc with ⟨hl,_,he⟩ | ⟨hl,_,_,hh⟩
    · rw [if_pos hl,add_mul,←he]
      omega
    · simpa [not_le.mpr hl] using hh
  · rcases hc with ⟨hl,_,he⟩ | ⟨hl,_,he,_⟩
    · rw [if_pos hl]
      apply Nat.eq_of_mul_eq_mul_left hH
      linear_combination h1 - p*a*h2 + p*a*he - q*hA
    · rw [if_neg (not_le.mpr hl)]
      apply Nat.eq_of_mul_eq_mul_left hH
      linear_combination h1 + p*a*h2 + p*a*he + q*hA

private theorem no_solution_mod {q : ℕ} (hq : q.Prime) (hq5 : q%8=5)
    {r s : ℕ} {D A x : ℤ} (hr : 0 < r) (hrq : r < q)
    (hx : (q:ℤ) ∣ x^2-2*D)
    (he : (r:ℤ)^2+D*s^2=A*q) : False := by
  let _ : Fact q.Prime := ⟨hq⟩
  have hn : (r : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hr hrq
  have hns : ¬ IsSquare (-2 : ZMod q) := by
    rw [ZMod.exists_sq_eq_neg_two_iff (by omega : q ≠ 2)]
    omega
  have hx' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hx
  have he' := congrArg (Int.cast (R:=ZMod q)) he
  push_cast at hx' he'
  rw [ZMod.natCast_self, mul_zero] at he'
  apply hns
  refine ⟨(x:ZMod q)*s/r,?_⟩
  rw [←sq,div_pow,eq_div_iff (pow_ne_zero 2 hn)]
  linear_combination -(s:ZMod q)^2*hx' - 2*he'

private theorem square_free_gap {q : ℕ} (hq : q.Prime)
    {r t : ℕ} {A : ℤ} (hr : 0 < r) (ht : 0 < t)
    (hrq : 2*r < q) (htq : 2*t < q)
    (hne : A ≠ 0) (he : (r:ℤ)^2-(t:ℤ)^2=A*q) : False := by
  have hp : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hq
  have hd : (q:ℤ) ∣ ((r:ℤ)+t)*(r-t) := ⟨A,by rw [←sq_sub_sq];linarith⟩
  rcases hp.dvd_or_dvd hd with h | h
  · have hh := Int.le_of_dvd (by omega : 0 < (r:ℤ)+t) h
    omega
  · have hh : (r:ℤ) - t ≠ 0 := by
      intro hh
      have hh' : A*(q:ℤ) ≠ 0 := mul_ne_zero hne (by omega)
      exact hh' (by rw [←he, sub_eq_zero.mp hh,sub_self])
    rcases lt_or_gt_of_ne hh with h0 | h0
    · have := Int.le_of_dvd (neg_pos.mpr h0) (dvd_neg.mpr h)
      omega
    · have := Int.le_of_dvd h0 h
      omega

/-- Reverse norm rotation. Two integral vectors with norm divisible by q
agree up to sign on one of the two isotropic lines modulo q. -/
private theorem inverse_rotation {q : ℕ} (hq : q.Prime)
    {r s x y D A j : ℤ} (hy : ¬ (q:ℤ) ∣ y)
    (he : r^2+D*s^2=A*q) (hj : x^2+D*y^2=j*q) :
    ∃ u v : ℤ, u^2 + D*v^2 = A*j ∧
      (u*x-D*v*y)^2 = j^2*r^2 ∧ (v*x+u*y)^2 = j^2*s^2 ∧
      j ∣ u*x-D*v*y ∧ j ∣ v*x+u*y := by
  have hp : Prime (q:ℤ) := Nat.prime_iff_prime_int.mp hq
  have hh : (q:ℤ) ∣ (x*s-r*y)*(x*s+r*y) := by
    refine ⟨j*s^2-A*y^2,?_⟩
    linear_combination s^2*hj - y^2*he
  obtain ⟨z,hz,hv⟩ : ∃ z : ℤ, z^2=r^2 ∧ (q:ℤ) ∣ x*s-z*y := by
    rcases hp.dvd_or_dvd hh with h|h
    · exact ⟨r,rfl,h⟩
    · exact ⟨-r,by ring,by simpa using h⟩
  have hu : (q:ℤ) ∣ x*z+D*y*s := by
    apply (hp.dvd_or_dvd (b:=y) (a:=x*z+D*y*s) _).resolve_right hy
    obtain ⟨v,hv⟩ := hv
    refine ⟨s*j-x*v,?_⟩
    linear_combination s*hj - x*hv
  obtain ⟨v,hv⟩ := hv
  obtain ⟨u,hu⟩ := hu
  have hx : u*x-D*v*y = j*z := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination z*hj - x*hu + D*y*hv
  have hw : v*x+u*y = j*s := by
    apply mul_left_cancel₀ hp.ne_zero
    linear_combination s*hj - x*hv - y*hu
  refine ⟨u,v,?_,by rw [hx,mul_pow,hz],by rw [hw,mul_pow],⟨z,hx⟩,⟨s,hw⟩⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero)
  rw [mul_add, ←mul_pow,←hu,show (q:ℤ)^2*(D*v^2)=D*((q:ℤ)*v)^2 by ring,←hv]
  linear_combination (z^2+D*s^2)*hj + j*(q:ℤ)*hz + j*(q:ℤ)*he

/-- In particular, the range to enumerate for v does not grow with q. -/
private theorem short_index {p q M c H D j v u r s x y : ℤ}
    (hp : 0 ≤ p) (hq : 0 < q) (hH : 0 ≤ H) (hj : j ≠ 0)
    (hx : x^2 ≤ c*q) (hy : M*y^2 ≤ c*q)
    (hn : x^2+D*y^2 = j*q) (hr : H*r^2 ≤ M*(p*q)) (hs : H*s^2 ≤ 3*p*q)
    (hz : (u*x-D*v*y)^2 = j^2*r^2) (hw : (v*x+u*y)^2 = j^2*s^2) :
    H*v^2 ≤ 8*p*c := by
  let z := u*x-D*v*y
  let w := v*x+u*y
  have he : x*w-y*z = j*q*v := by dsimp [w,z];linear_combination v*hn
  have h1 : H*(x*w)^2 ≤ j^2*(c*q)*(3*p*q) := by
    rw [mul_pow,show w^2=j^2*s^2 from hw]
    calc
      _ = j^2*x^2*(H*s^2) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hx (sq_nonneg _)) hs
        (by positivity) (mul_nonneg (sq_nonneg _) ((sq_nonneg _).trans hx))
  have h2 : H*(y*z)^2 ≤ j^2*(c*q)*(p*q) := by
    rw [mul_pow,show z^2=j^2*r^2 from hz]
    calc
      _ = j^2*y^2*(H*r^2) := by ring
      _ ≤ j^2*y^2*(M*(p*q)) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = j^2*(M*y^2)*(p*q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hy (sq_nonneg _))
        (by positivity)
  have hh : H*(x*w-y*z)^2 ≤ 2*(j^2*(c*q)*(3*p*q))+2*(j^2*(c*q)*(p*q)) := by
    linear_combination 2*h1 + 2*h2 + mul_nonneg hH (sq_nonneg (x*w+y*z))
  rw [he] at hh
  apply le_of_mul_le_mul_left _ (sq_pos_of_ne_zero (mul_ne_zero hj hq.ne'))
  linear_combination hh

/-- Exhaust both signs of a square root and both signs of the index. -/
private def signs (k : ℕ) (f : ℤ → Bool) : Bool := f k && f (-(k:ℤ))

private theorem signs_ok {k : ℕ} {f : ℤ → Bool} (h : signs k f = true)
    (w : ℤ) (hw : k=w.natAbs) : f w = true := by
  subst k
  obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp h
  rcases le_total 0 w with h|h
  · simpa only [Int.natCast_natAbs,abs_of_nonneg h] using hl
  · simpa only [Int.natCast_natAbs,abs_of_nonpos h,neg_neg] using hr

/-- Quick necessary residue tests before taking a square root. Each little
mask is justified independently on every input residue. -/
private def possible (n : ℕ) : Bool :=
  Nat.testBit 144680414395695635 (n%64) &&
  Nat.testBit 288872697407275667 (n%63) &&
  Nat.testBit 615814660213299 (n%55)

private theorem possible_sq (n : ℕ) : possible (n^2) = true := by
  have h64 : ∀ i : Fin 64, Nat.testBit 144680414395695635 (i.val^2%64) = true := by decide +kernel
  have h63 : ∀ i : Fin 63, Nat.testBit 288872697407275667 (i.val^2%63) = true := by decide +kernel
  have h55 : ∀ i : Fin 55, Nat.testBit 615814660213299 (i.val^2%55) = true := by decide +kernel
  unfold possible
  rw [Nat.pow_mod n 2 64, h64 ⟨n%64,Nat.mod_lt n (by decide)⟩,
      Nat.pow_mod n 2 63, h63 ⟨n%63,Nat.mod_lt n (by decide)⟩,
      Nat.pow_mod n 2 55, h55 ⟨n%55,Nat.mod_lt n (by decide)⟩]
  rfl

private def all_indices (bound H : ℕ) (C D : ℤ) (ok : ℤ → ℤ → Bool) : Bool :=
  (List.range ((bound/H).sqrt + 1)).all fun i =>
    let t := C - D*(i:ℤ)^2
    if !possible t.toNat then true else
    let k := t.toNat.sqrt
    if (k:ℤ)^2 = t then signs k fun u => signs i (ok u) else true

private theorem indices_ok {bound H : ℕ} {C D : ℤ} {ok : ℤ → ℤ → Bool}
    (hH : 0 < H) (h : all_indices bound H C D ok = true)
    {u v : ℤ} (hb : (H:ℤ)*v^2 ≤ bound) (he : u^2 + D*v^2 = C) :
    ok u v = true := by
  have hh : H*v.natAbs^2 ≤ bound := by
    have := Int.natAbs_sq v
    exact_mod_cast (show (H:ℤ)*(v.natAbs:ℤ)^2 ≤ bound by rwa [this])
  have hi : v.natAbs ≤ (bound/H).sqrt :=
    Nat.le_sqrt'.mpr (Nat.le_div_iff_mul_le hH |>.mpr (by rwa [Nat.mul_comm]))
  have h' := List.all_eq_true.mp h v.natAbs (List.mem_range.mpr (by omega))
  have hk : (u^2).toNat.sqrt = u.natAbs := by
    rw [←Int.natAbs_sq u, ←Nat.cast_pow,Int.toNat_natCast,sq,Nat.sqrt_eq]
  dsimp only at h'
  rw [Int.natAbs_sq v,show C-D*v^2=u^2 by omega] at h'
  have hpo : possible (u^2).toNat = true := by
    rw [←Int.natAbs_sq u,←Nat.cast_pow,Int.toNat_natCast,possible_sq]
  simp only [hpo,Bool.not_true, Bool.false_eq_true,if_false,hk,Int.natAbs_sq,if_true] at h'
  exact signs_ok (signs_ok h' u rfl) v rfl

private def all_pairs (n : ℕ) (ok : ℕ → ℕ → Bool) : Bool :=
  (List.range n.sqrt).all fun i =>
    let k := i+1
    if n%k=0 then ok k (n/k) && ok (n/k) k else true

private theorem pairs_ok {n H A : ℕ} {ok : ℕ → ℕ → Bool}
    (h : all_pairs n ok = true) (hH : 0 < H) (hA : 0 < A) (he : H*A=n) :
    ok H A = true := by
  have aux {x y : ℕ} (hx : 0 < x) (hxy : x ≤ y) (hn : x*y=n) :
      ok x y = true ∧ ok y x = true := by
    have hh := Nat.le_sqrt.mpr (show x*x ≤ n by rw [←hn];gcongr)
    have h' := List.all_eq_true.mp h (x-1) (List.mem_range.mpr (by omega))
    dsimp only at h'
    rw [show x-1+1=x by omega, if_pos (Nat.mod_eq_zero_of_dvd ⟨y,hn.symm⟩),
      ←Nat.eq_div_of_mul_eq_right hx.ne' hn, Bool.and_eq_true] at h'
    exact h'
  rcases le_total H A with h | h
  · exact (aux hH h he).1
  · exact (aux hA h ((Nat.mul_comm _ _).trans he)).2

/-- A page has a short vector x,y of norm j*q, with c bounding the two
terms after division by q. If the norm is anisotropic mod q, y = 0 instead
and x gives the nonsquare witness. The split rational case a = p is separate. -/
private def page (p q a : ℕ) (x y j : ℤ) (c : ℕ) : Bool :=
  if a=p then true else
  let d := if a≤p then p+a else a-p
  let M := p*a
  let L := p+(if a≤p then d else 0)
  let D := if a≤p then -(M:ℤ) else (M:ℤ)
  if y=0 then decide ((q:ℤ) ∣ x^2-2*D)
  else
    decide (j ≠ 0 ∧ 0 < y ∧ y < q ∧
        x^2 ≤ (c:ℤ)*q ∧ M*y^2 ≤ (c:ℤ)*q ∧ x^2+D*y^2 = j*q) &&
      all_pairs (d*M) fun H A =>
        all_indices (8*p*c) H ((if a≤p then -(A:ℤ) else (A:ℤ))*j) D fun u v =>
          let f := u*x-D*v*y
          let g := v*x+u*y
          !decide (j ∣ f ∧ j ∣ g ∧ H*f^2 ≤ j^2*M*(p:ℤ)*q ∧ H*g^2 ≤ j^2*L*q)

private theorem small_twice {r H B q : ℕ} (hH : 0 < H)
    (hb : H*r^2 ≤ B*q) (h : 4*B < q) :
    2*r < q := by
  have hh : r^2 ≤ B*q := (Nat.le_mul_of_pos_left _ hH).trans hb
  by_contra! h'
  nlinarith [Nat.mul_le_mul_right q (show 4*B+1 ≤ q by omega)]

set_option maxHeartbeats 1600000 in
private theorem page_ok {p q a : ℕ} (hq : q.Prime) (hq5 : q%8=5)
    (hp : 0 < p) (hbig : 12*p^3 < q) (ha : 0 < a) (ha3 : a ≤ 3*p)
    {x y j : ℤ} {c : ℕ} (hok : page p q a x y j c = true)
    (hd : let d := if a≤p then p+a else a-p
          ∃ H r s A : ℕ, 0 < H ∧ 0 < r ∧ 0 < s ∧ 0 < A ∧ H*A=d*(p*a) ∧
            H*r^2 ≤ p*a*(p*q) ∧ H*s^2 ≤ (p+(if a≤p then d else 0))*q ∧
            (if a≤p then r^2 + A*q = p*a*s^2 else r^2 + p*a*s^2 = A*q)) : False := by
  let d := if a≤p then p+a else a-p
  let L := p+(if a≤p then d else 0)
  let M := p*a
  let D := if a≤p then -(M:ℤ) else (M:ℤ)
  obtain ⟨H,r,s,A,hH,hr,hs,hA,hHA,hR,hS,he⟩ := hd
  let K := if a≤p then -(A:ℤ) else (A:ℤ)
  have hl : L ≤ 3*p := by dsimp [L,d]; split_ifs <;> omega
  have hrq : 2*r < q := by
    refine small_twice (B:=p*a*p) hH (by rw [mul_assoc (p*a)];exact hR) ?_
    have htt := Nat.mul_le_mul_right p (Nat.mul_le_mul_left p ha3)
    nlinarith only [htt,hbig]
  by_cases hh : a=p
  · subst a
    have hh' : H*(p*s)^2 ≤ (p^2*(3*p))*q := by
      calc
        _ = p^2*(H*s^2) := by ring
        _ ≤ p^2*(3*p*q) := Nat.mul_le_mul_left _ (hS.trans (Nat.mul_le_mul_right q hl))
        _ = _ := by ring
    have htq := small_twice hH hh' (by nlinarith only [hbig])
    refine square_free_gap hq hr (Nat.mul_pos hp hs) hrq htq (A:=-(A:ℤ)) (by omega) ?_
    rw [if_pos le_rfl] at he
    push_cast
    have hh'' : (r:ℤ)^2+A*q = p*p*(s:ℤ)^2 := by exact_mod_cast he
    linear_combination hh''
  have he' : (r:ℤ)^2+D*s^2=K*q := by
    dsimp [D,K,M]
    split at he
    · rename_i h
      rw [if_pos h,if_pos h]
      have he'' : (r:ℤ)^2+A*q = p*a*(s:ℤ)^2 := by exact_mod_cast he
      linear_combination he''
    · rename_i h
      rw [if_neg h,if_neg h]
      exact_mod_cast he
  unfold page at hok
  rw [if_neg hh] at hok
  dsimp only at hok
  split at hok
  · exact no_solution_mod hq hq5 (x:=x) hr (by omega) (of_decide_eq_true hok) he'
  obtain ⟨hpage,ht⟩ := Bool.and_eq_true _ _ |>.mp hok
  obtain ⟨hj,hy,hyq,hX,hY,hn⟩ := of_decide_eq_true hpage
  have hyn : ¬ (q:ℤ) ∣ y := fun h => hyq.not_ge (Int.le_of_dvd hy h)
  obtain ⟨u,v,huv,hz,hw,hfd,hgd⟩ := inverse_rotation hq hyn he' hn
  have hR' : (H:ℤ)*(r:ℤ)^2 ≤ M*((p:ℤ)*q) := by exact_mod_cast hR
  have hS' : (H:ℤ)*(s:ℤ)^2 ≤ (L:ℤ)*q := by exact_mod_cast hS
  have hS3 : (H:ℤ)*(s:ℤ)^2 ≤ 3*(p:ℤ)*q := by
    exact_mod_cast hS.trans (Nat.mul_le_mul_right q hl)
  have hV : (H:ℤ)*v^2 ≤ ((8*p*c:ℕ):ℤ) := by
    push_cast
    exact short_index (by omega) (by omega) (by omega) hj hX hY hn hR' hS3 hz hw
  have hv := indices_ok hH (pairs_ok ht hH hA hHA) hV huv
  have hh1 : (H:ℤ)*(u*x-D*v*y)^2 ≤ j^2*M*(p:ℤ)*q := by
    rw [hz]
    linear_combination j^2 * hR'
  have hh2 : (H:ℤ)*(v*x+u*y)^2 ≤ j^2*L*q := by
    rw [hw]
    linear_combination j^2 * hS'
  have bad : ¬ (j ∣ u*x-D*v*y ∧ j ∣ v*x+u*y ∧
      (H:ℤ)*(u*x-D*v*y)^2 ≤ j^2*M*(p:ℤ)*q ∧ (H:ℤ)*(v*x+u*y)^2 ≤ j^2*L*q) :=
    of_decide_eq_false (by simpa only [Bool.not_eq_true'] using hv)
  exact bad ⟨hfd,hgd,hh1,hh2⟩

/-- Exhaust the possible small cofactor, with the appropriate record at
each index. The list is checked for its length before using any entries. -/
private def sectionOK (p q start : ℕ) (rows : List (ℤ × ℤ × ℤ × ℕ)) : Bool :=
  ((List.range rows.length).zip rows).all fun r =>
    page p q (start + r.1) r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2

private theorem from_rows {p q a l u : ℕ} (h : l≤a ∧ a≤u)
    (rows : List (ℤ × ℤ × ℤ × ℕ))
    (ok : (decide (u<l+rows.length) && sectionOK p q l rows) = true) :
    ∃ x y j c, page p q a x y j c = true := by
  obtain ⟨hl,ht⟩ := Bool.and_eq_true _ _ |>.mp ok
  have hh := of_decide_eq_true hl
  have hi : a-l<rows.length := by omega
  let r := rows[a-l]
  refine ⟨r.1,r.2.1,r.2.2.1,r.2.2.2,?_⟩
  have hh' : (a-l,r) ∈ (List.range rows.length).zip rows := by
    refine List.mem_iff_getElem.mpr ⟨a-l,by simpa using hi,?_⟩
    simp [List.getElem_zip,r]
  have hw := List.all_eq_true.mp ht _ hh'
  dsimp only at hw
  rwa [Nat.add_sub_of_le h.1] at hw

private theorem excluded {p q : ℕ} (hq : q.Prime) (hq5 : q%8=5)
    (hp : 0 < p) (hgap : 3*p < q) (hbig : 12*p^3 < q) (hmiss : ¬ Attained p)
    (hpages : ∀ a, 0 < a → a ≤ 3*p → ∃ x y j c, page p q a x y j c = true) :
    ¬ Attained (p*q) := by
  intro hat
  obtain ⟨a,ha,ha3,hd⟩ := norm_necessary hp hgap hq hmiss hat
  obtain ⟨x,y,j,c,hok⟩ := hpages a ha ha3
  exact page_ok hq hq5 hp hbig ha ha3 hok hd

set_option maxHeartbeats 9600000 in
set_option maxRecDepth 8192 in
private theorem small : ¬ Attained 71 := by
  have hd : ∀ k m : Fin 72, 0 < m.val → m.val ≤ k.val →
      let z := 71*k.val*m.val*(71+k.val+m.val)
      z.sqrt^2 ≠ z := by decide +kernel
  rintro ⟨k,m,A,hm,hmk,hk,h⟩
  have ht := hd ⟨k,by omega⟩ ⟨m,by omega⟩ hm hmk
  dsimp only at ht
  apply ht
  rw [h,show (A^2).sqrt=A by rw [sq,Nat.sqrt_eq]]

/-- Binary powering for the Lucas primality certificate. -/
private def modPower (p b n : ℕ) : ℕ → ℕ
  | 0 => 1
  | t+1 => ((modPower p b (n/2) t)^2 * b^(n%2))%p

private theorem modPower_ok (p b n t : ℕ) (hn : n < 2^t) :
    (modPower p b n t : ZMod p) = (b:ZMod p)^n := by
  induction t generalizing n with
  | zero =>
    rw [show n=0 by simpa using hn]
    simp [modPower]
  | succ t ih =>
    have h : n/2 < 2^t := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
      (by rwa [←pow_succ])
    rw [modPower,ZMod.natCast_mod]
    push_cast
    rw [ih _ h,←pow_mul,←pow_add,show n/2*2+n%2=n by omega]

private theorem is_generator {q b n : ℕ} (hn : n < 2^44)
    (h : modPower q b n 44 = 1) : (b:ZMod q)^n = 1 := by
  rw [←modPower_ok _ _ _ _ hn, h,Nat.cast_one]

private theorem avoids_one {q b n : ℕ} (hn : n < 2^44)
    (h : modPower q b n 44 % q ≠ 1 % q) : (b:ZMod q)^n ≠ 1 := by
  rw [←modPower_ok _ _ _ _ hn,← Nat.cast_one (R:=ZMod q),Ne,ZMod.natCast_eq_natCast_iff]
  exact h

private theorem prime_238364601749 : Nat.Prime 238364601749 := by
  refine lucas_primality _ (3:ℕ) (is_generator (by decide) (by decide +kernel)) ?_
  intro r hr hd
  rw [show (238364601749:ℕ)-1 = 2*2*7*13*53*137*90187 by decide] at hd
  simp only [hr.dvd_mul] at hd
  have hh : r = 2 ∨ r = 7 ∨ r = 13 ∨ r = 53 ∨ r = 137 ∨ r = 90187 := by
    have hu : ∀ t : ℕ, t.Prime → r ∣ t → r=t := fun t ht h =>
      (Nat.dvd_prime ht).mp h |>.resolve_left hr.ne_one
    have h2 := hu 2 (by norm_num)
    have h7 := hu 7 (by norm_num)
    have h13 := hu 13 (by norm_num)
    have h53 := hu 53 (by norm_num)
    have h137 := hu 137 (by norm_num)
    have h90187 := hu 90187 (by norm_num)
    tauto
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl <;> exact avoids_one (by decide) (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_1 {a : ℕ} (h : 1 ≤ a ∧ a ≤ 12) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (43129939512,0,0,0),
    (716149,72735,-1,12),
    (1645394,20013,11,15),
    (86259879024,0,0,0),
    (96541841386,0,0,0),
    (105734712351,0,0,0),
    (48994252853,0,0,0),
    (1432298,72735,-4,24),
    (129389818536,0,0,0),
    (461031,25201,-1,27),
    (294523,36495,-4,28),
    (2604101,56597,17,30)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_13 {a : ℕ} (h : 13 ≤ a ∧ a ≤ 24) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (19578954072,0,0,0),
    (1191770,53551,-6,32),
    (456697,66696,-19,33),
    (65844843701,0,0,0),
    (1568497,56773,-6,35),
    (716149,24245,-1,36),
    (176492390288,0,0,0),
    (193083682772,0,0,0),
    (1128662,62385,-19,39),
    (207636804983,0,0,0),
    (2652029,42726,17,41),
    (26895177047,0,0,0)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_25 {a : ℕ} (h : 25 ≤ a ∧ a ≤ 36) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (215649697560,0,0,0),
    (1918417,48796,-3,43),
    (1645394,6671,11,44),
    (140376096043,0,0,0),
    (38603982466,0,0,0),
    (102713195416,0,0,0),
    (47541885046,0,0,0),
    (2450731,20984,21,48),
    (172695559088,0,0,0),
    (188709489695,0,0,0),
    (21846578514,0,0,0),
    (217949566426,0,0,0)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_37 {a : ℕ} (h : 37 ≤ a ∧ a ≤ 48) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (142219108629,0,0,0),
    (700433,58743,-37,52),
    (2134013,13462,17,53),
    (922062,25201,-4,54),
    (1425653,56167,-30,54),
    (7791815891,0,0,0),
    (85496923177,0,0,0),
    (589046,36495,-16,56),
    (51260922409,0,0,0),
    (91224569376,0,0,0),
    (63030238780,0,0,0),
    (686687,38305,-19,59)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_49 {a : ℕ} (h : 49 ≤ a ∧ a ≤ 60) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (174819626914,0,0,0),
    (716149,14547,-1,60),
    (112100122607,0,0,0),
    (39157908144,0,0,0),
    (112392292892,0,0,0),
    (159525066445,0,0,0),
    (1072760,24493,-5,63),
    (3707279,16713,53,64),
    (2207921,14258,17,64),
    (2588606,18809,22,65),
    (324961,26609,-12,65),
    (456697,33348,-19,66)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_61 {a : ℕ} (h : 61 ≤ a ∧ a ≤ 72) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (246473,23757,-10,66),
    (2651569,41948,-3,67),
    (91381843190,0,0,0),
    (131689687402,0,0,0),
    (193579878856,0,0,0),
    (2232313,48323,-25,69),
    (1397504,7733,7,69),
    (1748437,44342,-27,70),
    (178546187070,0,0,0),
    (1635303,3241,11,71),
    (0,0,0,0),
    (3092698,13439,44,72)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_73 {a : ℕ} (h : 73 ≤ a ∧ a ≤ 84) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (170337208818,0,0,0),
    (2070500,35651,46,73),
    (421077,30112,21,73),
    (188011941100,0,0,0),
    (3125287,11481,44,74),
    (132515278841,0,0,0),
    (1870335,28657,34,75),
    (178813650169,0,0,0),
    (45008585055,0,0,0),
    (61905112407,0,0,0),
    (1014813,19787,14,77),
    (3925981,3671,65,78)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_85 {a : ℕ} (h : 85 ≤ a ∧ a ≤ 96) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (1432807,35766,41,78),
    (2176007,32547,47,79),
    (3045488,23317,53,79),
    (81655959782,0,0,0),
    (234465620011,0,0,0),
    (716927,18163,11,80),
    (37070999339,0,0,0),
    (3558588,23297,68,81),
    (2358898,35877,59,82),
    (3265473,19147,55,82),
    (138464558821,0,0,0),
    (60803041961,0,0,0)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_97 {a : ℕ} (h : 97 ≤ a ∧ a ≤ 108) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (64015775111,0,0,0),
    (2431665,31078,53,84),
    (2871937,30481,62,84),
    (50009538950,0,0,0),
    (225697598413,0,0,0),
    (1406373,31789,39,86),
    (1651981,17644,21,86),
    (1097461,39342,53,86),
    (2225657,33557,56,87),
    (941855,15183,11,87),
    (2037773,29945,46,88),
    (3114371,3099,41,88)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_109 {a : ℕ} (h : 109 ≤ a ∧ a ≤ 120) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (2490451,14662,33,88),
    (214102855360,0,0,0),
    (1775177,39574,65,89),
    (230121034921,0,0,0),
    (1706970,17893,23,90),
    (11635696339,0,0,0),
    (294001,19953,14,91),
    (224677868001,0,0,0),
    (12109718870,0,0,0),
    (48364481397,0,0,0),
    (4487048,3883,85,92),
    (15367755028,0,0,0)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_121 {a : ℕ} (h : 121 ≤ a ∧ a ≤ 132) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (183354108904,0,0,0),
    (15180605419,0,0,0),
    (82661037131,0,0,0),
    (206645540014,0,0,0),
    (74438689475,0,0,0),
    (2894869,21804,53,95),
    (113560784849,0,0,0),
    (661033,17114,13,96),
    (2415187,28645,56,96),
    (1519949,39136,69,97),
    (228839397190,0,0,0),
    (186052936372,0,0,0)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_133 {a : ℕ} (h : 133 ≤ a ∧ a ≤ 144) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (144476712538,0,0,0),
    (35386339068,0,0,0),
    (413318,31651,41,98),
    (228355245113,0,0,0),
    (60693013112,0,0,0),
    (1083978,38545,66,99),
    (3980561,25312,93,100),
    (188720632940,0,0,0),
    (2979154,22765,59,101),
    (142,0,0,0),
    (3562244,13501,61,101),
    (178353155009,0,0,0)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_145 {a : ℕ} (h : 145 ≤ a ∧ a ≤ 156) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (143180223395,0,0,0),
    (1184751,25873,35,102),
    (925570,33591,53,103),
    (210396843094,0,0,0),
    (2716309,17145,44,103),
    (221951949735,0,0,0),
    (114277318823,0,0,0),
    (767062,23747,28,104),
    (1727339,30889,56,105),
    (98639501155,0,0,0),
    (202449082668,0,0,0),
    (3665714,32015,104,106)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_157 {a : ℕ} (h : 157 ≤ a ∧ a ≤ 168) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (714923,20080,21,106),
    (222389208213,0,0,0),
    (3117117,5111,42,107),
    (4494645,2282,85,107),
    (2871629,33371,88,107),
    (4639047,13439,99,108),
    (22392961424,0,0,0),
    (733879,14828,13,108),
    (139491741094,0,0,0),
    (23710297548,0,0,0),
    (1335487,10532,13,109),
    (84334110528,0,0,0)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_169 {a : ℕ} (h : 169 ≤ a ∧ a ≤ 180) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (173352201114,0,0,0),
    (39480892815,0,0,0),
    (43653309901,0,0,0),
    (96347702197,0,0,0),
    (216473228554,0,0,0),
    (119994016054,0,0,0),
    (10304458535,0,0,0),
    (920279,13424,13,112),
    (68068968078,0,0,0),
    (3846941,11420,69,113),
    (2096035,20574,41,113),
    (149038174379,0,0,0)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_181 {a : ℕ} (h : 181 ≤ a ∧ a ≤ 192) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (2257504,5481,23,114),
    (326654,19939,22,114),
    (129052511269,0,0,0),
    (201231362039,0,0,0),
    (238285475997,0,0,0),
    (7044603630,0,0,0),
    (40792915438,0,0,0),
    (58692107750,0,0,0),
    (1859606,19079,35,116),
    (1635495,36106,85,117),
    (2471975,24932,61,117),
    (421077,18820,21,117)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_193 {a : ℕ} (h : 193 ≤ a ∧ a ≤ 204) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (13883024388,0,0,0),
    (137127,24583,35,118),
    (2579094,26599,69,118),
    (168351247219,0,0,0),
    (3012947,10041,44,119),
    (122483939673,0,0,0),
    (3711733336,0,0,0),
    (4414764,19319,104,120),
    (122148365454,0,0,0),
    (3031192,25607,78,120),
    (117626505301,0,0,0),
    (2873938661,0,0,0)] (by decide +kernel)

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private theorem block_238364601749_205 {a : ℕ} (h : 205 ≤ a ∧ a ≤ 213) :
    ∃ x y j c, page 71 238364601749 a x y j c = true := by
  exact from_rows h [
    (1298186,38801,99,121),
    (235107999346,0,0,0),
    (5377813,21184,149,122),
    (175056026326,0,0,0),
    (4403339,7664,85,122),
    (217507331860,0,0,0),
    (224523784059,0,0,0),
    (181997656991,0,0,0),
    (145865507108,0,0,0)] (by decide +kernel)

theorem missing_238364601749 : ¬ Attained (71*238364601749) := by
  refine excluded prime_238364601749 (by decide) (by decide) (by decide) (by decide) small ?_
  intro a ha hu
  by_cases h12 : a ≤ 12
  · exact block_238364601749_1 (by omega)
  by_cases h24 : a ≤ 24
  · exact block_238364601749_13 (by omega)
  by_cases h36 : a ≤ 36
  · exact block_238364601749_25 (by omega)
  by_cases h48 : a ≤ 48
  · exact block_238364601749_37 (by omega)
  by_cases h60 : a ≤ 60
  · exact block_238364601749_49 (by omega)
  by_cases h72 : a ≤ 72
  · exact block_238364601749_61 (by omega)
  by_cases h84 : a ≤ 84
  · exact block_238364601749_73 (by omega)
  by_cases h96 : a ≤ 96
  · exact block_238364601749_85 (by omega)
  by_cases h108 : a ≤ 108
  · exact block_238364601749_97 (by omega)
  by_cases h120 : a ≤ 120
  · exact block_238364601749_109 (by omega)
  by_cases h132 : a ≤ 132
  · exact block_238364601749_121 (by omega)
  by_cases h144 : a ≤ 144
  · exact block_238364601749_133 (by omega)
  by_cases h156 : a ≤ 156
  · exact block_238364601749_145 (by omega)
  by_cases h168 : a ≤ 168
  · exact block_238364601749_157 (by omega)
  by_cases h180 : a ≤ 180
  · exact block_238364601749_169 (by omega)
  by_cases h192 : a ≤ 192
  · exact block_238364601749_181 (by omega)
  by_cases h204 : a ≤ 204
  · exact block_238364601749_193 (by omega)
  exact block_238364601749_205 (by omega)

end TangentTest

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a401194.main) := by
  intro h
  have hh := (h (71*238364601749)).mp TangentTest.missing_238364601749
  rcases hh with hh | ⟨hp,_⟩ | ⟨p,_,_,hp,_⟩
  · omega
  · have hd : 71 ∣ 71*238364601749 := dvd_mul_right _ _
    rcases (Nat.dvd_prime hp).mp hd with hh|hh <;> omega
  · omega
