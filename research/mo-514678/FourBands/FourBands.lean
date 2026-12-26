import Mathlib

/-!
# Four quadratic stopping rules for a square-discriminant ordering

A partial construction for the unsigned outer layer of MathOverflow 514678.
Valdemar1703 with Codex, December 2026.

The required endpoints and modulus come from @NickPlaysCrypto's scale-32
reduction, and the increasing triples are adapted from @Qwert-ly's R3.
The four choices of cutoffs, the two detours and the joins are given here.
See README.md for the connection to the original question.
-/

namespace FourBands

def Turn (x y z : ℤ) : Prop :=
  IsSquare (y^2 - 4*x*z) ∨ IsSquare (y^2 + 4*x*z)

def Legal : List ℤ → Prop
  | x :: y :: z :: l => Turn x y z ∧ Legal (y :: z :: l)
  | _ => True

theorem put {x y z : ℤ} {l : List ℤ} (h : Turn x y z) (hl : Legal (y :: z :: l)) :
    Legal (x :: y :: z :: l) := by
  rw [Legal]
  exact ⟨h, hl⟩

def row (d q : ℤ) : List ℤ := [2*d*q, d*(q+4), d*(q+2)]

def run (d q : ℤ) (k : ℕ) : List ℤ :=
  (List.range (k+1)).flatMap fun i : ℕ => row d (q+6*i)

theorem run_zero (d q : ℤ) : run d q 0 = row d q := by
  simp [run, List.range_succ]

theorem run_more (d q : ℤ) (k : ℕ) :
    run d q (k+1) = run d q k ++ row d (q+6*(k+1:ℕ)) := by
  conv_lhs => unfold run; rw [List.range_succ, List.flatMap_append]
  simp [run]

theorem run_length (d q : ℤ) (k : ℕ) : (run d q k).length = 3*(k+1) := by
  induction k with
  | zero => rw [run_zero]; rfl
  | succ k ih => rw [run_more, List.length_append, ih]; simp [row]; omega

theorem run_first (d q : ℤ) (k : ℕ) :
    ∃ l, run d q k = 2*d*q :: d*(q+4) :: l := by
  induction k with
  | zero => rw [run_zero]; exact ⟨_, rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    rw [run_more, hl]
    exact ⟨_, rfl⟩

theorem legal_row (d q : ℤ) {t : List ℤ}
    (h : Legal (row d (q+6) ++ t)) :
    Legal (row d q ++ (row d (q+6) ++ t)) := by
  apply put
  · right
    exact ⟨d*(3*q+4), by ring⟩
  apply put
  · right
    exact ⟨d*(3*q+14), by ring⟩
  apply put
  · left
    exact ⟨8*d, by ring⟩
  exact h

theorem legal_run (d q : ℤ) (k : ℕ) {t : List ℤ}
    (h : Legal (row d (q+6*k) ++ t)) : Legal (run d q k ++ t) := by
  induction k generalizing t with
  | zero => rw [run_zero]; simpa using h
  | succ k ih =>
    rw [run_more, List.append_assoc]
    have eq : q+6*((k+1:ℕ):ℤ) = q+6*k+6 := by push_cast; ring
    rw [eq]
    apply ih
    apply legal_row
    rw [eq] at h
    exact h

theorem join1 (m : ℕ) {l : List ℤ}
    (h : Legal (run 1 61 m ++ l)) :
    Legal ([8,4,24,35,9] ++ (run 1 61 m ++ l)) := by
  obtain ⟨r, hr⟩ := run_first 1 61 m
  rw [hr] at h ⊢
  apply put
  · right
    exact ⟨28, by norm_num⟩
  apply put
  · left
    exact ⟨4, by norm_num⟩
  apply put
  · left
    exact ⟨19, by norm_num⟩
  apply put
  · right
    exact ⟨131, by norm_num⟩
  apply put
  · left
    exact ⟨112, by norm_num⟩
  exact h

theorem join2 (m : ℕ) {l : List ℤ}
    (h : Legal (run 2 61 m ++ l)) :
    Legal ([2,1,15,36,132,112] ++ (run 2 61 m ++ l)) := by
  obtain ⟨r, hr⟩ := run_first 2 61 m
  rw [hr] at h ⊢
  apply put
  · right
    exact ⟨11, by norm_num⟩
  apply put
  · left
    exact ⟨9, by norm_num⟩
  apply put
  · right
    exact ⟨96, by norm_num⟩
  apply put
  · left
    exact ⟨36, by norm_num⟩
  apply put
  · right
    exact ⟨376, by norm_num⟩
  apply put
  · left
    exact ⟨36, by norm_num⟩
  exact h

theorem join4 (m : ℕ) {l : List ℤ}
    (h : Legal (run 4 49 m ++ l)) :
    Legal ([10,88,18,31,20,84,104,188,180] ++ (run 4 49 m ++ l)) := by
  obtain ⟨r, hr⟩ := run_first 4 49 m
  rw [hr] at h ⊢
  apply put
  · right
    exact ⟨92, by norm_num⟩
  apply put
  · right
    exact ⟨106, by norm_num⟩
  apply put
  · right
    exact ⟨49, by norm_num⟩
  apply put
  · right
    exact ⟨104, by norm_num⟩
  apply put
  · right
    exact ⟨124, by norm_num⟩
  apply put
  · right
    exact ⟨272, by norm_num⟩
  apply put
  · right
    exact ⟨332, by norm_num⟩
  apply put
  · right
    exact ⟨572, by norm_num⟩
  apply put
  · left
    exact ⟨32, by norm_num⟩
  exact h

theorem join8 (m : ℕ) {l : List ℤ}
    (h : Legal (run 8 37 m ++ l)) :
    Legal ([40,48,216,120,50,280,264] ++ (run 8 37 m ++ l)) := by
  obtain ⟨r, hr⟩ := run_first 8 37 m
  rw [hr] at h ⊢
  apply put
  · right
    exact ⟨192, by norm_num⟩
  apply put
  · right
    exact ⟨264, by norm_num⟩
  apply put
  · right
    exact ⟨240, by norm_num⟩
  apply put
  · right
    exact ⟨370, by norm_num⟩
  apply put
  · left
    exact ⟨160, by norm_num⟩
  apply put
  · right
    exact ⟨856, by norm_num⟩
  apply put
  · left
    exact ⟨64, by norm_num⟩
  exact h

theorem finish : Legal [16,6,45,66,17,25,78] := by
  apply put
  · right
    exact ⟨54, by norm_num⟩
  apply put
  · left
    exact ⟨21, by norm_num⟩
  apply put
  · left
    exact ⟨36, by norm_num⟩
  apply put
  · right
    exact ⟨83, by norm_num⟩
  apply put
  · right
    exact ⟨77, by norm_num⟩
  trivial

theorem cap1 (a : ℕ) {l : List ℤ} (hsq : IsSquare (64+6*(a:ℤ)))
    (h : Legal (2 :: 1 :: l)) :
    Legal (run 1 61 a ++ (2 :: 1 :: l)) := by
  obtain ⟨s, hs⟩ := hsq
  apply legal_run
  apply put
  · right
    exact ⟨3*(61+6*(a:ℤ))+4, by ring⟩
  apply put
  · right
    exact ⟨67+6*(a:ℤ), by ring⟩
  apply put
  · right
    exact ⟨2*s, by linear_combination 4*hs⟩
  exact h

theorem cap2 (b : ℕ) {l : List ℤ} (hsq : IsSquare (29241+10560*(b:ℤ)))
    (h : Legal (10 :: 88 :: l)) :
    Legal (run 2 61 (14+9*b) ++ ([604+216*(b:ℤ),272+96*(b:ℤ),332+120*(b:ℤ)] ++ (10 :: 88 :: l))) := by
  obtain ⟨s, hs⟩ := hsq
  apply legal_run
  apply put
  · right
    exact ⟨2*(3*(145+54*(b:ℤ))+4), by push_cast; ring⟩
  apply put
  · right
    exact ⟨2*(3*(145+54*(b:ℤ))+14), by push_cast; ring⟩
  apply put
  · left
    exact ⟨212+72*(b:ℤ), by push_cast; ring⟩
  apply put
  · right
    exact ⟨936+336*(b:ℤ), by ring⟩
  apply put
  · right
    exact ⟨348+120*(b:ℤ), by ring⟩
  apply put
  · right
    exact ⟨2*s, by linear_combination 4*hs⟩
  exact h

theorem cap4 (c : ℕ) {l : List ℤ} (hsq : IsSquare (784+90*(c:ℤ)))
    (h : Legal (40 :: 48 :: l)) :
    Legal (run 4 49 c ++ ([49+6*(c:ℤ),253+30*(c:ℤ)] ++ (40 :: 48 :: l))) := by
  obtain ⟨s, hs⟩ := hsq
  apply legal_run
  apply put
  · right
    exact ⟨4*(3*(49+6*(c:ℤ))+4), by ring⟩
  apply put
  · left
    exact ⟨8, by ring⟩
  apply put
  · right
    exact ⟨457+54*(c:ℤ), by ring⟩
  apply put
  · left
    exact ⟨237+30*(c:ℤ), by ring⟩
  apply put
  · right
    exact ⟨8*s, by linear_combination 64*hs⟩
  exact h

theorem cap8 (d : ℕ) {l : List ℤ} (hsq : IsSquare (121+18*(d:ℤ)))
    (h : Legal (16 :: 6 :: l)) :
    Legal (run 8 37 d ++ (16 :: 6 :: l)) := by
  obtain ⟨s, hs⟩ := hsq
  apply legal_run
  apply put
  · right
    exact ⟨8*(3*(37+6*(d:ℤ))+4), by ring⟩
  apply put
  · right
    exact ⟨8*(43+6*(d:ℤ)), by ring⟩
  apply put
  · right
    exact ⟨8*s, by linear_combination 64*hs⟩
  exact h

def word (a b c d : ℕ) : List ℤ :=
  [8,4,24,35,9] ++ (run 1 61 a ++
    ([2,1,15,36,132,112] ++ (run 2 61 (14+9*b) ++
      ([604+216*(b:ℤ),272+96*(b:ℤ),332+120*(b:ℤ)] ++
        ([10,88,18,31,20,84,104,188,180] ++ (run 4 49 c ++
          ([49+6*(c:ℤ),253+30*(c:ℤ)] ++
            ([40,48,216,120,50,280,264] ++ (run 8 37 d ++
              [16,6,45,66,17,25,78])))))))))

theorem word_length (a b c d : ℕ) :
    (word a b c d).length = 93+3*a+27*b+3*c+3*d := by
  simp [word, run_length]
  omega

theorem word_legal {a b c d : ℕ}
    (sa : IsSquare (64+6*(a:ℤ))) (sb : IsSquare (29241+10560*(b:ℤ)))
    (sc : IsSquare (784+90*(c:ℤ))) (sd : IsSquare (121+18*(d:ℤ))) :
    Legal (word a b c d) := by
  unfold word
  apply join1
  apply cap1 _ sa
  have h8 := cap8 d sd (l := [45,66,17,25,78]) finish
  have h4 := cap4 c sc (join8 d h8)
  have h2 := cap2 b sb (join4 c h4)
  exact join2 (14+9*b) h2

theorem mem_run {x d q : ℤ} {k : ℕ} (h : x ∈ run d q k) :
    ∃ i : ℕ, i ≤ k ∧ (x = 2*d*(q+6*i) ∨ x = d*(q+6*i+4) ∨ x = d*(q+6*i+2)) := by
  simpa [run, row, List.mem_flatMap, Nat.lt_succ_iff] using h

theorem run_nodup (d q : ℤ) (k : ℕ) (hd : 0 < d) (odd : q % 2 = 1) :
    (run d q k).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    simp only [row, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, not_false_eq_true, and_true]
    rw [show 2*d*(q+6*i)=d*(2*(q+6*i)) by ring]
    simp only [mul_right_inj' hd.ne']
    omega
  · apply (List.nodup_range (n:=k+1)).pairwise_of_forall_ne
    intro i _ j _ hij
    change List.Disjoint (row d (q+6*i)) (row d (q+6*j))
    simp only [List.disjoint_iff_ne, row, List.mem_cons, List.not_mem_nil, or_false]
    rw [show 2*d*(q+6*i)=d*(2*(q+6*i)) by ring,
        show 2*d*(q+6*j)=d*(2*(q+6*j)) by ring]
    rintro x (rfl|rfl|rfl) y (rfl|rfl|rfl) <;> rw [Ne, mul_right_inj' hd.ne'] <;> omega

def fixed : List ℤ :=
  [8,4,24,35,9] ++
  [2,1,15,36,132,112] ++
  [10,88,18,31,20,84,104,188,180] ++
  [40,48,216,120,50,280,264] ++
  [16,6,45,66,17,25,78]

def extra (b c : ℕ) : List ℤ :=
  [604+216*(b:ℤ),272+96*(b:ℤ),332+120*(b:ℤ)] ++
  [49+6*(c:ℤ),253+30*(c:ℤ)]

def ordinary (a b c d : ℕ) : List ℤ :=
  run 1 61 a ++ (run 2 61 (14+9*b) ++ (run 4 49 c ++ run 8 37 d))

theorem reorder (a b c d : ℕ) :
    (word a b c d).Perm (fixed ++ (extra b c ++ ordinary a b c d)) := by
  apply List.perm_iff_count.mpr
  intro x
  simp only [word, fixed, extra, ordinary, List.count_append]
  ac_rfl

theorem ordinary_nodup (a b c d : ℕ) : (ordinary a b c d).Nodup := by
  simp only [ordinary, List.nodup_append', List.disjoint_left]
  refine ⟨run_nodup _ _ _ (by decide) (by decide), ⟨run_nodup _ _ _ (by decide) (by decide),
    ⟨run_nodup _ _ _ (by decide) (by decide), run_nodup _ _ _ (by decide) (by decide), ?_⟩,
    ?_⟩, ?_⟩
  · intro x h g
    obtain ⟨i, _, hi⟩ := mem_run h
    obtain ⟨j, _, hj⟩ := mem_run g
    omega
  · intro x h g
    obtain ⟨i, _, hi⟩ := mem_run h
    simp only [List.mem_append] at g
    rcases g with g|g <;> obtain ⟨j, _, hj⟩ := mem_run g <;> omega
  · intro x h g
    obtain ⟨i, _, hi⟩ := mem_run h
    simp only [List.mem_append] at g
    rcases g with g|g|g <;> obtain ⟨j, _, hj⟩ := mem_run g <;> omega

theorem fixed_static : fixed.Nodup ∧ ∀ x ∈ fixed,
    (1 ≤ x ∧ x ≤ 280 ∧ ¬ (32:ℤ) ∣ x) ∧
    (x ≠ 272 ∧ (x < 49 ∨ x%6 ≠ 1)) ∧
    (x < 122 ∨ x%12 ≠ 2) ∧ (x < 65 ∨ x%6 ≠ 5) ∧ (x < 63 ∨ x%6 ≠ 3) ∧
    (x < 244 ∨ x%24 ≠ 4) ∧ (x < 130 ∨ x%12 ≠ 10) ∧ (x < 126 ∨ x%12 ≠ 6) ∧
    (x < 212 ∨ x%24 ≠ 20) ∧ (x < 204 ∨ x%24 ≠ 12) := by
  decide +kernel

theorem fixed_disjoint (a b c d : ℕ) :
    fixed.Disjoint (extra b c ++ ordinary a b c d) := by
  apply List.disjoint_left.mpr
  intro x hx h
  obtain ⟨⟨_,ub,_⟩, ⟨h0,h1⟩, r1,r2,r3,r4,r5,r6,r7,r8⟩ := fixed_static.2 x hx
  simp only [ordinary, List.mem_append] at h
  rcases h with h | h | h | h | h
  · clear * - ub h0 h1 h
    simp [extra] at h
    omega
  · obtain ⟨i, _, hi⟩ := mem_run h
    clear * - hi r1 r2 r3
    omega
  · obtain ⟨i, _, hi⟩ := mem_run h
    clear * - hi r4 r5 r6
    omega
  · obtain ⟨i, _, hi⟩ := mem_run h
    clear * - hi ub r7 r8
    omega
  · obtain ⟨i, _, hi⟩ := mem_run h
    clear * - hi ub
    omega

theorem extra_disjoint (a b c d : ℕ) (sep : c < 5+5*b) :
    (extra b c).Disjoint (ordinary a b c d) := by
  apply List.disjoint_left.mpr
  intro x hx h
  simp [extra] at hx
  simp only [ordinary, List.mem_append] at h
  rcases h with h|h|h|h <;> obtain ⟨i, hi, he⟩ := mem_run h <;> omega

theorem word_nodup {a b c d : ℕ} (sep : c < 5+5*b) :
    (word a b c d).Nodup := by
  rw [(reorder ..).nodup_iff, List.nodup_append', List.nodup_append']
  refine ⟨fixed_static.1, ⟨?_, ordinary_nodup .., extra_disjoint _ _ _ _ sep⟩, fixed_disjoint ..⟩
  simp [extra]
  omega

theorem word_bound {n a b c d : ℕ}
    (na : 122+12*a ≤ n) (nb : 604+216*b ≤ n)
    (nc : 392+48*c ≤ n) (nd : 592+96*d ≤ n) :
    ∀ x ∈ word a b c d, 1 ≤ x ∧ x ≤ n ∧ ¬ (32:ℤ) ∣ x := by
  intro x hx
  rw [(reorder ..).mem_iff] at hx
  simp only [ordinary, List.mem_append] at hx
  rcases hx with h|h|h|h|h|h
  · have := (fixed_static.2 x h).1
    omega
  · simp [extra] at h
    omega
  all_goals
    obtain ⟨i, hi, he⟩ := mem_run h
    omega

theorem root1 (t : ℕ) (ht : 8 ≤ t) :
    ∃ x i : ℕ, x ≤ t ∧ t < x+4 ∧ x*x = 64+6*i := by
  let m := (t-8)/6
  have low : 8+6*m ≤ t := by unfold m; omega
  have high : t < 14+6*m := by unfold m; omega
  by_cases h0 : t < 10+6*m
  · refine ⟨8+6*m, 0+16*m+6*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  refine ⟨10+6*m, 6+20*m+6*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring

theorem root2 (t : ℕ) (ht : 171 ≤ t) :
    ∃ x i : ℕ, x ≤ t ∧ t < x+1398 ∧ x*x = 29241+10560*i := by
  let m := (t-171)/5280
  have low : 171+5280*m ≤ t := by unfold m; omega
  have high : t < 5451+5280*m := by unfold m; omega
  by_cases h0 : t < 501+5280*m
  · refine ⟨171+5280*m, 0+171*m+2640*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  by_cases h1 : t < 1611+5280*m
  · refine ⟨501+5280*m, 21+501*m+2640*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  by_cases h2 : t < 1941+5280*m
  · refine ⟨1611+5280*m, 243+1611*m+2640*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  by_cases h3 : t < 3339+5280*m
  · refine ⟨1941+5280*m, 354+1941*m+2640*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  by_cases h4 : t < 3669+5280*m
  · refine ⟨3339+5280*m, 1053+3339*m+2640*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  by_cases h5 : t < 4779+5280*m
  · refine ⟨3669+5280*m, 1272+3669*m+2640*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  by_cases h6 : t < 5109+5280*m
  · refine ⟨4779+5280*m, 2160+4779*m+2640*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  refine ⟨5109+5280*m, 2469+5109*m+2640*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring

theorem root4 (t : ℕ) (ht : 28 ≤ t) :
    ∃ x i : ℕ, x ≤ t ∧ t < x+34 ∧ x*x = 784+90*i := by
  let m := (t-28)/90
  have low : 28+90*m ≤ t := by unfold m; omega
  have high : t < 118+90*m := by unfold m; omega
  by_cases h0 : t < 62+90*m
  · refine ⟨28+90*m, 0+56*m+90*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  by_cases h1 : t < 82+90*m
  · refine ⟨62+90*m, 34+124*m+90*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  by_cases h2 : t < 98+90*m
  · refine ⟨82+90*m, 66+164*m+90*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  refine ⟨98+90*m, 98+196*m+90*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring

theorem root8 (t : ℕ) (ht : 11 ≤ t) :
    ∃ x i : ℕ, x ≤ t ∧ t < x+14 ∧ x*x = 121+18*i := by
  let m := (t-11)/18
  have low : 11+18*m ≤ t := by unfold m; omega
  have high : t < 29+18*m := by unfold m; omega
  by_cases h0 : t < 25+18*m
  · refine ⟨11+18*m, 0+22*m+18*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring
  refine ⟨25+18*m, 28+50*m+18*m^2, ?_, ?_, ?_⟩ <;> first | omega | ring

/-- Convert a bound on a gap between admissible roots to a loss of labels. -/
theorem square_gap {x t g : ℕ} (ht : x ≤ t) (hg : t < x+g) :
    (t+1)*(t+1) ≤ x*x + 2*g*(t+1) := by
  have h := Nat.mul_le_mul (show t+1-x ≤ g by omega)
    (show t+1+x ≤ 2*(t+1) by omega)
  rw [Nat.sub_mul] at h
  nlinarith [Nat.sub_le_iff_le_add.mp h]

theorem cut1 (n r : ℕ) (hn : 960 < n) (hr : 32 ≤ r) (hrn : n < r*r) :
    ∃ a : ℕ, IsSquare (64+6*(a:ℤ)) ∧ 122+12*a ≤ n ∧
      n ≤ 122+12*a+12*r ∧ n ≤ 5*(93+3*a) := by
  let t := (n/2+3).sqrt
  have ht : 8 ≤ t := Nat.le_sqrt.mpr (by omega)
  obtain ⟨x,a,xt,tx,eq⟩ := root1 t ht
  have lo : t*t ≤ n/2+3 := Nat.sqrt_le _
  have hi : n/2+3 < (t+1)*(t+1) := Nat.lt_succ_sqrt _
  have hxt := Nat.mul_self_le_mul_self xt
  have gap := square_gap xt tx
  have rate : 4*(t+1) ≤ 3*r := by
    have e : 4*t < 3*r-3 := by
      rw [← Nat.mul_self_lt_mul_self_iff]
      have h := Nat.mul_le_mul_left r hr
      have u : (3*r-3)*(3*r-3)+18*r = 9*r*r+9 := by
        zify [show 3 ≤ 3*r by omega]
        ring
      have hh : 2*(t*t) ≤ n+6 := by omega
      linarith only [h, u, hh, hr, hrn]
    omega
  refine ⟨a, ⟨x, by exact_mod_cast eq.symm⟩, by omega, by omega, ?_⟩
  have ht' := Nat.mul_self_le_mul_self (show t+1 ≤ x+4 by omega)
  have aux : 32*x ≤ x*x+256 := by
    zify
    nlinarith [sq_nonneg ((x:ℤ)-16)]
  have hh : n+6 < 2*((t+1)*(t+1)) := by omega
  linarith only [hh, ht', eq, aux]

theorem cut2 (n r : ℕ) (hn : 960 < n) (hrn : n < r*r) :
    ∃ b : ℕ, IsSquare (29241+10560*(b:ℤ)) ∧ 604+216*b ≤ n ∧
      n ≤ 604+216*b+401*r := by
  let t := ((440*n-2591)/9).sqrt
  have ht : 171 ≤ t := Nat.le_sqrt.mpr (by omega)
  obtain ⟨x,b,xt,tx,eq⟩ := root2 t ht
  have lo : t*t ≤ (440*n-2591)/9 := Nat.sqrt_le _
  have hi : (440*n-2591)/9 < (t+1)*(t+1) := Nat.lt_succ_sqrt _
  have hxt := Nat.mul_self_le_mul_self xt
  have gap := square_gap xt tx
  have rate : t < 7*r := by
    rw [← Nat.mul_self_lt_mul_self_iff]
    have h : 9*(t*t) ≤ 440*n := by omega
    linarith only [h, hrn, hn]
  exact ⟨b, ⟨x, by exact_mod_cast eq.symm⟩, by omega, by omega⟩

theorem cut4 (n r b : ℕ) (hn : 960 < n) (hr : 32 ≤ r) (hrn : n < r*r)
    (hb : n ≤ 604+216*b+401*r) :
    ∃ c : ℕ, IsSquare (784+90*(c:ℤ)) ∧ 392+48*c ≤ n ∧
      c < 5+5*b ∧ n ≤ 392+48*c+456*r+20 := by
  let m := min n (584+240*b)
  have lower : 584 ≤ m := by unfold m; omega
  have inter : n ≤ m + 401*r+20 := by unfold m; omega
  have upper : m ≤ n := min_le_left _ _
  have sep : m ≤ 584+240*b := min_le_right _ _
  let t := (15*m/8+49).sqrt
  have ht : 28 ≤ t := Nat.le_sqrt.mpr (by omega)
  obtain ⟨x,c,xt,tx,eq⟩ := root4 t ht
  have lo : t*t ≤ 15*m/8+49 := Nat.sqrt_le _
  have hi : 15*m/8+49 < (t+1)*(t+1) := Nat.lt_succ_sqrt _
  have hxt := Nat.mul_self_le_mul_self xt
  have gap := square_gap xt tx
  have rate : 2*t < 3*r-1 := by
    rw [← Nat.mul_self_lt_mul_self_iff]
    have h : 8*(t*t) ≤ 15*n+392 := by omega
    have e : (3*r-1)*(3*r-1)+6*r = 9*r*r+1 := by
      zify [show 1 ≤ 3*r by omega]
      ring
    linarith only [h, hrn, hr, e, Nat.mul_le_mul_left r hr]
  exact ⟨c, ⟨x, by exact_mod_cast eq.symm⟩, by omega, by omega, by omega⟩

theorem cut8 (n r : ℕ) (hn : 960 < n) (hr : 32 ≤ r) (hrn : n < r*r) :
    ∃ d : ℕ, IsSquare (121+18*(d:ℤ)) ∧ 592+96*d ≤ n ∧
      n ≤ 592+96*d+75*r := by
  let t := (3*n/16+10).sqrt
  have ht : 11 ≤ t := Nat.le_sqrt.mpr (by omega)
  obtain ⟨x,d,xt,tx,eq⟩ := root8 t ht
  have lo : t*t ≤ 3*n/16+10 := Nat.sqrt_le _
  have hi : 3*n/16+10 < (t+1)*(t+1) := Nat.lt_succ_sqrt _
  have hxt := Nat.mul_self_le_mul_self xt
  have gap := square_gap xt tx
  have rate : 2*t < r-1 := by
    rw [← Nat.mul_self_lt_mul_self_iff]
    have h : 16*(t*t) ≤ 3*n+160 := by omega
    have e : (r-1)*(r-1)+2*r = r*r+1 := by
      zify [show 1 ≤ r by omega]
      ring
    linarith only [h, hrn, hr, e, Nat.mul_le_mul_left r hr]
  exact ⟨d, ⟨x, by exact_mod_cast eq.symm⟩, by omega, by omega⟩

theorem choose_indices (n : ℕ) (hn : 960 < n) :
    ∃ a b c d : ℕ,
      IsSquare (64+6*(a:ℤ)) ∧ IsSquare (29241+10560*(b:ℤ)) ∧
      IsSquare (784+90*(c:ℤ)) ∧ IsSquare (121+18*(d:ℤ)) ∧
      122+12*a ≤ n ∧ 604+216*b ≤ n ∧ 392+48*c ≤ n ∧ 592+96*d ≤ n ∧ c < 5+5*b ∧
      n ≤ 5*(93+3*a+27*b+3*c+3*d) ∧
      15*n ≤ 32*(93+3*a+27*b+3*c+3*d + 89*n.sqrt) := by
  let r := n.sqrt+1
  have hr : 32 ≤ r := by
    have e : 31 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
    omega
  have hrn : n < r*r := Nat.lt_succ_sqrt _
  obtain ⟨a,sa,ha,la,ua⟩ := cut1 n r hn hr hrn
  obtain ⟨b,sb,hb,lb⟩ := cut2 n r hn hrn
  obtain ⟨c,sc,hc,hsep,lc⟩ := cut4 n r b hn hr hrn lb
  obtain ⟨d,sd,hd,ld⟩ := cut8 n r hn hr hrn
  exact ⟨a,b,c,d,sa,sb,sc,sd,ha,hb,hc,hd,hsep,by omega,by omega⟩

theorem word_ends (a b c d : ℕ) :
    ∃ l : List ℤ, word a b c d = [8,4] ++ l ++ [25,78] := by
  refine ⟨[24,35,9] ++ run 1 61 a ++ [2,1,15,36,132,112] ++ run 2 61 (14+9*b) ++
      [604+216*(b:ℤ),272+96*(b:ℤ),332+120*(b:ℤ)] ++
      [10,88,18,31,20,84,104,188,180] ++ run 4 49 c ++ [49+6*(c:ℤ),253+30*(c:ℤ)] ++
      [40,48,216,120,50,280,264] ++ run 8 37 d ++ [16,6,45,66,17], ?_⟩
  simp only [word, List.append_assoc, List.cons_append, List.nil_append]

theorem anchored_list (n : ℕ) (hn : 960 < n) :
    ∃ L : List ℤ, (∃ l, L = [8,4] ++ l ++ [25,78]) ∧ L.Nodup ∧
      (∀ x ∈ L, 1 ≤ x ∧ x ≤ n ∧ ¬ (32:ℤ) ∣ x) ∧ Legal L ∧
      n ≤ 5*L.length ∧ 15*n ≤ 32*(L.length + 89*n.sqrt) := by
  obtain ⟨a,b,c,d,sa,sb,sc,sd,ha,hb,hc,hd,hsep,lb,ub⟩ := choose_indices n hn
  refine ⟨word a b c d, word_ends .., word_nodup hsep,
    word_bound ha hb hc hd, word_legal sa sb sc sd, ?_⟩
  rw [word_length]
  exact ⟨lb,ub⟩

def atPos (L : List ℤ) (i : ℕ) : ℤ := L[i]?.getD 0

theorem atPos_eq {L : List ℤ} {i : ℕ} (h : i < L.length) :
    atPos L i = L[i] := by
  simp [atPos, List.getElem?_eq_getElem h]

theorem legal_nth {L : List ℤ} (h : Legal L) (i : ℕ) (hi : i+2 < L.length) :
    Turn (atPos L i) (atPos L (i+1)) (atPos L (i+2)) := by
  induction i generalizing L with
  | zero =>
    match L with
    | x :: y :: z :: l => rw [Legal] at h; exact h.1
    | [] | [_] | [_,_] => simp at hi
  | succ i ih =>
    match L with
    | x :: y :: z :: l =>
      rw [Legal] at h
      have hh := ih h.2 (by simpa using hi)
      simpa only [atPos, List.getElem?_cons_succ] using hh
    | [] | [_] | [_,_] => simp at hi

theorem last_two (A : List ℤ) :
    atPos (A ++ [25,78]) ((A ++ [25,78]).length-2) = 25 ∧
    atPos (A ++ [25,78]) ((A ++ [25,78]).length-1) = 78 := by
  have e : (A ++ [25,78]).length = A.length + 2 := by simp
  rw [e, Nat.add_sub_cancel, show A.length+2-1 = A.length+1 by omega]
  simp [atPos]

/-- Every size admits a single path with the required endpoints. It contains at least
    a fifth of the entire interval, and at least 15n/32 minus 89 times the square root
    of n. A path through every nonmultiple of 32 would settle the full outer layer. -/
theorem long_path (n : ℕ) (hn : 960 < n) :
    ∃ (m : ℕ) (v : ℕ → ℤ),
      n ≤ 5*m ∧ 15*n ≤ 32*(m + 89*n.sqrt) ∧
      v 0 = 8 ∧ v 1 = 4 ∧ v (m-2) = 25 ∧ v (m-1) = 78 ∧
      Set.InjOn v (Set.Iio m) ∧
      (∀ i < m, 1 ≤ v i ∧ v i ≤ n ∧ ¬ (32:ℤ) ∣ v i) ∧
      ∀ i, i+2 < m →
        (IsSquare (v (i+1)^2 - 4*v i*v (i+2)) ∨ IsSquare (v (i+1)^2 + 4*v i*v (i+2))) := by
  obtain ⟨L, ⟨l,hl⟩, nd, bounds, turns, frac, asymp⟩ := anchored_list n hn
  have en : atPos L (L.length-2) = 25 ∧ atPos L (L.length-1) = 78 := by
    rw [hl]
    exact last_two _
  refine ⟨L.length, atPos L, frac, asymp, ?_, ?_, en.1, en.2, ?_, ?_, legal_nth turns⟩
  · rw [hl]; rfl
  · rw [hl]; rfl
  · intro i hi j hj h
    change i < L.length at hi
    change j < L.length at hj
    rw [atPos_eq hi, atPos_eq hj] at h
    have e : (⟨i,hi⟩ : Fin L.length) = ⟨j,hj⟩ :=
      List.nodup_iff_injective_get.mp nd h
    exact congrArg Fin.val e
  · intro i hi
    rw [atPos_eq hi]
    exact bounds _ (List.getElem_mem hi)

end FourBands

#print axioms FourBands.long_path
