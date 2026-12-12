import OMAStatements.S_mo_16417

/-
A finite linear test for finitary memory of block factors.
Source problem https://mathoverflow.net/questions/16417
Credit @Valdemar1703

For a positive word w form the span of all boundary distributions after
an arbitrary earlier prefix followed by w. Prepending letters can only
shrink this span. Appending letters maps it linearly into another span
of at most the same dimension. Choose w with minimal dimension among
positive words.

Under almost surely finite memory, each positive word is the suffix of
some memory word. For w and all its positive continuations, the earlier
prefix that makes a memory word preserves the span by minimality.
The one-step prediction identities are linear on the span, so they
descend to the suffix. Iterating gives independence of all past and
future cylinders across w.

Conversely, an occurrence of such a word settles the next-letter law
for every positive history containing it. The input shift forgets its
seed after k steps. Trying the word with a k-step gap thus gives a
uniform contraction of the probability of still having no memory word.

The bounded tests use the stabilization of the forward and backward
spaces of a linear representation. Compare Kiefer, Notes on Equivalence
and Minimization of Weighted Automata, Proposition 2.1,
https://arxiv.org/abs/2009.01217. All ingredients are proved below.
-/

open OMA.S_mo_16417 Filter Topology Matrix Finset

namespace BlockFactors

noncomputable section

section Words

variable {B : Type} [Fintype B]

/- Finite sums over words. -/

lemma ws_mono (n : ℕ) {f g : List B → ℝ}
    (h : ∀ v, v.length = n → f v ≤ g v) : wordSum n f ≤ wordSum n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    rw [wordSum, wordSum]
    exact sum_le_sum fun b _ => ih fun v hv => h (b :: v) (by simp [hv])

lemma ws_congr (n : ℕ) {f g : List B → ℝ}
    (h : ∀ v, v.length = n → f v = g v) : wordSum n f = wordSum n g :=
  le_antisymm (ws_mono n fun v hv => (h v hv).le) (ws_mono n fun v hv => (h v hv).ge)

lemma ws_zero (n : ℕ) : wordSum n (fun _ : List B => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [wordSum, ih]

lemma ws_nonneg (n : ℕ) {f : List B → ℝ} (h : ∀ v, 0 ≤ f v) : 0 ≤ wordSum n f := by
  rw [← ws_zero (B := B) n]
  exact ws_mono n fun v _ => h v

lemma ws_add (n : ℕ) (f g : List B → ℝ) :
    wordSum n (fun v => f v + g v) = wordSum n f + wordSum n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => ih (fun v => f (b :: v)) (fun v => g (b :: v))

lemma ws_mul (n : ℕ) (f : List B → ℝ) (c : ℝ) :
    wordSum n (fun v => f v * c) = wordSum n f * c := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum, sum_mul]
    exact sum_congr rfl fun b _ => ih (fun v => f (b :: v))

lemma ws_left (n : ℕ) (c : ℝ) (f : List B → ℝ) :
    wordSum n (fun v => c * f v) = c * wordSum n f := by
  simpa only [mul_comm _ c] using ws_mul n f c

lemma ws_sum {I : Type} [Fintype I] (n : ℕ) (f : List B → I → ℝ) :
    wordSum n (fun v => ∑ i, f v i) = ∑ i, wordSum n (fun v => f v i) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    simp only [wordSum]
    rw [sum_comm (s := (univ : Finset I))]
    exact sum_congr rfl fun b _ => ih (fun v i => f (b :: v) i)

lemma ws_split (m n : ℕ) (f : List B → ℝ) :
    wordSum (m+n) f = wordSum m (fun u => wordSum n (fun v => f (u ++ v))) := by
  induction m generalizing f with
  | zero => simp [wordSum]
  | succ m ih =>
    rw [Nat.succ_add, wordSum, wordSum]
    exact sum_congr rfl fun b _ => ih fun v => f (b :: v)

lemma ws_swap (m n : ℕ) (g : List B → List B → ℝ) :
    wordSum m (fun u => wordSum n (g u)) =
      wordSum n (fun v => wordSum m (fun u => g u v)) := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    simp only [wordSum]
    rw [ws_sum]
    exact sum_congr rfl fun b _ => ih fun u => g (b :: u)

lemma ws_one [DecidableEq B] (w : List B) (c : ℝ) :
    wordSum w.length (fun u => if u = w then c else 0) = c := by
  induction w with
  | nil => simp [wordSum]
  | cons b w ih =>
    rw [List.length_cons, wordSum, sum_eq_single b]
    · simpa only [List.cons.injEq, true_and, and_self, eq_self] using ih
    · intro a _ ha
      simp only [List.cons.injEq, ha, false_and, if_false, ws_zero]
    · simp

lemma ws_term (f : List B → ℝ) (hf : ∀ u, 0 ≤ f u) (w : List B) :
    f w ≤ wordSum w.length f := by
  classical
  calc
    _ = wordSum w.length (fun u => if u = w then f w else 0) := (ws_one w (f w)).symm
    _ ≤ _ := by
      apply ws_mono
      intro u _
      split
      · subst u
        exact le_rfl
      · exact hf u

end Words

section Matrices

variable {B : Type}

/- The matrix of a word and its two boundary vectors. -/

variable {H : Type} [Fintype H] [DecidableEq H]
variable (T : B → Matrix H H ℝ) (ρ : H → ℝ)

def mat (w : List B) := (w.map T).prod

def row (u : List B) := ρ ᵥ* mat T u

def col (v : List B) := mat T v *ᵥ (fun _ => 1)

def law (w : List B) := row T ρ w ⬝ᵥ (fun _ => 1)

lemma mat_cat (u v : List B) : mat T (u ++ v) = mat T u * mat T v := by
  simp [mat]

lemma row_cat (u v : List B) : row T ρ (u ++ v) = row T ρ u ᵥ* mat T v := by
  simp only [row, mat_cat, vecMul_vecMul]

lemma law_cat (u v : List B) : law T ρ (u ++ v) = row T ρ u ⬝ᵥ col T v := by
  rw [law, row_cat, col, dotProduct_mulVec]

lemma law_nil_row : row T ρ [] = ρ := by simp [row, mat]

lemma col_cons (b : B) (v : List B) : col T (b :: v) = T b *ᵥ col T v := by
  simp [col, mat, mulVec_mulVec]

lemma law_col (v : List B) : law T ρ v = ρ ⬝ᵥ col T v := by
  simpa only [List.nil_append, law_nil_row] using law_cat T ρ [] v

variable [Fintype B]

lemma ws_mat (n : ℕ) (x y : H → ℝ) :
    wordSum n (fun v => (x ᵥ* mat T v) ⬝ᵥ y) =
      x ⬝ᵥ (((∑ b, T b) ^ n) *ᵥ y) := by
  induction n generalizing x with
  | zero => simp [wordSum, mat]
  | succ n ih =>
    rw [wordSum, pow_succ', ← mulVec_mulVec, sum_mulVec, dotProduct_sum]
    refine sum_congr rfl fun b _ => ?_
    have hb (v : List B) : mat T (b :: v) = T b * mat T v := by simp [mat]
    simp only [hb, ← vecMul_vecMul]
    rw [ih, dotProduct_mulVec x]

lemma law_gap (n : ℕ) (u v : List B) :
    wordSum n (fun a => law T ρ (u ++ a ++ v)) =
      row T ρ u ⬝ᵥ (((∑ b, T b) ^ n) *ᵥ col T v) := by
  simp only [law_cat T ρ (u ++ _) v, row_cat]
  exact ws_mat T n _ _

/- Laws of stationary word probabilities. The last condition is independence
across a gap of k unobserved letters. -/
structure Process (P : List B → ℝ) (k : ℕ) : Prop where
  nn : ∀ w, 0 ≤ P w
  unit : P [] = 1
  left : ∀ n v, wordSum n (fun a => P (a ++ v)) = P v
  right : ∀ n u, wordSum n (fun a => P (u ++ a)) = P u
  gap : ∀ u v, wordSum k (fun a => P (u ++ a ++ v)) = P u * P v

lemma process_law (k : ℕ)
    (ht : ∀ b i j, 0 ≤ T b i j)
    (hone : (∑ b, T b) *ᵥ (fun _ => 1) = fun _ => 1)
    (hr : ∀ g, ((∑ b, T b) ^ k) *ᵥ g = fun _ => ρ ⬝ᵥ g)
    (s : H) : Process (law T ρ) k := by
  let S := ∑ b, T b
  have hall (n : ℕ) : S ^ n *ᵥ (fun _ => 1) = fun _ => 1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih]; exact hone
  have hunit : ρ ⬝ᵥ (fun _ => 1) = 1 := by
    exact congrFun ((hr (fun _ => 1)).symm.trans (hall k)) s
  have hstat (n : ℕ) (g : H → ℝ) : ρ ⬝ᵥ (S ^ n *ᵥ g) = ρ ⬝ᵥ g := by
    have hc : S ^ k * S ^ n = S ^ n * S ^ k := by
      rw [← pow_add, ← pow_add, Nat.add_comm]
    have hh : S ^ k *ᵥ (S ^ n *ᵥ g) = S ^ n *ᵥ (S ^ k *ᵥ g) := by
      rw [mulVec_mulVec, mulVec_mulVec, hc]
    rw [hr (S ^ n *ᵥ g), hr g] at hh
    have hcst : (fun _ : H => ρ ⬝ᵥ g) = (ρ ⬝ᵥ g) • (fun _ => (1 : ℝ)) := by
      ext
      simp
    rw [hcst, mulVec_smul, hall] at hh
    simpa using congrFun hh s
  have vnn (M : Matrix H H ℝ) (hm : ∀ i j, 0 ≤ M i j) (g : H → ℝ) (hg : ∀ i, 0 ≤ g i) :
      ∀ i, 0 ≤ (M *ᵥ g) i :=
    fun i => sum_nonneg fun j _ => mul_nonneg (hm i j) (hg j)
  constructor
  · intro w
    have hc : ∀ i, 0 ≤ col T w i := by
      induction w with
      | nil => simp [col, mat]
      | cons b w ih => rw [col_cons]; exact vnn _ (ht b) _ ih
    rw [law_col]
    suffices ∀ n i, 0 ≤ (S ^ n *ᵥ col T w) i by
      simpa only [S, hr] using this k s
    intro n
    induction n with
    | zero => simpa using hc
    | succ n ih =>
      rw [pow_succ', ← mulVec_mulVec]
      apply vnn _ _ _ ih
      intro i j
      rw [show S = ∑ b, T b from rfl, Matrix.sum_apply]
      exact sum_nonneg fun b _ => ht b i j
  · rw [law, law_nil_row, hunit]
  · intro n v
    simpa only [List.nil_append, law_nil_row, hstat, law_col] using
      (law_gap T ρ n [] v).trans (by rw [law_nil_row]; exact hstat n (col T v))
  · intro n u
    simpa only [List.append_nil, show col T [] = (fun _ => 1) by simp [col, mat],
      show (∑ b, T b) ^ n *ᵥ (fun _ => 1) = (fun _ => 1) from hall n, law]
      using law_gap T ρ n u []
  · intro u v
    rw [law_gap, hr]
    change row T ρ u ⬝ᵥ (fun _ => ρ ⬝ᵥ col T v) = law T ρ u * law T ρ v
    rw [← law_col]
    simp [law, dotProduct, sum_mul]

end Matrices

section Mixing

variable {B : Type} [Fintype B]

/- The hidden shift register forgets all input symbols after exactly k steps. -/

section Shift

variable {A : Type} [Fintype A] [DecidableEq A] {k : ℕ}
variable (p : A → ℝ) (label : State A k → A → B)

lemma input_step (g : State A k → ℝ) (s : State A k) :
    ((∑ b, kernel p label b) *ᵥ g) s = ∑ a, p a * g (push s a) := by
  classical
  have he (t : State A k) : (∑ b, kernel p label b) s t =
      ∑ a, if push s a = t then p a else 0 := by
    simp only [Matrix.sum_apply, kernel, Matrix.of_apply]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => by simp [ite_and]
  simp only [mulVec, dotProduct, he, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => by simp [ite_mul]

lemma forget (n : ℕ) (g : State A k → ℝ) (s t : State A k)
    (h : ∀ i : Fin k, n ≤ i.val → s i = t i) :
    (((∑ b, kernel p label b) ^ n) *ᵥ g) s =
    (((∑ b, kernel p label b) ^ n) *ᵥ g) t := by
  induction n generalizing s t with
  | zero =>
    have : s = t := funext fun i => h i (Nat.zero_le _)
    rw [this]
  | succ n ih =>
    rw [pow_succ', ← mulVec_mulVec, input_step, input_step]
    apply sum_congr rfl
    intro a _
    congr 1
    apply ih
    intro i hi
    unfold push
    split
    · exact h _ (Nat.succ_le_succ hi)
    · rfl

end Shift

variable {A : Type} [Fintype A] {k : ℕ}
variable (p : A → ℝ) (label : State A k → A → B)

lemma process_input (hn : ∀ a, 0 ≤ p a) (hp : ∑ a, p a = 1) (s : State A k) :
    Process (prob p label s) k := by
  classical
  let T := kernel p label
  let ρ := ((∑ b, T b) ^ k) s
  change Process (law T ρ) k
  refine process_law T ρ k ?_ ?_ ?_ s
  · intro b i j
    unfold T kernel
    simp only [Matrix.of_apply]
    apply sum_nonneg
    intro a _
    split
    · exact hn a
    · exact le_rfl
  · funext i
    exact (input_step p label (fun _ => 1) i).trans (by simpa using hp)
  · intro g
    funext t
    exact forget p label k g t s fun i hi => (not_le_of_gt i.isLt hi).elim

end Mixing

section Loss

variable {B : Type}

/- Memory words and their extensions. -/

variable {P : List B → ℝ} {k : ℕ}

def Reset (Q : List B → ℝ) (w : List B) : Prop :=
  0 < Q w ∧ ∀ u v, Q (u ++ w ++ v) * Q w = Q (u ++ w) * Q (w ++ v)

lemma total [Fintype B] (h : Process P k) (n : ℕ) : wordSum n P = 1 := by
  simpa [h.unit] using h.right n []

lemma drop_left [Fintype B] (h : Process P k) (u v : List B) : P (u ++ v) ≤ P v := by
  exact (ws_term (fun x => P (x ++ v)) (fun _ => h.nn _) u).trans_eq (h.left _ v)

lemma drop_right [Fintype B] (h : Process P k) (u v : List B) : P (u ++ v) ≤ P u := by
  exact (ws_term (fun x => P (u ++ x)) (fun _ => h.nn _) v).trans_eq (h.right _ u)

lemma memory_prepend {v : List B} (hv : Memory P v) (u : List B)
    (hu : 0 < P (u ++ v)) : Memory P (u ++ v) := by
  refine ⟨hu, ?_⟩
  intro a b
  apply mul_right_cancel₀ hv.1.ne'
  have ha := hv.2 (a ++ u) b
  rw [List.append_assoc a u v] at ha
  calc
    _ = P (a ++ (u ++ v) ++ [b]) * P v * P (u ++ v) := by ring
    _ = _ := by rw [ha, mul_assoc (P (a ++ (u ++ v))) (P (u ++ v ++ [b])), hv.2 u b]; ring

lemma reset_memory {w : List B} (hw : Reset P w) (u v : List B)
    (hu : 0 < P (u ++ w ++ v)) : Memory P (u ++ w ++ v) := by
  refine ⟨hu, ?_⟩
  intro a b
  have h₁ := hw.2 (a ++ u) (v ++ [b])
  have h₂ := hw.2 u v
  have h₃ := hw.2 (a ++ u) v
  have h₄ := hw.2 u (v ++ [b])
  rw [List.append_assoc a u w, ← List.append_assoc (a ++ (u ++ w)) v [b],
      List.append_assoc a (u ++ w) v] at h₁
  rw [List.append_assoc a u w, List.append_assoc a (u ++ w) v] at h₃
  rw [← List.append_assoc (u ++ w) v [b]] at h₄
  apply mul_right_cancel₀ (mul_ne_zero hw.1.ne' hw.1.ne')
  rw [mul_mul_mul_comm _ _ (P w), h₁, h₂, mul_mul_mul_comm (P (a ++ (u ++ w ++ v)))
    (P (u ++ w ++ v ++ [b])), h₃, h₄]
  ring

def loss (Q : List B → ℝ) (v : List B) : ℝ := by
  classical
  exact if Memory Q v then 0 else Q v

lemma lost {v : List B} (hm : ¬ Memory P v) : loss P v = P v := by
  simp [loss, hm]

lemma saved {v : List B} (hm : Memory P v) : loss P v = 0 := by
  simp [loss, hm]

lemma loss_nn [Fintype B] (h : Process P k) (v : List B) : 0 ≤ loss P v := by
  unfold loss
  split
  · exact le_rfl
  · exact h.nn _

lemma loss_le [Fintype B] (h : Process P k) (v : List B) : loss P v ≤ P v := by
  unfold loss
  split
  · exact h.nn _
  · exact le_rfl

lemma loss_zero [Fintype B] (h : Process P k) (v : List B) (hm : 0 < P v → Memory P v) :
    loss P v = 0 := by
  by_cases hv : 0 < P v
  · exact saved (hm hv)
  · exact le_antisymm ((loss_le h v).trans (not_lt.mp hv)) (loss_nn h v)

lemma mass_eq [Fintype B] (P : List B → ℝ) (n : ℕ) : tailMass P n = wordSum n (loss P) := rfl

lemma mass_antitone [Fintype B] (h : Process P k) : Antitone (tailMass P) := by
  intro m n hmn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [mass_eq, Nat.add_comm, ws_split, ws_swap d m (fun u v => loss P (u ++ v)), mass_eq]
  refine ws_mono m ?_
  intro v _
  by_cases hv : Memory P v
  · rw [saved hv, ← ws_zero (B := B) d]
    exact ws_mono d fun u _ => (loss_zero h _ (memory_prepend hv u)).le
  · rw [lost hv]
    exact (ws_mono d (g := fun a => P (a ++ v)) fun a _ => loss_le h _).trans_eq (h.left d v)

/-- Positive words must occur as suffixes of memory words. -/
lemma good_prefix [Fintype B] (h : Process P k) (hf : FinitarilyMarkov P) (v : List B) (hv : 0 < P v) :
    ∃ a : List B, Memory P (a ++ v) := by
  by_contra! hbad
  obtain ⟨n, hn, hm⟩ := ((eventually_ge_atTop v.length).and
    (hf.eventually (gt_mem_nhds hv))).exists
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hn
  change tailMass P n < P v at hm
  rw [hd, mass_eq, Nat.add_comm, ws_split] at hm
  refine (not_le_of_gt hm) ?_
  calc
    P v = wordSum d (fun a => P (a ++ v)) := (h.left d v).symm
    _ ≤ _ := by
      apply ws_mono
      intro a _
      rw [← lost (hbad a)]
      exact ws_term (fun z => loss P (a ++ z)) (fun _ => loss_nn h _) v

end Loss

section Tail

variable {B : Type} [Fintype B]

/- A reset word forces the tail of the memory length to vanish. -/

variable {P : List B → ℝ} {k : ℕ}

lemma remove_reset (h : Process P k) {w : List B} (hw : Reset P w) (z : List B) :
    wordSum (w.length + k) (fun u => loss P (u ++ z)) + P w * loss P z ≤ loss P z := by
  classical
  rw [ws_split, ← ws_one w (P w * loss P z), ← ws_add]
  calc
    _ ≤ wordSum w.length (fun u => P u * loss P z) := by
      apply ws_mono
      intro u _
      by_cases hu : u = w
      · subst u
        rw [if_pos rfl]
        have he : wordSum k (fun v => loss P (w ++ v ++ z)) = 0 := by
          rw [← ws_zero (B := B) k]
          apply ws_congr
          intro v _
          rw [List.append_assoc]
          exact loss_zero h (w ++ (v ++ z)) (reset_memory hw [] (v ++ z))
        rw [he, zero_add]
      · rw [if_neg hu, add_zero]
        by_cases hz : Memory P z
        · rw [saved hz, mul_zero, ← ws_zero (B := B) k]
          exact ws_mono k fun v _ => (loss_zero h _ (memory_prepend hz (u ++ v))).le
        · rw [lost hz, ← h.gap u z]
          exact ws_mono k fun v _ => loss_le h _
    _ = _ := by rw [ws_mul, total h, one_mul]

lemma contraction (h : Process P k) {w : List B} (hw : Reset P w) (n : ℕ) :
    tailMass P (w.length + k + n) + P w * tailMass P n ≤ tailMass P n := by
  rw [mass_eq, ws_split, ws_swap (w.length + k) n (fun u z => loss P (u ++ z)),
    mass_eq, ← ws_left, ← ws_add]
  exact ws_mono n fun z _ => remove_reset h hw z

lemma finite_of_reset (h : Process P k) {w : List B} (hw : Reset P w) :
    FinitarilyMarkov P := by
  have hn : ∀ n, 0 ≤ tailMass P n := fun n => ws_nonneg n (loss_nn h)
  have hb : BddBelow (Set.range (tailMass P)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact hn n
  let c := ⨅ n, tailMass P n
  have hc : c = 0 := by
    refine le_antisymm ?_ (le_ciInf hn)
    by_contra! hpos
    have hg : c < c + P w * c := lt_add_of_pos_right _ (mul_pos hw.1 hpos)
    obtain ⟨n, he⟩ := exists_lt_of_ciInf_lt (f := tailMass P) hg
    apply (not_le_of_gt he)
    exact (add_le_add (ciInf_le hb _) (mul_le_mul_of_nonneg_left (ciInf_le hb n) hw.1.le)).trans
      (contraction h hw n)
  unfold FinitarilyMarkov
  rw [← hc]
  exact tendsto_atTop_ciInf (mass_antitone h) hb

end Tail

section Past

variable {B : Type}

/- Minimize the linear dimension of the possible past distributions. -/

variable {H : Type} [Fintype H] [DecidableEq H]
variable (T : B → Matrix H H ℝ) (ρ : H → ℝ)

def histories (w : List B) : Submodule ℝ (H → ℝ) :=
  Submodule.span ℝ (Set.range fun u => row T ρ (u ++ w))

lemma history_mem (u w : List B) : row T ρ (u ++ w) ∈ histories T ρ w :=
  Submodule.subset_span ⟨u, rfl⟩

lemma fewer (a w : List B) : histories T ρ (a ++ w) ≤ histories T ρ w := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  change row T ρ (u ++ (a ++ w)) ∈ histories T ρ w
  rw [← List.append_assoc]
  exact history_mem T ρ _ _

lemma rank_cat (w v : List B) :
    Module.finrank ℝ (histories T ρ (w ++ v)) ≤ Module.finrank ℝ (histories T ρ w) := by
  apply le_trans _ (Submodule.finrank_map_le (mat T v).vecMulLinear (histories T ρ w))
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨u, rfl⟩
  refine ⟨row T ρ (u ++ w), history_mem T ρ u w, ?_⟩
  change row T ρ (u ++ w) ᵥ* mat T v = row T ρ (u ++ (w ++ v))
  rw [← List.append_assoc, row_cat T ρ (u ++ w)]

def Minimal (w : List B) : Prop :=
  0 < law T ρ w ∧ ∀ z, 0 < law T ρ z →
    Module.finrank ℝ (histories T ρ w) ≤ Module.finrank ℝ (histories T ρ z)

variable {T ρ} {k : ℕ}

lemma exists_min [Fintype B] (h : Process (law T ρ) k) : ∃ w, Minimal T ρ w := by
  classical
  have hex : ∃ n : ℕ, ∃ w, 0 < law T ρ w ∧ Module.finrank ℝ (histories T ρ w) = n :=
    ⟨_, [], by rw [h.unit]; exact zero_lt_one, rfl⟩
  obtain ⟨w, hw, hr⟩ := Nat.find_spec hex
  refine ⟨w, hw, fun z hz => ?_⟩
  rw [hr]
  exact Nat.find_min' hex ⟨z, hz, rfl⟩

lemma minimal_cat {w : List B} (hw : Minimal T ρ w) (v : List B) (hv : 0 < law T ρ (w ++ v)) :
    Minimal T ρ (w ++ v) :=
  ⟨hv, fun z hz => (rank_cat T ρ w v).trans (hw.2 z hz)⟩

lemma in_memory_span {z : List B} (hz : Memory (law T ρ) z) (b : B)
    {x : H → ℝ} (hx : x ∈ histories T ρ z) :
    (x ⬝ᵥ col T [b]) * law T ρ z = (x ⬝ᵥ (fun _ => 1)) * law T ρ (z ++ [b]) := by
  unfold histories at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    rw [← law_cat]
    exact hz.2 a b
  | zero => simp
  | add x y _ _ h₁ h₂ =>
    rw [add_dotProduct, add_dotProduct, add_mul, add_mul, h₁, h₂]
  | smul a x _ h₁ =>
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, mul_assoc, mul_assoc, h₁]

lemma minimal_memory [Fintype B] (h : Process (law T ρ) k) (hf : FinitarilyMarkov (law T ρ))
    {w : List B} (hw : Minimal T ρ w) : Memory (law T ρ) w := by
  obtain ⟨a, ha⟩ := good_prefix h hf w hw.1
  have he : histories T ρ (a ++ w) = histories T ρ w :=
    Submodule.eq_of_le_of_finrank_le (fewer T ρ a w) (hw.2 (a ++ w) ha.1)
  have heq (u : List B) (b : B) :
      law T ρ (u ++ w ++ [b]) * law T ρ (a ++ w) =
        law T ρ (u ++ w) * law T ρ (a ++ w ++ [b]) := by
    rw [law_cat T ρ (u ++ w)]
    exact in_memory_span ha b (he.symm ▸ history_mem T ρ u w)
  refine ⟨hw.1, ?_⟩
  intro u b
  have hn := heq [] b
  rw [List.nil_append] at hn
  apply mul_right_cancel₀ ha.1.ne'
  rw [mul_right_comm _ (law T ρ w), heq u b,
      mul_assoc (law T ρ (u ++ w)) (law T ρ (w ++ [b])), hn]
  ring

lemma reset_of_finite [Fintype B] (h : Process (law T ρ) k) (hf : FinitarilyMarkov (law T ρ)) :
    ∃ w, Reset (law T ρ) w := by
  obtain ⟨w, hw⟩ := exists_min h
  refine ⟨w, hw.1, ?_⟩
  intro u v
  induction v using List.reverseRecOn with
  | nil => simp
  | append_singleton v b ih =>
    rw [← List.append_assoc, ← List.append_assoc w]
    by_cases hv : 0 < law T ρ (w ++ v)
    · have hmem := minimal_memory h hf (minimal_cat hw v hv)
      have hh := hmem.2 u b
      rw [← List.append_assoc u w v] at hh
      apply mul_right_cancel₀ hv.ne'
      rw [mul_right_comm _ (law T ρ w), hh, mul_right_comm _ (law T ρ (w ++ v ++ [b])), ih]
      ring
    · have hz := le_antisymm (not_lt.mp hv) (h.nn _)
      have hz₁ := le_antisymm ((drop_right h (w ++ v) [b]).trans_eq hz) (h.nn _)
      rw [List.append_assoc u w v, List.append_assoc u (w ++ v) [b]]
      have hz₂ := le_antisymm ((drop_left h u (w ++ v ++ [b])).trans_eq hz₁) (h.nn _)
      rw [hz₂, hz₁, zero_mul, mul_zero]

end Past

section Tests

variable {B : Type}

/- In finite dimension, the tests need only bounded left and right contexts. -/

variable {E : Type} [AddCommGroup E] [Module ℝ E]

def layer (x : List B → E) (n : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ {y | ∃ u, u.length ≤ n ∧ x u = y}

lemma layer_mem (x : List B → E) {u : List B} {n : ℕ} (h : u.length ≤ n) :
    x u ∈ layer x n :=
  Submodule.subset_span ⟨u, h, rfl⟩

lemma layer_le (x : List B → E) {n m : ℕ} (h : n ≤ m) : layer x n ≤ layer x m := by
  apply Submodule.span_le.mpr
  rintro _ ⟨u, hu, rfl⟩
  exact layer_mem x (hu.trans h)

variable [FiniteDimensional ℝ E]

lemma stable_layer (x : List B → E) :
    ∃ n ≤ Module.finrank ℝ E, layer x n = layer x (n+1) := by
  let D := Module.finrank ℝ E
  by_contra! h
  have grow (n : ℕ) (hn : n ≤ D) :
      Module.finrank ℝ (layer x n) < Module.finrank ℝ (layer x (n+1)) := by
    by_contra! he
    exact h n hn (Submodule.eq_of_le_of_finrank_le (layer_le x (Nat.le_succ n)) he)
  have bound (n : ℕ) (hn : n ≤ D + 1) : n ≤ Module.finrank ℝ (layer x n) := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have hn' := Nat.le_of_succ_le_succ hn
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (Nat.le_of_succ_le hn)) (grow n hn'))
  exact Nat.not_succ_le_self D ((bound (D+1) le_rfl).trans (layer x (D+1)).finrank_le)

lemma short_span (x : List B → E) (act : B → E →ₗ[ℝ] E)
    (step : ∀ b u, x (b :: u) = act b (x u)) (w : List B) :
    x w ∈ layer x (Module.finrank ℝ E) := by
  obtain ⟨n, hn, he⟩ := stable_layer x
  apply layer_le x hn
  induction w with
  | nil => exact layer_mem x (Nat.zero_le _)
  | cons b w ih =>
    rw [step, he]
    have hmap : layer x n ≤ (layer x (n+1)).comap (act b) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨u, hu, rfl⟩
      change act b (x u) ∈ layer x (n + 1)
      rw [← step]
      exact layer_mem x (Nat.succ_le_succ hu)
    exact hmap ih

variable {H : Type} [Fintype H] [DecidableEq H]
variable (T : B → Matrix H H ℝ) (ρ : H → ℝ)

lemma rows_short (u : List B) : row T ρ u ∈ layer (row T ρ) (Fintype.card H) := by
  let x := fun z : List B => row T ρ z.reverse
  have step (b : B) (v : List B) : x (b :: v) = (T b).vecMulLinear (x v) := by
    unfold x
    rw [List.reverse_cons, row_cat, show mat T [b] = T b by simp [mat]]
    rfl
  have hu := short_span x (fun b => (T b).vecMulLinear) step u.reverse
  rw [Module.finrank_pi] at hu
  have hsub : layer x (Fintype.card H) ≤ layer (row T ρ) (Fintype.card H) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact layer_mem (row T ρ) (u := v.reverse) (by simpa using hv)
  simpa only [x, List.reverse_reverse] using hsub hu

lemma cols_short (v : List B) : col T v ∈ layer (col T) (Fintype.card H) := by
  have hv := short_span (col T) (fun b => (T b).mulVecLin) (col_cons T) v
  rwa [Module.finrank_pi] at hv

def equation (w : List B) (a c : H → ℝ) : Prop :=
  ((a ᵥ* mat T w) ⬝ᵥ c) * law T ρ w =
    ((a ᵥ* mat T w) ⬝ᵥ (fun _ => 1)) * (row T ρ w ⬝ᵥ c)

lemma equation_iff (w u v : List B) :
    equation T ρ w (row T ρ u) (col T v) ↔
      law T ρ (u ++ w ++ v) * law T ρ w = law T ρ (u ++ w) * law T ρ (w ++ v) := by
  unfold equation
  rw [← row_cat, law_cat T ρ (u ++ w) v, law_cat T ρ w v]
  rfl

lemma reset_of_test {w : List B} (ht : ResetTest (law T ρ) (Fintype.card H) w) :
    Reset (law T ρ) w := by
  have h₁ (u : List B) (hu : u.length ≤ Fintype.card H)
      (c : H → ℝ) (hc : c ∈ layer (col T) (Fintype.card H)) : equation T ρ w (row T ρ u) c := by
    unfold layer at hc
    induction hc using Submodule.span_induction with
    | mem c hc =>
      obtain ⟨v, hv, rfl⟩ := hc
      exact (equation_iff T ρ w u v).mpr (ht.2 u v hu hv)
    | zero => simp [equation]
    | add x y _ _ hx hy =>
      unfold equation at hx hy ⊢
      rw [dotProduct_add, dotProduct_add, add_mul, mul_add, hx, hy]
    | smul a x _ hx =>
      unfold equation at hx ⊢
      rw [dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, mul_assoc, hx]
      ring
  refine ⟨ht.1, ?_⟩
  intro u v
  apply (equation_iff T ρ w u v).mp
  have h₂ (a : H → ℝ) (ha : a ∈ layer (row T ρ) (Fintype.card H)) :
      equation T ρ w a (col T v) := by
    unfold layer at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨z, hz, rfl⟩ := ha
      exact h₁ z hz _ (cols_short T v)
    | zero => simp [equation]
    | add x y _ _ hx hy =>
      unfold equation at hx hy ⊢
      rw [add_vecMul, add_dotProduct, add_dotProduct, add_mul, add_mul, hx, hy]
    | smul a x _ hx =>
      unfold equation at hx ⊢
      rw [smul_vecMul, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
        mul_assoc, mul_assoc, hx]
  exact h₂ _ (rows_short T ρ u)

end Tests

end

end BlockFactors

open OMA.S_mo_16417 BlockFactors

theorem OMA.solution : type_of% @OMA.S_mo_16417.main := by
  intro A B _ _ k p hn hp label s
  classical
  let T := kernel p label
  let ρ := ((∑ b, T b) ^ k) s
  have h : Process (law T ρ) k := process_input p label hn hp s
  change FinitarilyMarkov (law T ρ) ↔ ∃ w, ResetTest (law T ρ) (Fintype.card A ^ k) w
  constructor
  · intro hf
    obtain ⟨w, hw⟩ := reset_of_finite h hf
    exact ⟨w, hw.1, fun u v _ _ => hw.2 u v⟩
  · rintro ⟨w, hw⟩
    have hc : Fintype.card (State A k) = Fintype.card A ^ k := by
      simp [State]
    rw [← hc] at hw
    exact finite_of_reset h (reset_of_test T ρ hw)
