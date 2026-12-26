import OMAReductions.R_opg_exact_colorings_of_graphs_R3
import Mathlib

-- Credit: @Valdemar1703
-- Parent: https://github.com/lefttosolve2/open-math-agents/pull/371455
-- Source: https://www.openproblemgarden.org/op/exact_colorings_of_graphs

/-!
# Exact colorings in the remaining range

Choose disjoint squares in several independent permutations, with
two available matchings per square. Count obstructions to the matching
choice by intersecting edges. Count dense selections by three finite
union bounds and a mean estimate for sampling without replacement.
-/

open Finset
open OMA.R_opg_exact_colorings_of_graphs_R3

namespace ColorLayers

noncomputable section

open scoped Classical BigOperators

variable {D H L P s q j t e r h N : ℕ}

/-! ## Finite probability -/

section
variable {Ω ι : Type} [Fintype Ω]

def pr (A : Ω → Prop) : ℝ :=
  (∑ x, if A x then (1:ℝ) else 0) / Fintype.card Ω

lemma pr_card (A : Ω → Prop) [Fintype {x // A x}] :
    pr A = (Fintype.card {x // A x} : ℝ) / Fintype.card Ω := by
  rw [pr, sum_boole, Fintype.card_subtype]

lemma pr_congr {A B : Ω → Prop} (h : ∀ x, A x ↔ B x) : pr A = pr B := by
  rw [show A = B from funext fun x => propext (h x)]

lemma pr_mono {A B : Ω → Prop} (h : ∀ x, A x → B x) : pr A ≤ pr B := by
  rw [pr, pr, sum_boole, sum_boole]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card (fun x hx =>
      mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩))) (by positivity)

lemma pr_cover {A : Ω → Prop} (I : Finset ι) (B : ι → Ω → Prop)
    (h : ∀ x, A x → ∃ i ∈ I, B i x) : pr A ≤ ∑ i ∈ I, pr (B i) := by
  unfold pr
  rw [← sum_div, sum_comm (s := I)]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  rw [sum_boole]
  split_ifs with ha
  · obtain ⟨i,hi,hb⟩ := h x ha
    exact_mod_cast card_pos.mpr ⟨i, mem_filter.mpr ⟨hi,hb⟩⟩
  · positivity

lemma pr_many {A : Ω → Prop} (I : Finset ι) (B : ι → Ω → Prop) {z : ℝ}
    (h : ∀ x, A x → ∃ i ∈ I, B i x) (hb : ∀ i ∈ I, pr (B i) ≤ z) :
    pr A ≤ I.card * z := by
  refine (pr_cover I B h).trans ?_
  simpa only [nsmul_eq_mul] using sum_le_card_nsmul I (fun i => pr (B i)) z hb

lemma pr_or (A B : Ω → Prop) : pr (fun x => A x ∨ B x) ≤ pr A + pr B := by
  unfold pr
  rw [← add_div, ← sum_add_distrib]
  refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) (by positivity)
  by_cases a : A x <;> by_cases b : B x <;> simp [a,b]

lemma pr_avoid [Nonempty Ω] (A : Ω → Prop) (h : pr A < 1) : ∃ x, ¬ A x := by
  by_contra! h'
  have k : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp [pr,h',k] at h

lemma pr_pi [Fintype ι] [DecidableEq ι] (A : ι → Ω → Prop) :
    pr (fun f : ι → Ω => ∀ i, A i (f i)) = ∏ i, pr (A i) := by
  unfold pr
  rw [prod_div_distrib, Fintype.prod_sum, Fintype.card_fun]
  simp only [prod_boole, mem_univ, forall_const, prod_const, card_univ, Nat.cast_pow]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases a : ∀ i, A i (x i) <;> simp [a]

end

section
variable {Ω Γ ι : Type} [Fintype Ω] [Fintype Γ]

lemma pr_equiv (A : Ω → Prop) (b : Equiv.Perm Ω) :
    pr (fun x => A (b x)) = pr A := by
  unfold pr
  exact congrArg (· / (Fintype.card Ω : ℝ)) (Equiv.sum_comp b (fun x => if A x then (1:ℝ) else 0))

lemma pr_mix [Nonempty Ω] [Nonempty Γ] (A : Ω → Prop) (b : Γ → Equiv.Perm Ω)
    {z : ℝ} (h : ∀ x, pr (fun y => A (b y x)) ≤ z) : pr A ≤ z := by
  have hh : (∑ y, pr (fun x => A (b y x))) =
      (∑ x, pr (fun y => A (b y x))) * Fintype.card Γ / Fintype.card Ω := by
    have hg : (Fintype.card Γ : ℝ) ≠ 0 := by positivity
    unfold pr
    rw [← sum_div, ← sum_div, sum_comm, div_mul_cancel₀ _ hg]
  have hg : (0:ℝ) < Fintype.card Γ := by positivity
  simp only [pr_equiv A, sum_const, card_univ, nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_left _ hg
  rw [hh]
  have hsum : (∑ x, pr (fun y => A (b y x))) ≤ Fintype.card Ω * z := by
    simpa only [sum_const,card_univ,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun x _ => h x) :
        (∑ x, pr (fun y => A (b y x))) ≤ ∑ _x : Ω, z)
  have ho' : (0:ℝ) < Fintype.card Ω := by positivity
  rw [div_le_iff₀ ho']
  exact (mul_le_mul_of_nonneg_right hsum hg.le).trans_eq (by ring)

lemma pr_slice [Fintype ι] [DecidableEq ι] [Group Γ]
    (A : (ι → Γ) → Prop) (i : ι) {z : ℝ}
    (h : ∀ a : ι → Γ, pr (fun y => A (Function.update a i y)) ≤ z) : pr A ≤ z := by
  apply pr_mix A (fun y : Γ => Equiv.mulLeft (Function.update 1 i y))
  intro a
  refine le_trans (le_of_eq ?_) (h a)
  rw [← pr_equiv (fun y => A (Function.update a i y)) (Equiv.mulRight (a i))]
  refine pr_congr fun y => iff_of_eq (congrArg A ?_)
  change (Function.update (1 : ι → Γ) i y * a) = Function.update a i (y * a i)
  ext w
  by_cases hw : w = i <;> simp [hw]

lemma pr_emb [Fintype ι] (f : ι ↪ Fin D) (A : (ι ↪ Fin D) → Prop) :
    pr (fun σ : Equiv.Perm (Fin D) => A (σ • f)) ≤ pr A := by
  have : Nonempty (ι ↪ Fin D) := ⟨f⟩
  choose g hg using fun u : ι ↪ Fin D => Equiv.Perm.exists_smul_eq_embedding f u
  apply pr_mix _ (fun u => Equiv.mulRight (g u))
  intro σ
  refine le_of_eq (Eq.trans ?_ (pr_equiv A (MulAction.toPerm σ)))
  refine pr_congr fun u => ?_
  change A ((σ * g u) • f) ↔ A (σ • u)
  rw [mul_smul,hg]

end

abbrev Shuffle (D : ℕ) := Equiv.Perm (Fin D)

lemma into_count {ι : Type} [Fintype ι] (X : Finset (Fin D)) :
    Fintype.card {g : ι ↪ Fin D // ∀ i, g i ∈ X} ≤ X.card.descFactorial (Fintype.card ι) := by
  let F : {g : ι ↪ Fin D // ∀ i, g i ∈ X} → (ι ↪ X) := fun g =>
    ⟨fun i => ⟨g.val i, g.property i⟩, fun _ _ h => g.val.injective (congrArg Subtype.val h)⟩
  have hinj : Function.Injective F := by
    intro g g' h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    exact congrArg (fun u : ι ↪ X => (u i).val) h
  simpa only [Fintype.card_embedding_eq, Fintype.card_coe] using Fintype.card_le_of_injective F hinj

lemma pr_maps {ι : Type} [Fintype ι] (f : ι ↪ Fin D) (X : Finset (Fin D)) :
    pr (fun σ : Shuffle D => ∀ i, σ (f i) ∈ X) ≤
      (X.card.descFactorial (Fintype.card ι) : ℝ) / D.descFactorial (Fintype.card ι) := by
  refine (pr_emb f (fun g => ∀ i, g i ∈ X)).trans ?_
  rw [pr_card]
  simp only [Fintype.card_embedding_eq, Fintype.card_fin]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (into_count (ι := ι) X)) (by positivity)

lemma pr_inside (W X : Finset (Fin D)) :
    pr (fun σ : Shuffle D => ∀ i ∈ W, σ i ∈ X) ≤
      (X.card.descFactorial W.card : ℝ) / D.descFactorial W.card := by
  let f : W ↪ Fin D := Function.Embedding.subtype (fun i => i ∈ W)
  have he := pr_maps f X
  rw [Fintype.card_coe] at he
  refine le_trans (pr_mono ?_) he
  intro σ h i
  exact h i i.property

/-- Older layers give at most one partner per vertex per layer. -/
def linked (g : Fin D → Fin j → Fin D) (x y : Fin D) : Prop := ∃ i, g x i = y

lemma wedge_count (g : Fin D → Fin j → Fin D) :
    Fintype.card {f : Fin 3 ↪ Fin D // linked g (f 0) (f 1) ∧ linked g (f 0) (f 2)} ≤
      D * j.descFactorial 2 := by
  let A (f : Fin 3 ↪ Fin D) := linked g (f 0) (f 1) ∧ linked g (f 0) (f 2)
  have he (f : {f // A f}) : ∃ t : Fin 2 ↪ Fin j,
      g (f.val 0) (t 0) = f.val 1 ∧ g (f.val 0) (t 1) = f.val 2 := by
    obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := f.property
    have ne : u ≠ v := by
      intro h
      exact (by decide : (1:Fin 3) ≠ 2) (f.val.injective (hu.symm.trans ((congrArg _ h).trans hv)))
    have hinj : Function.Injective ![u,v] := by
      intro x y
      fin_cases x <;> fin_cases y <;> simp [ne,Ne.symm ne]
    exact ⟨⟨_,hinj⟩,hu,hv⟩
  choose t ht using he
  let F (f : {f // A f}) : Fin D × (Fin 2 ↪ Fin j) := (f.val 0,t f)
  have hf : Function.Injective F := by
    intro a b h
    have h₀ : a.val 0 = b.val 0 := congrArg Prod.fst h
    have h₁ : t a = t b := congrArg Prod.snd h
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    fin_cases i
    · exact h₀
    · exact (ht a).1.symm.trans (by rw [h₀,h₁,(ht b).1]; rfl)
    · exact (ht a).2.symm.trans (by rw [h₀,h₁,(ht b).2]; rfl)
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_embedding_eq]
    using Fintype.card_le_of_injective F hf

abbrev Cell := Bool × Bool

def wedge (g : Fin D → Fin j → Fin D) (f : Cell ↪ Fin D) (σ : Shuffle D) (p : Cell) :=
  linked g (σ (f p)) (σ (f (p.1,!p.2))) ∧ linked g (σ (f p)) (σ (f (!p.1,p.2)))

def risk (D j : ℕ) : ℝ := (j.descFactorial 2 : ℝ) / (((D:ℝ)-1)*(D-2))

lemma pr_wedge (hD : 30 ≤ D) (g : Fin D → Fin j → Fin D) (f : Cell ↪ Fin D) (p : Cell) :
    pr (fun σ => wedge g f σ p) ≤ risk D j := by
  let v : Fin 3 → Cell := ![p,(p.1,!p.2),(!p.1,p.2)]
  have hv : Function.Injective v := by
    rcases p with ⟨p,q⟩
    intro a b
    fin_cases a <;> fin_cases b <;> simp [v]
  let w := Function.Embedding.trans (⟨v,hv⟩ : Fin 3 ↪ Cell) f
  let A (u : Fin 3 ↪ Fin D) := linked g (u 0) (u 1) ∧ linked g (u 0) (u 2)
  have he : pr (fun σ => wedge g f σ p) ≤ pr A := pr_emb w A
  refine he.trans ?_
  unfold A
  rw [pr_card]
  simp only [Fintype.card_embedding_eq,Fintype.card_fin]
  refine (div_le_div_of_nonneg_right (Nat.cast_le.mpr (wedge_count g)) (by positivity)).trans ?_
  have hd : (0:ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  simp only [risk, Nat.descFactorial_succ D, Nat.descFactorial_zero, Nat.sub_zero, mul_one,
    Nat.cast_mul, Nat.cast_sub (show 2 ≤ D by omega), Nat.cast_sub (show 1 ≤ D by omega),
    Nat.cast_ofNat,Nat.cast_one]
  rw [show ((D:ℝ)-2)*((D-1)*D) = D*((D-1)*(D-2)) by ring, mul_div_mul_left _ _ hd.ne']

/-! ## Avoiding repeated edges

On a square use either the two rows or the two columns. If both choices
fail, a previously used row and a previously used column meet in a corner. -/

def side (u : Cell ↪ Fin D) (d b : Bool) : Finset (Fin D) :=
  if d then {u (b,false),u (b,true)} else {u (false,b),u (true,b)}

lemma side_card (u : Cell ↪ Fin D) (d b : Bool) : (side u d b).card = 2 := by
  cases d <;> apply card_pair <;> simp

lemma side_mem (u : Cell ↪ Fin D) (p : Cell) (d : Bool) :
    u p ∈ side u d (if d then p.1 else p.2) := by
  rcases p with ⟨a,b⟩
  cases d <;> cases a <;> cases b <;> simp [side]

lemma free_side (B : Finset (Fin D) → Prop) (g : Fin D → Fin j → Fin D)
    (hB : ∀ E, B E → ∀ x ∈ E, ∀ y ∈ E, x ≠ y → linked g x y)
    (f : Cell ↪ Fin D) (σ : Shuffle D) (hw : ∀ p, ¬wedge g f σ p) :
    ∃ d, ∀ b, ¬ B (side (f.trans σ.toEmbedding) d b) := by
  by_contra! h
  obtain ⟨r,hr⟩ := h true
  obtain ⟨c,hc⟩ := h false
  let u := f.trans σ.toEmbedding
  apply hw (r,c)
  constructor
  · exact hB _ hr _ (side_mem u (r,c) true) _ (side_mem u (r,!c) true)
      (u.injective.ne (by simp))
  · exact hB _ hc _ (side_mem u (r,c) false) _ (side_mem u (!r,c) false)
      (u.injective.ne (by simp))

abbrev Row (D : ℕ) := Fin (D/4)

def layout (D : ℕ) : (Row D × Cell) ↪ Fin D :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    simp only [Row, Cell, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    exact Nat.div_mul_le_self D 4))

def boxAt (u : Row D) : Cell ↪ Fin D :=
  ⟨fun p => layout D (u,p), fun _ _ h => congrArg Prod.snd ((layout D).injective h)⟩

def tile (σ : Shuffle D) (u : Row D) : Cell ↪ Fin D := (boxAt u).trans σ.toEmbedding

def arc (σ : Shuffle D) (d : Row D → Bool) (x : Row D × Bool) :=
  side (tile σ x.1) (d x.1) x.2

lemma arc_corner (σ : Shuffle D) (d : Row D → Bool) (x : Row D × Bool)
    (a : Fin D) (ha : a ∈ arc σ d x) :
    ∃ p : Cell, a = σ (layout D (x.1,p)) ∧ x.2 = if d x.1 then p.1 else p.2 := by
  unfold arc side at ha
  split_ifs at ha with h
  · simp only [mem_insert, mem_singleton] at ha
    rcases ha with ha | ha
    · exact ⟨(x.2,false),ha,by simp [h]⟩
    · exact ⟨(x.2,true),ha,by simp [h]⟩
  · simp only [mem_insert, mem_singleton] at ha
    rcases ha with ha | ha
    · exact ⟨(false,x.2),ha,by simp [h]⟩
    · exact ⟨(true,x.2),ha,by simp [h]⟩

lemma arc_unique {σ : Shuffle D} {d : Row D → Bool} {x y : Row D × Bool}
    {a : Fin D} (hx : a ∈ arc σ d x) (hy : a ∈ arc σ d y) : x = y := by
  obtain ⟨p,hp,hx'⟩ := arc_corner σ d x a hx
  obtain ⟨p',hp',hy'⟩ := arc_corner σ d y a hy
  have he := (layout D).injective (σ.injective (hp.symm.trans hp'))
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
  exact Prod.ext h₁ (by rw [hx',hy',h₁,h₂])

lemma arc_partner (σ : Shuffle D) (d : Row D → Bool) (a : Fin D) :
    ∃ b, ∀ x, a ∈ arc σ d x → ∀ y ∈ arc σ d x, a ≠ y → b = y := by
  by_cases h : ∃ x, a ∈ arc σ d x
  · obtain ⟨x,hx⟩ := h
    obtain ⟨u,v,_,he⟩ := card_eq_two.mp (show (arc σ d x).card = 2 from side_card _ _ _)
    refine ⟨if a = u then v else u, fun z hz => ?_⟩
    have hh := arc_unique hz hx
    subst z
    rw [he] at hx ⊢
    simp only [mem_insert,mem_singleton] at hx ⊢
    intro y hy hn
    split_ifs <;> grind
  · exact ⟨a, fun x hx => (h ⟨x,hx⟩).elim⟩

abbrev Draw (t D : ℕ) := Fin t → Shuffle D

abbrev Choice (t D : ℕ) := Fin t → Row D → Bool

def separated (a : Draw t D) (d : Choice t D) (j : ℕ) : Prop :=
  ∀ i : Fin t, i.val < j → ∀ k : Fin t, k.val < i.val →
    ∀ x y, arc (a i) (d i) x ≠ arc (a k) (d k) y

def works (a : Draw t D) (j : ℕ) : Prop := ∃ d, separated a d j

lemma prior (a : Draw t D) (i : Fin t) (σ : Shuffle D)
    (h : works (Function.update a i σ) i.val) : works a i.val := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d,fun u hu v hv => ?_⟩
  have h₁ : u ≠ i := Fin.ne_of_lt hu
  have h₂ : v ≠ i := Fin.ne_of_lt (lt_trans hv hu)
  simpa only [Function.update_of_ne h₁,Function.update_of_ne h₂] using hd u hu v hv

lemma extend (a : Draw t D) (i : Fin t) (σ : Shuffle D) (d : Choice t D)
    (hd : separated a d i.val)
    (g : Fin D → Fin i.val → Fin D)
    (hg : ∀ x (k : Fin i.val) y, x ∈ arc (a (k.castLE i.isLt.le)) (d (k.castLE i.isLt.le)) y →
      ∀ z ∈ arc (a (k.castLE i.isLt.le)) (d (k.castLE i.isLt.le)) y, x ≠ z → g x k = z)
    (hw : ∀ u p, ¬wedge g (boxAt u) σ p) :
    works (Function.update a i σ) (i.val+1) := by
  let B (E : Finset (Fin D)) := ∃ k : Fin t, k.val < i.val ∧ ∃ y, E = arc (a k) (d k) y
  have hb : ∀ E, B E → ∀ x ∈ E, ∀ z ∈ E, x ≠ z → linked g x z := by
    rintro E ⟨k,hk,y,rfl⟩ x hx z hz hn
    exact ⟨⟨k.val,hk⟩,hg x ⟨k.val,hk⟩ y hx z hz hn⟩
  choose c hc using fun u : Row D => free_side B g hb (boxAt u) σ (hw u)
  refine ⟨Function.update d i c,fun u hu v hv x y => ?_⟩
  have hv' : v.val < i.val := by omega
  have nv : v ≠ i := Fin.ne_of_lt hv'
  rw [Function.update_of_ne nv,Function.update_of_ne nv]
  by_cases hh : u = i
  · subst u
    rw [Function.update_self,Function.update_self]
    exact fun e => hc x.1 x.2 ⟨v,hv',y,e⟩
  · rw [Function.update_of_ne hh,Function.update_of_ne hh]
    exact hd u (by omega) v hv x y

lemma step_risk (hD : 30 ≤ D) (i : Fin t) :
    pr (fun a : Draw t D => works a i.val ∧ ¬works a (i.val+1)) ≤
      ((D/4:ℕ) : ℝ) * 4 * risk D i.val := by
  apply pr_slice _ i
  intro a
  obtain ⟨d,hd⟩ : ∃ d, works a i.val → separated a d i.val := by
    by_cases hw : works a i.val
    · obtain ⟨d,hd⟩ := hw
      exact ⟨d,fun _ => hd⟩
    · exact ⟨fun _ _ => false,fun h => (hw h).elim⟩
  choose g hg using fun (x : Fin D) (k : Fin i.val) =>
    arc_partner (a (k.castLE i.isLt.le)) (d (k.castLE i.isLt.le)) x
  let B (u : Row D × Cell) (σ : Shuffle D) := wedge g (boxAt u.1) σ u.2
  have hc : ((univ : Finset (Row D × Cell)).card : ℝ) = ((D/4:ℕ) : ℝ) * 4 := by
    simp [Fintype.card_prod,Row,Cell]
  rw [← hc]
  refine pr_many univ B ?_ (fun u _ => pr_wedge hD g (boxAt u.1) u.2)
  rintro σ ⟨hs,hf⟩
  by_contra! h
  exact hf (extend a i σ d (hd (prior a i σ hs)) g hg (fun u p => h (u,p) (mem_univ _)))

lemma fails_before {a : Draw t D} {m : ℕ} (hm : m ≤ t) (h : ¬works a m) :
    ∃ i : Fin t, works a i.val ∧ ¬works a (i.val+1) := by
  induction m with
  | zero => exact (h ⟨fun _ _ => false, fun i hi => by omega⟩).elim
  | succ m ih =>
    by_cases hw : works a m
    · exact ⟨⟨m,hm⟩,hw,h⟩
    · exact ih (by omega) hw

def edgeBudget (t : ℕ) : ℝ := if t = 1 then 0 else 1/3

lemma edge_failure (hD : 30 ≤ D) (ht : 1 ≤ t) (ht' : t ≤ 4) :
    pr (fun a : Draw t D => ¬works a t) ≤ edgeBudget t := by
  let B (i : Fin t) (a : Draw t D) := works a i.val ∧ ¬works a (i.val+1)
  have hc : ∀ a : Draw t D, ¬works a t → ∃ i ∈ univ, B i a := by
    intro a h
    obtain ⟨i,hi⟩ := fails_before le_rfl h
    exact ⟨i,mem_univ _,hi⟩
  refine (pr_cover univ B hc).trans ((sum_le_sum (fun i _ => step_risk hD i)).trans ?_)
  let den : ℝ := ((D:ℝ)-1)*(D-2)
  have hd : (30:ℝ) ≤ D := by exact_mod_cast hD
  have hp : 0 < den := mul_pos (by linarith) (by linarith)
  have hf : ((D/4:ℕ) : ℝ) * 4 ≤ (D:ℝ) := by exact_mod_cast Nat.div_mul_le_self D 4
  have he : (∑ i : Fin t, (i.val.descFactorial 2 : ℝ)) ≤ if t = 1 then 0 else 8 := by
    interval_cases t <;> norm_num [Fin.sum_univ_succ,Nat.descFactorial]
  change (∑ i : Fin t, _ * ((i.val.descFactorial 2 : ℝ) / den)) ≤ _
  rw [← mul_sum, ← sum_div, ← mul_div_assoc, div_le_iff₀ hp]
  refine (mul_le_mul hf he (by positivity) (by positivity)).trans ?_
  unfold edgeBudget den
  split_ifs
  · simp
  · nlinarith [sq_nonneg ((D:ℝ)-30)]

/-! ## Counting occupied positions -/

abbrev Squares (t D : ℕ) := Fin t × Row D

def positions (I : Finset (Squares t D)) (i : Fin t) : Finset (Fin D) :=
  (((univ.filter fun r : Row D => (i,r) ∈ I) ×ˢ (univ : Finset Cell))).map (layout D)

def inside (I : Finset (Squares t D)) (X : Finset (Fin D)) (a : Draw t D) :=
  ∀ i, ∀ u ∈ positions I i, a i u ∈ X

lemma positions_card (I : Finset (Squares t D)) :
    ∑ i, (positions I i).card = 4*I.card := by
  have he : (∑ i : Fin t, (univ.filter fun r : Row D => (i,r) ∈ I).card) = I.card := by
    simp only [card_filter]
    rw [← Fintype.sum_prod_type (fun k : Squares t D => if k ∈ I then (1:ℕ) else 0), sum_boole]
    simp
  simp only [positions, card_map, card_product, card_univ, Cell, Fintype.card_prod,
    Fintype.card_bool, ← sum_mul, he]
  omega

lemma inside_iff {I : Finset (Squares t D)} {X : Finset (Fin D)} {a : Draw t D} :
    inside I X a ↔ ∀ w ∈ I, ∀ p : Cell, tile (a w.1) w.2 p ∈ X := by
  constructor
  · intro h w hw p
    have hu : layout D (w.2,p) ∈ positions I w.1 :=
      mem_map.mpr ⟨_,mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hw⟩,mem_univ p⟩,rfl⟩
    exact h _ _ hu
  · intro h i u hu
    obtain ⟨⟨r,p⟩,hr,rfl⟩ := mem_map.mp hu
    exact h (i,r) (mem_filter.mp (mem_product.mp hr).1).2 p

lemma inside_size {I : Finset (Squares t D)} {X : Finset (Fin D)} {a : Draw t D}
    (hi : inside I X a) : 4*I.card ≤ t * X.card := by
  rw [← positions_card]
  have h (i : Fin t) : (positions I i).card ≤ X.card :=
    card_le_card_of_injOn (a i) (fun u hu => hi i u hu) (a i).injective.injOn
  simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => h i)

lemma pr_positions (I : Finset (Squares t D)) (X : Finset (Fin D)) :
    pr (inside I X) ≤ ∏ i, (X.card.descFactorial (positions I i).card : ℝ) /
      D.descFactorial (positions I i).card := by
  unfold inside
  rw [pr_pi (fun i (σ : Shuffle D) => ∀ u ∈ positions I i, σ u ∈ X)]
  exact prod_le_prod (fun i _ => by unfold pr; positivity) (fun i _ => pr_inside _ _)

/-! ## A single mean for the falling factorials -/

lemma mean_product {ι : Type} (I : Finset ι) (f : ι → ℝ) (hI : 0 < I.card)
    (hf : ∀ i ∈ I, 0 ≤ f i) {y : ℝ} (hs : ∑ i ∈ I, f i ≤ I.card * y) :
    ∏ i ∈ I, f i ≤ y ^ I.card := by
  have hc : (0:ℝ) < I.card := by exact_mod_cast hI
  have h := Real.geom_mean_le_arith_mean I (fun _ => 1) f
    (by intros; norm_num) (by simpa using hc) hf
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul] at h
  have hp := prod_nonneg hf
  have hk := h.trans ((div_le_iff₀ hc).mpr (by rw [mul_comm]; exact hs))
  simpa only [Real.rpow_inv_natCast_pow hp hI.ne'] using
    pow_le_pow_left₀ (Real.rpow_nonneg hp _) hk I.card

def center (t e : ℕ) : ℝ := 2*(e:ℝ)/t - 1/2

def V (t D e X : ℕ) : ℝ := (((X:ℝ)-center t e)/(D-center t e))^(4*e)

lemma V_nonneg (t D e X : ℕ) : 0 ≤ V t D e X := by
  rw [V,pow_mul]
  positivity

lemma center_lt {X : ℕ} (ht : 0 < t) (hx : 4*e ≤ t*X) : center t e < X := by
  have he : 4*(e:ℝ) ≤ t*(X:ℝ) := by exact_mod_cast hx
  have hh : (0:ℝ) < t := by exact_mod_cast ht
  unfold center
  rw [sub_lt_iff_lt_add, div_lt_iff₀ hh]
  nlinarith

lemma index_sum (n : ℕ) :
    ∑ i ∈ range n, (i:ℝ) = ((n:ℝ)^2-n)/2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,Nat.cast_succ]; ring

def steps (m : Fin t → ℕ) : Finset (Σ _ : Fin t, ℕ) := univ.sigma fun i => range (m i)

lemma mean_index (m : Fin t → ℕ) (ht : 0 < t) (hs : ∑ i, m i = 4*e) :
    ((steps m).card:ℝ) * center t e ≤ ∑ u ∈ steps m, (u.2:ℝ) := by
  have hm : (∑ i, (m i:ℝ)) = 4*(e:ℝ) := by exact_mod_cast hs
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin t => (1:ℝ)) (fun i => (m i:ℝ))
  simp only [one_mul,one_pow,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,hm] at h
  simp only [steps,card_sigma,card_range,hs,sum_sigma,index_sum,←sum_div,sum_sub_distrib,
    hm, Nat.cast_mul,Nat.cast_ofNat,center]
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  field_simp
  nlinarith

lemma tangent {x d z u : ℝ} (hxd : x ≤ d) (hu : u < x) (hz : z < x) :
    (x-u)/(d-u) ≤ (x-z)/(d-z) - (d-x)/(d-z)^2*(u-z) := by
  have hd : 0 < d-u := by linarith
  have he : 0 < d-z := by linarith
  field_simp
  nlinarith only [mul_nonneg (sub_nonneg.mpr hxd) (sq_nonneg (u-z))]

lemma tangent_product {ι : Type} (I : Finset ι) (f : ι → ℝ) (hi : 0 < I.card)
    {x d z : ℝ} (hxd : x ≤ d) (hf : ∀ i ∈ I, f i < x)
    (hz : z < x) (hm : I.card * z ≤ ∑ i ∈ I, f i) :
    (∏ i ∈ I, (x-f i)/(d-f i)) ≤ ((x-z)/(d-z))^I.card := by
  apply mean_product _ _ hi
  · intro i h
    exact div_nonneg (sub_nonneg.mpr (hf i h).le) (sub_nonneg.mpr ((hf i h).le.trans hxd))
  refine (sum_le_sum (s := I) (fun i h => tangent hxd (hf i h) hz)).trans ?_
  rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib, sum_const, sum_const, nsmul_eq_mul,nsmul_eq_mul]
  exact sub_le_self _ (mul_nonneg (div_nonneg (sub_nonneg.mpr hxd) (sq_nonneg _))
    (sub_nonneg.mpr hm))

lemma falling_product {X m : ℕ} (hm : m ≤ X) (hX : X ≤ D) :
    (X.descFactorial m:ℝ) / D.descFactorial m =
      ∏ u ∈ range m, ((X:ℝ)-u)/(D-u) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    Nat.cast_prod, ← prod_div_distrib]
  refine prod_congr rfl fun u hu => ?_
  have h := (mem_range.mp hu).le.trans hm
  rw [Nat.cast_sub h,Nat.cast_sub (h.trans hX)]

lemma fall_bound (m : Fin t → ℕ) {X : ℕ} (he : 0 < e) (ht : 0 < t)
    (hs : ∑ i, m i = 4*e) (hx : 4*e ≤ t*X) (hX : X ≤ D) :
    (∏ i, (X.descFactorial (m i):ℝ) / D.descFactorial (m i)) ≤ V t D e X := by
  by_cases hm : ∀ i, m i ≤ X
  · have hc : (steps m).card = 4*e := by simp [steps, hs]
    have hf : ∀ u ∈ steps m, (u.2:ℝ) < X := by
      intro u hu
      exact_mod_cast lt_of_lt_of_le (mem_range.mp (mem_sigma.mp hu).2) (hm u.1)
    have hb := tangent_product (steps m) (fun u => (u.2:ℝ)) (by rw [hc]; positivity)
      (Nat.cast_le.mpr hX) hf (center_lt ht hx) (mean_index m ht hs)
    rw [hc, steps, prod_sigma] at hb
    refine le_trans (le_of_eq ?_) hb
    exact prod_congr rfl fun i _ => falling_product (hm i) hX
  · push Not at hm
    obtain ⟨i,hi⟩ := hm
    have hz : X.descFactorial (m i) = 0 := Nat.eq_zero_of_not_pos
      (fun h => hi.not_ge (Nat.descFactorial_pos.mp h))
    rw [prod_eq_zero (mem_univ i) (by simp [hz])]
    exact V_nonneg _ _ _ _

lemma inside_bound (I : Finset (Squares t D)) (X : Finset (Fin D))
    (he : I.card = e) (he' : 0 < e) (ht : 0 < t) (hx : 4*e ≤ t*X.card) :
    pr (inside I X) ≤ V t D e X.card := by
  refine (pr_positions I X).trans (fall_bound _ he' ht ?_ hx ?_)
  · rw [← he, ← positions_card]
  · simpa using X.card_le_univ

/-! ## Three ways to count the same obstruction -/

def slots (c : Fin D → Fin H) (C : Finset (Fin H)) := univ.filter fun u => c u ∈ C

def equalSize (c : Fin D → Fin H) (L : ℕ) :=
  ∀ C, (slots c C).card = L * C.card

def small (J : Finset (Squares t D)) (U : Finset (Fin D)) (s : ℕ) (a : Draw t D) :=
  ∃ X ⊆ U, X.card ≤ s ∧ inside J X a

def clustered (J : Finset (Squares t D)) (c : Fin D → Fin H) (h s : ℕ) (a : Draw t D) :=
  ∃ C ∈ univ.powersetCard h, small J (slots c C) s a

def bad (I : Finset (Squares t D)) (c : Fin D → Fin H) (e h s : ℕ) (a : Draw t D) :=
  ∃ J ∈ I.powersetCard e, clustered J c h s a

lemma bad_size {I : Finset (Squares t D)} {c : Fin D → Fin H}
    (hc : equalSize c L) {a : Draw t D} (hb : bad I c e h s a) :
    e ≤ I.card ∧ 4*e ≤ t*s ∧ 4*e ≤ t*(L*h) := by
  obtain ⟨J,hJ,C,hC,X,hX,hs,hi⟩ := hb
  obtain ⟨hj,rfl⟩ := mem_powersetCard.mp hJ
  obtain ⟨_,rfl⟩ := mem_powersetCard.mp hC
  exact ⟨card_le_card hj, (inside_size hi).trans (Nat.mul_le_mul_left _ hs),
    (inside_size hi).trans (Nat.mul_le_mul_left _ ((card_le_card hX).trans_eq (hc C)))⟩

lemma pr_small (J : Finset (Squares t D)) (U : Finset (Fin D))
    (hJ : J.card = e) (he : 0 < e) (ht : 0 < t) (hx : 4*e ≤ t*s) (hs : s ≤ U.card) :
    pr (small J U s) ≤ (U.card.choose s:ℝ) * V t D e s := by
  rw [← card_powersetCard]
  refine pr_many (U.powersetCard s) (inside J) ?_ ?_
  · rintro a ⟨X,hX,hx',hi⟩
    obtain ⟨Y,hY,hu,hy⟩ := exists_subsuperset_card_eq hX hx' hs
    exact ⟨Y,mem_powersetCard.mpr ⟨hu,hy⟩,fun i u p => hY (hi i u p)⟩
  · intro Y hY
    have hh := (mem_powersetCard.mp hY).2
    rw [← hh]
    exact inside_bound J Y hJ he ht (by rw [hh]; exact hx)

/-- Any one of these three tests suffices. -/
def fits (t D P H L e h s : ℕ) (z : ℝ) :=
  (P.choose e:ℝ) * ((H.choose h:ℝ) * V t D e (L*h)) ≤ z ∨
  s ≤ L*h ∧ (P.choose e:ℝ) * ((H.choose h:ℝ) * (((L*h).choose s:ℝ) * V t D e s)) ≤ z ∨
  s ≤ D ∧ (P.choose e:ℝ) * ((D.choose s:ℝ) * V t D e s) ≤ z

lemma pr_bad {I : Finset (Squares t D)} {c : Fin D → Fin H}
    (hc : equalSize c L) (hp : I.card = P)
    (he : 0 < e) (ht : 0 < t) (hx : 4*e ≤ t*s) (hy : 4*e ≤ t*(L*h))
    {z : ℝ} (hf : fits t D P H L e h s z) :
    pr (bad I c e h s) ≤ z := by
  have hj {v : ℝ} (hbound : ∀ J ∈ I.powersetCard e, pr (clustered J c h s) ≤ v) :
      pr (bad I c e h s) ≤ (P.choose e:ℝ) * v := by
    rw [← hp, ← card_powersetCard]
    exact pr_many _ (fun J => clustered J c h s) (fun _ ha => ha) hbound
  have hC (J : Finset (Squares t D)) {v : ℝ}
      (hv : ∀ C, C.card = h → pr (small J (slots c C) s) ≤ v) :
      pr (clustered J c h s) ≤ (H.choose h:ℝ) * v := by
    have hu : ((univ : Finset (Fin H)).powersetCard h).card = H.choose h := by simp
    rw [← hu]
    exact pr_many _ (fun C => small J (slots c C) s) (fun _ ha => ha)
      (fun C hC => hv C (mem_powersetCard.mp hC).2)
  rcases hf with hf | ⟨hs,hf⟩ | ⟨hs,hf⟩
  · refine le_trans (hj fun J hJ => hC J ?_) hf
    intro C hh
    have hy' : (slots c C).card = L*h := by rw [hc C,hh]
    have hb := inside_bound J (slots c C) (mem_powersetCard.mp hJ).2 he ht (by rw [hy']; exact hy)
    rw [hy'] at hb
    refine le_trans (pr_mono ?_) hb
    rintro a ⟨X,hX,_,hi⟩ i u p
    exact hX (hi i u p)
  · refine le_trans (hj fun J hJ => hC J ?_) hf
    intro C hh
    have hy' : (slots c C).card = L*h := by rw [hc C,hh]
    rw [← hy']
    exact pr_small J _ (mem_powersetCard.mp hJ).2 he ht hx (by omega)
  · refine le_trans (hj fun J hJ => ?_) hf
    have hb := pr_small J univ (mem_powersetCard.mp hJ).2 he ht hx (by simpa using hs)
    rw [card_univ,Fintype.card_fin] at hb
    refine le_trans (pr_mono ?_) hb
    rintro a ⟨C,_,X,_,hX,hi⟩
    exact ⟨X,subset_univ _,hX,hi⟩

def rho (t : ℕ) : ℝ := if t = 1 then 5/6 else 4/5

def factor (H h : ℕ) : ℝ := if h < H then 4 else 1

def cost (t H h e : ℕ) := (rho t)^e / factor H h

lemma cost_nonneg (t H h e : ℕ) : 0 ≤ cost t H h e := by
  unfold cost factor rho
  split_ifs <;> positivity

def bounds (t D P H L s q : ℕ) : Prop :=
  ∀ h e : ℕ, 1 ≤ h → h ≤ H → e = q+h → e ≤ P → 4*e ≤ t*s → 4*e ≤ t*(L*h) →
    fits t D P H L e h s (cost t H h e)

/-- The last term, without a divisor of four, is covered by the entire
geometric tail starting at that index. -/
lemma total_cost (hH : 0 < H) (hq : 2 ≤ q) (t : ℕ) :
    edgeBudget t + (∑ i ∈ range H, cost t H (i+1) (q+(i+1))) < 1 := by
  let g (i : ℕ) := rho t ^ (q+(i+1)) / (4*(1-rho t))
  have hr : 3/4 ≤ rho t ∧ rho t < 1 := by unfold rho; split <;> norm_num
  have hp : 0 ≤ rho t := by linarith
  have hd : 0 < 4*(1-rho t) := by linarith
  have hb : ∑ i ∈ range H, cost t H (i+1) (q+(i+1)) ≤ g 0 := by
    conv_lhs => arg 1; rw [← Nat.sub_add_cancel hH]
    rw [sum_range_succ]
    have hfirst : ∑ i ∈ range (H-1), cost t H (i+1) (q+(i+1)) = g 0 - g (H-1) := by
      rw [← sum_range_sub']
      refine sum_congr rfl fun i hi => ?_
      have hh := mem_range.mp hi
      simp only [cost,factor, if_pos (show i+1 < H by omega),g,
        ← Nat.add_assoc q (i+1) 1, pow_succ (rho t) (q+(i+1))]
      have hn : 1 - rho t ≠ 0 := by linarith
      field_simp
    rw [hfirst,sub_add,sub_le_self_iff,sub_nonneg]
    simp only [cost,factor,if_neg (show ¬H-1+1 < H by omega),div_one,g]
    apply (le_div_iff₀ hd).mpr
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  have he : g 0 ≤ rho t ^ 3 / (4*(1-rho t)) :=
    div_le_div_of_nonneg_right (pow_le_pow_of_le_one hp hr.2.le (by omega)) hd.le
  refine lt_of_le_of_lt (add_le_add_right (hb.trans he) _) ?_
  unfold edgeBudget rho
  split <;> norm_num

lemma pick {I : Finset (Squares t D)} {c : Fin D → Fin H}
    (hc : equalSize c L) (hp : I.card = P)
    (ht : 1 ≤ t) (ht' : t ≤ 4) (hD : 30 ≤ D) (hH : 0 < H) (hq : 2 ≤ q)
    (hb : bounds t D P H L s q) :
    ∃ a : Draw t D, works a t ∧ ∀ h, 1 ≤ h → h ≤ H → ¬ bad I c (q+h) h s a := by
  let U (a : Draw t D) := ∃ h, 1 ≤ h ∧ h ≤ H ∧ bad I c (q+h) h s a
  let B (i : ℕ) := bad I c (q+(i+1)) (i+1) s
  have hu : pr U ≤ ∑ i ∈ range H, cost t H (i+1) (q+(i+1)) := by
    have hu' : ∀ a, U a → ∃ i ∈ range H, B i a := by
      rintro a ⟨h,hh,hh',ha⟩
      exact ⟨h-1,mem_range.mpr (by omega),by simpa only [B,Nat.sub_add_cancel hh] using ha⟩
    refine (pr_cover (range H) B hu').trans (sum_le_sum fun i hi => ?_)
    by_cases hw : ∃ a, B i a
    · obtain ⟨a,ha⟩ := hw
      obtain ⟨h₁,h₂,h₃⟩ := bad_size hc ha
      rw [hp] at h₁
      exact pr_bad hc hp (by omega) ht h₂ h₃
        (hb _ _ (by omega) (mem_range.mp hi) rfl h₁ h₂ h₃)
    · push Not at hw
      have hz : pr (B i) = 0 := by simp [pr,hw]
      rw [hz]
      exact cost_nonneg _ _ _ _
  have hbad : pr (fun a : Draw t D => ¬works a t ∨ U a) < 1 :=
    lt_of_le_of_lt ((pr_or (fun a : Draw t D => ¬works a t) U).trans
      (add_le_add (edge_failure hD ht ht') hu)) (total_cost hH hq t)
  obtain ⟨a,ha⟩ := pr_avoid _ hbad
  exact ⟨a, of_not_not fun h => ha (Or.inl h),
    fun h hh hh' hw => ha (Or.inr ⟨h,hh,hh',hw⟩)⟩

/-! ## Recovering the vertex coloring and two lists of edges -/

def design (N P H s q : ℕ) :=
  ∃ c : Fin N → Fin H, Function.Surjective c ∧
    ∃ A B : Fin P ↪ Finset (Fin N),
      (∀ i, (A i).card = 2 ∧ (B i).card = 2) ∧ (∀ i j, A i ≠ B j) ∧
      ∀ S : Finset (Fin N),
        let e := (univ.filter fun i => A i ⊆ S ∧ B i ⊆ S).card
        e ≤ S.card ∧ (S.card = s → e < q + (S.image c).card)

lemma labels (hD : D = L*H) (hL : 0 < L) :
    ∃ c : Fin D → Fin H, equalSize c L ∧ Function.Surjective c := by
  let f : Fin D ≃ Fin H × Fin L :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod,hD,mul_comm])
  refine ⟨fun x => (f x).1, ?_, ?_⟩
  · intro C
    have hu : slots (fun x => (f x).1) C = (C ×ˢ univ).map f.symm.toEmbedding := by
      ext x
      simp only [slots,mem_filter,mem_univ,true_and,mem_map,mem_product,and_true,
        Equiv.toEmbedding_apply]
      constructor
      · intro hx
        exact ⟨f x,hx,f.symm_apply_apply x⟩
      · rintro ⟨u,hu,rfl⟩
        simpa
    rw [hu,card_map,card_product,card_univ,Fintype.card_fin,mul_comm]
  · exact fun a => ⟨f.symm (a,⟨0,hL⟩),by simp⟩

def rowEdge (a : Draw t D) (d : Choice t D) (w : Squares t D) (b : Bool) :=
  arc (a w.1) (d w.1) (w.2,b)

lemma rowEdge_injective {a : Draw t D} {d : Choice t D} (hd : separated a d t)
    {w w' : Squares t D} {b b' : Bool} (he : rowEdge a d w b = rowEdge a d w' b') :
    w = w' ∧ b = b' := by
  obtain ⟨u,r⟩ := w
  obtain ⟨v,l⟩ := w'
  change arc (a u) (d u) (r,b) = arc (a v) (d v) (l,b') at he
  rcases lt_trichotomy u v with h | h | h
  · exact (hd v v.isLt u h _ _ he.symm).elim
  · subst v
    have hc : (arc (a u) (d u) (r,b)).card = 2 := side_card _ _ _
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (arc (a u) (d u) (r,b)).card by omega)
    have hy : x ∈ arc (a u) (d u) (l,b') := he ▸ hx
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (arc_unique hx hy)
    exact ⟨rfl,rfl⟩
  · exact (hd u u.isLt v h _ _ he).elim

lemma active_count (a : Draw t D) (d : Choice t D) (f : Fin P ↪ Squares t D)
    (g : Fin D ↪ Fin N) (S : Finset (Fin N)) (J : Finset (Fin P))
    (hJ : ∀ i ∈ J, ∀ b, (rowEdge a d (f i) b).map g ⊆ S) :
    inside (J.map f) (S.preimage g g.injective.injOn) a := by
  rw [inside_iff]
  intro w hw p
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hw
  apply mem_preimage.mpr
  let r := f i
  let y := d r.1 r.2
  exact hJ i hi (if y then p.1 else p.2)
    (mem_map.mpr ⟨_,side_mem (tile (a r.1) r.2) p y,rfl⟩)

lemma good_counts (a : Draw t D) (f : Fin P ↪ Squares t D)
    (g : Fin D ↪ Fin N) (c : Fin D → Fin H) (l : Fin N → Fin H)
    (he : ∀ x, l (g x) = c x)
    (hc : ∀ h, 1 ≤ h → h ≤ H → ¬ bad (univ.map f) c (q+h) h s a)
    (ht : t ≤ 4) (hs : 0 < s) (S : Finset (Fin N)) (J : Finset (Fin P))
    (hi : inside (J.map f) (S.preimage g g.injective.injOn) a) :
    J.card ≤ S.card ∧ (S.card = s → J.card < q + (S.image l).card) := by
  let X := S.preimage g g.injective.injOn
  have hx : X.card ≤ S.card :=
    card_le_card_of_injOn g (fun _ hu => mem_preimage.mp hu) g.injective.injOn
  constructor
  · have hh := (inside_size hi).trans (Nat.mul_le_mul ht hx)
    rw [card_map] at hh
    omega
  · intro hS
    by_contra! hJ
    have ha : 1 ≤ (S.image l).card := card_pos.mpr
      ((card_pos.mp (by omega : 0 < S.card)).image l)
    have hb : (S.image l).card ≤ H := by simpa using (S.image l).card_le_univ
    obtain ⟨T,hT,hT'⟩ := exists_subset_card_eq
      (show q + (S.image l).card ≤ (J.map f).card by rw [card_map]; exact hJ)
    have hu : J.map f ⊆ univ.map f := by
      intro w hw
      obtain ⟨i,_,rfl⟩ := mem_map.mp hw
      exact mem_map.mpr ⟨i,mem_univ _,rfl⟩
    apply hc _ ha hb
    refine ⟨T,mem_powersetCard.mpr ⟨hT.trans hu,hT'⟩,
      S.image l,mem_powersetCard.mpr ⟨subset_univ _,rfl⟩, X,?_,hx.trans_eq hS,?_⟩
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨g u,mem_preimage.mp hu,he u⟩⟩
    · exact inside_iff.mpr fun w hw p => inside_iff.mp hi w (hT hw) p

theorem random_design (hd : D = L*H) (hD : 30 ≤ D) (hn : D ≤ N)
    (hH : 0 < H) (hL : 0 < L) (hq : 2 ≤ q) (hs : 0 < s) (ht : 1 ≤ t) (ht' : t ≤ 4)
    (hp : P ≤ t*(D/4)) (hb : bounds t D P H L s q) : design N P H s q := by
  obtain ⟨c,hc,sc⟩ := labels hd hL
  let g := Fin.castLEEmb hn
  let l := Function.extend g c (fun _ => ⟨0,hH⟩)
  have he (x) : l (g x) = c x := g.injective.extend_apply _ _ x
  have sl : Function.Surjective l := by
    intro b
    obtain ⟨x,rfl⟩ := sc b
    exact ⟨g x,he x⟩
  let f : Fin P ↪ Squares t D := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [Squares,Row,Fintype.card_prod] using hp))
  have hi : (univ.map f).card = P := by simp
  obtain ⟨a,⟨d,hd'⟩,ha⟩ := pick hc hi ht ht' hD hH hq hb
  let F (b : Bool) : Fin P ↪ Finset (Fin N) := ⟨fun i => (rowEdge a d (f i) b).map g, by
    intro i j h
    exact f.injective (rowEdge_injective hd' (map_injective g h)).1⟩
  refine ⟨l,sl,F true,F false,?_,?_,?_⟩
  · have hh (i : Fin P) (b : Bool) : (F b i).card = 2 := by
      change ((rowEdge a d (f i) b).map g).card = 2
      rw [card_map]
      exact side_card _ _ _
    exact fun i => ⟨hh i true,hh i false⟩
  · intro i j h
    exact (by decide : true ≠ false) (rowEdge_injective hd' (map_injective g h)).2
  · intro S
    refine good_counts a f g c l he ha ht' hs S _ (active_count a d f g S _ ?_)
    intro i hi b
    cases b
    · exact (mem_filter.mp hi).2.2
    · exact (mem_filter.mp hi).2.1

end

end ColorLayers
