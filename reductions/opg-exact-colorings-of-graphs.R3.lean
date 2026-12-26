import OMAStatements.S_opg_exact_colorings_of_graphs

-- Reduction opg-exact-colorings-of-graphs.R3 of Exact colorings of graphs
-- Credit: @Valdemar1703
-- Source: https://www.openproblemgarden.org/op/exact_colorings_of_graphs

/-!
# Exact colorings by induction on a finite palette

The diagonal of a finite core gives the colors to an infinite monochromatic
tail. The tail has color none. Thus a core using U other colors and avoiding
V on every restriction refutes P (U+1) (V+1). Disjoint unions add the two
counts, which lets us strip off a whole rainbow clique and recurse.

Write T(j) = j(j+1)/2. Express the two counts as
  U = T(n) - p = n.choose 2 + u,
  V = T(k) - q = k.choose 2 + v,
where 1 ≤ u ≤ n and 1 ≤ v ≤ k. Link colors, cyclic sums, two-vertex
groups, paths and a special vertex handle the elementary ranges. In
particular, the gap left by recursion satisfies u-v ≥ k-1. Placing the
two-vertex groups in columns gives a second separation bound. Sparse
four-sets treat the unbounded range.

H1 asks for cores at the two smallest target deficits. H2 and H3 only
ask for finite designs of paired edges. For these designs the restrictive
count is needed on sets of just one size. The last regime has bounded
ratio and both separation inequalities. See all_cores for the case split.

Infinite Ramsey lemmas from @Air-crypto. Sparse four-set estimates and
repainting from @treybeathard-jpg. Both groups of lemmas are credited
inline. See also Žarko Ranđelović, https://arxiv.org/abs/2512.04233 and
the project notes of @DTitovAI, @brennanmceachran, @samuelkahessay,
@Ho2ru and @Cameron-Lyons on finite cores and triangular deficits.
-/

-- The following three lemmas are due to @Air-crypto (R2).
open Filter
open scoped Sym2
namespace OMA.R_opg_exact_colorings_of_graphs_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.lean#L23-L56 (via LTS Wiki)
lemma stableTail {c : ℕ} (col : Sym2 ℕ → Fin c) (A : Finset ℕ) :
    ∃ (d : Fin c) (label : ℕ → Fin c) (T : Set ℕ), T.Infinite ∧ Disjoint (A : Set ℕ) T ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → col s(x, y) = d) ∧
      (∀ x ∈ A, ∀ y ∈ T, col s(x, y) = label x) := by
  classical
  have hrow (x : ℕ) : ∃ k : Fin c, ∀ᶠ y in (hyperfilter ℕ).toFilter, col s(x,y) = k :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun y => ⟨_, rfl⟩)
  choose label hlabel using hrow
  obtain ⟨d, hd⟩ : ∃ d : Fin c, ∀ᶠ y in (hyperfilter ℕ).toFilter, label y = d :=
    Ultrafilter.eventually_exists_iff.mp (Eventually.of_forall fun y => ⟨_, rfl⟩)
  let P (y : ℕ) := label y = d ∧ y ∉ A ∧ ∀ x ∈ A, col s(x,y) = label x
  have hP : ∀ᶠ y in (hyperfilter ℕ).toFilter, P y :=
    hd.and ((show ∀ᶠ y in (hyperfilter ℕ).toFilter, y ∉ A from A.finite_toSet.compl_mem_hyperfilter).and
      ((eventually_all_finset A).mpr (fun x _ => hlabel x)))
  have hNext (B : Finset ℕ) (hB : ∀ x ∈ B, P x) :
      ∃ y, P y ∧ ∀ x ∈ B, x < y ∧ col s(x,y) = d := by
    have ev (x : ℕ) (hx : x ∈ B) :
        ∀ᶠ y in (hyperfilter ℕ).toFilter, x < y ∧ col s(x,y) = d :=
      (show ∀ᶠ y in (hyperfilter ℕ).toFilter, x < y from
        Nat.hyperfilter_le_atTop (eventually_gt_atTop x)).and
        ((hB x hx).1 ▸ hlabel x)
    exact (hP.and ((eventually_all_finset B).mpr ev)).exists
  obtain ⟨f, hf, hrel⟩ := exists_seq_of_forall_finset_exists P
    (fun x y => x < y ∧ col s(x,y) = d) hNext
  have hmono : StrictMono f := fun _ _ hij => (hrel _ _ hij).1
  refine ⟨d, label, Set.range f, Set.infinite_range_of_injective hmono.injective, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr (fun _ hx ⟨i, hi⟩ => (hf i).2.1 (hi ▸ hx))
  · rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩ hne
    rcases lt_or_gt_of_ne (fun h => hne (congrArg f h)) with hij | hji
    · exact (hrel _ _ hij).2
    · rw [Sym2.eq_swap]
      exact (hrel _ _ hji).2
  · rintro x hx _ ⟨i,rfl⟩
    exact (hf i).2.2 x hx


/-- A finite set adjoined to a stabilized infinite set sees the marked-base, cross,
and internal colours. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.lean#L61-L82 (via LTS Wiki)
lemma colors_union {c : ℕ} (col : Sym2 ℕ → Fin c) (T : Set ℕ) (A : Set ℕ)
    (d : Fin c) (lab : ℕ → Fin c) (hT : T.Infinite) (hdis : Disjoint A T)
    (hmono : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → col s(x,y) = d)
    (hcross : ∀ x ∈ A, ∀ y ∈ T, col s(x,y) = lab x) :
    {k | ∃ x ∈ A ∪ T, ∃ y ∈ A ∪ T, x ≠ y ∧ col s(x,y) = k} =
      ({d} : Set (Fin c)) ∪ (lab '' A) ∪ {k | ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ col s(x,y) = k} := by
  ext k
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff, Set.mem_image]
  constructor
  · rintro ⟨x, hx, y, hy, hne, rfl⟩
    rcases hx with hxa | hxt <;> rcases hy with hya | hyt
    · exact Or.inr ⟨x, hxa, y, hya, hne, rfl⟩
    · exact Or.inl (Or.inr ⟨x,hxa,(hcross x hxa y hyt).symm⟩)
    · exact Or.inl (Or.inr ⟨y,hya,by rw [Sym2.eq_swap, hcross y hya x hxt]⟩)
    · exact Or.inl (Or.inl (hmono x hxt y hyt hne))
  · rintro ((rfl | ⟨x, hx, rfl⟩) | ⟨x, hx, y, hy, hne, hcol⟩)
    · obtain ⟨x, hx⟩ := hT.nonempty
      obtain ⟨y,hy,hyx⟩ := hT.nontrivial.exists_ne x
      exact ⟨x,Or.inr hx,y,Or.inr hy,Ne.symm hyx,hmono x hx y hy (Ne.symm hyx)⟩
    · obtain ⟨y,hy⟩ := hT.nonempty
      exact ⟨x,Or.inl hx,y,Or.inr hy,fun e => Set.disjoint_left.mp hdis hx (e ▸ hy),hcross x hx y hy⟩
    · exact ⟨x,Or.inl hx,y,Or.inl hy,hne,hcol⟩


open OMA.S_opg_exact_colorings_of_graphs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.lean#L87-L132 (via LTS Wiki)
lemma twoColorsFromTail {c : ℕ} (hc : 2 ≤ c) : P c 2 := by
  classical
  intro col hcol
  choose x hx y hy hne hedge using (fun k : Fin c => show k ∈ colorsOn col Set.univ by rw [hcol]; trivial)
  let A : Finset ℕ := Finset.univ.image x ∪ Finset.univ.image y
  obtain ⟨d, lab, T, hT, hd, hm, hl⟩ := stableTail col A
  have hsub (B : Set ℕ) (hB : B ⊆ A) :
      colorsOn col (B ∪ T) = ({d} : Set (Fin c)) ∪ lab '' B ∪ colorsOn col B :=
    colors_union col T B d lab hT (hd.mono_left hB) hm (fun z h => hl z (hB h))
  have one_pair (k : Fin c) (hk : k ≠ d) :
      ({d,k} : Set (Fin c)).ncard = 2 := by
    rw [Set.ncard_insert_of_notMem (by simp [Ne.symm hk]), Set.ncard_singleton]
  by_cases h : ∃ z ∈ A, lab z ≠ d
  · obtain ⟨z,hz,hne⟩ := h
    refine ⟨{z} ∪ T, hT.mono Set.subset_union_right, ?_⟩
    rw [hsub {z} (Set.singleton_subset_iff.mpr hz)]
    have he : colorsOn col {z} = ∅ := by simp [colorsOn]
    simpa [he, Set.union_comm ({d} : Set (Fin c))] using one_pair (lab z) hne
  · push Not at h
    obtain ⟨k,hk⟩ : ∃ k : Fin c, k ≠ d := by
      let : Nontrivial (Fin c) := Fin.nontrivial_iff_two_le.mpr hc
      exact exists_ne d
    have hxA : x k ∈ A := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    have hyA : y k ∈ A := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    let B : Set ℕ := {x k,y k}
    have hBA : B ⊆ A := by
      intro z hz
      simp [B] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcolB : colorsOn col B = {k} := by
      ext u
      simp only [colorsOn, Set.mem_ofPred_eq, B, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, hu | hu, v, hv | hv, huv, he⟩ <;> subst u <;> subst v
        · exact (huv rfl).elim
        · exact he.symm.trans (hedge k)
        · rw [Sym2.eq_swap, hedge k] at he
          exact he.symm
        · exact (huv rfl).elim
      · intro heq
        subst u
        exact ⟨x k, Or.inl rfl, y k, Or.inr rfl, hne k, hedge k⟩
    have hlB : lab '' B = {d} := by simp [B, Set.image_insert_eq, h _ hxA, h _ hyA]
    refine ⟨B ∪ T, hT.mono Set.subset_union_right, ?_⟩
    rw [hsub B hBA, hcolB, hlB, Set.union_self]
    simpa [Set.union_comm ({d} : Set (Fin c))] using one_pair k hk

open Finset

section Core

variable {X Y A B : Type} [DecidableEq A] [DecidableEq B]

lemma palette_mem (f : Sym2 X → Option A) (S : Finset X) (a : A) :
    a ∈ eraseNone (S.sym2.image f) ↔ ∃ x ∈ S, ∃ y ∈ S, f s(x,y) = some a := by
  rw [mem_eraseNone, mem_image]
  constructor
  · rintro ⟨e, he, hf⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      obtain ⟨hx, hy⟩ := mk_mem_sym2_iff.mp he
      exact ⟨x, hx, y, hy, hf⟩
  · rintro ⟨x, hx, y, hy, hf⟩
    exact ⟨s(x,y), mk_mem_sym2_iff.mpr ⟨hx,hy⟩, hf⟩

lemma palette_mono (f : Sym2 X → Option A) {S T : Finset X} (h : S ⊆ T) :
    eraseNone (S.sym2.image f) ⊆ eraseNone (T.sym2.image f) :=
  eraseNone.monotone (image_mono f (sym2_mono h))

lemma palette_bound (f : Sym2 X → Option A) (S : Finset X) :
    (eraseNone (S.sym2.image f)).card ≤ (S.card+1).choose 2 := by
  rw [← card_sym2]
  exact (card_eraseNone_le _).trans card_image_le

/-- Two cores can be juxtaposed without introducing any further color.
The sum works for every selected set, without an endpoint condition. -/
lemma direct_sum (f : Sym2 X → Option A) (g : Sym2 Y → Option B) :
    ∃ h : Sym2 (X ⊕ Y) → Option (A ⊕ B), ∀ S : Finset (X ⊕ Y),
      (eraseNone (S.sym2.image h)).card =
        (eraseNone (S.toLeft.sym2.image f)).card +
        (eraseNone (S.toRight.sym2.image g)).card := by
  let t : X ⊕ Y → X ⊕ Y → Option (A ⊕ B)
    | .inl x, .inl y => (f s(x,y)).map Sum.inl
    | .inr x, .inr y => (g s(x,y)).map Sum.inr
    | _, _ => none
  have ht (x y) : t x y = t y x := by
    cases x <;> cases y <;> simp only [t, Sym2.eq_swap]
  let h := Sym2.lift ⟨t, ht⟩
  refine ⟨h, fun S => ?_⟩
  suffices eraseNone (S.sym2.image h) =
      (eraseNone (S.toLeft.sym2.image f)).disjSum (eraseNone (S.toRight.sym2.image g)) by
    rw [this, card_disjSum]
  ext c
  cases c with
  | inl a =>
    rw [mem_disjSum, palette_mem]
    simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false,
      exists_eq_right, palette_mem, mem_toLeft]
    constructor
    · rintro ⟨x,hx,y,hy,he⟩
      cases x <;> cases y <;> simp [h, t] at he
      exact ⟨_,hx,_,hy,he⟩
    · rintro ⟨x,hx,y,hy,he⟩
      exact ⟨_,hx,_,hy,by simp [h, t, he]⟩
  | inr b =>
    rw [mem_disjSum, palette_mem]
    simp only [Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or,
      exists_eq_right, palette_mem, mem_toRight]
    constructor
    · rintro ⟨x,hx,y,hy,he⟩
      cases x <;> cases y <;> simp [h, t] at he
      exact ⟨_,hx,_,hy,he⟩
    · rintro ⟨x,hx,y,hy,he⟩
      exact ⟨_,hx,_,hy,by simp [h, t, he]⟩

/-- No positive colors are charged between different components. The
first component in this lemma has spectrum consisting of triangular numbers. -/
lemma remove_triangle {u v n k : ℕ} (hkv : v < k) (hu : u < v+k-1)
    (ih : ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ v) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  obtain ⟨Y, B, iY, dB, g, hg, hav⟩ := ih
  classical
  let f : Sym2 (Fin (n-1)) → Option (Sym2 (Fin (n-1))) := some
  obtain ⟨h,hh⟩ := direct_sum f g
  have hr (S : Finset (Fin (n-1))) :
      (eraseNone (S.sym2.image f)).card = (S.card+1).choose 2 := by
    simp [f, card_sym2]
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · rw [hh, toLeft_univ, toRight_univ, hr, card_univ, Fintype.card_fin, hg]
    cases n with
    | zero => rfl
    | succ n => rfl
  · intro S eq
    rw [hh, hr] at eq
    have le := card_le_card (palette_mono g (subset_univ S.toRight))
    rw [hg] at le
    rcases lt_trichotomy (S.toLeft.card+1) k with hlt | he | hgt
    · have h₀ := Nat.choose_le_choose 2 (show S.toLeft.card+1 ≤ k-1 by omega)
      have h₁ : k.choose 2 = k-1 + (k-1).choose 2 := by
        simpa [Nat.choose_one_right, Nat.sub_add_cancel (show 1 ≤ k by omega)] using
          Nat.choose_succ_succ (k-1) 1
      omega
    · rw [he] at eq
      exact hav _ (Nat.add_left_cancel eq)
    · have h₀ := Nat.choose_le_choose 2 (show k+1 ≤ S.toLeft.card+1 by omega)
      have h₁ : (k+1).choose 2 = k + k.choose 2 := by
        simpa using Nat.choose_succ_succ k 1
      omega

/-- The diagonal stores the color of links to an infinite monochromatic
tail. Every infinite set witnesses that color at each of its core vertices. -/
lemma expand_core {U V : ℕ} (H : ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = U ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ V) :
    ¬ P (U+1) (V+1) := by
  obtain ⟨X,A,iX,dA,f,hU,hV⟩ := H
  classical
  let L (S : Finset X) := insertNone (eraseNone (S.sym2.image f))
  let C := L univ
  have hc : C.card = U+1 := by simp only [C, L, card_insertNone, hU]
  let e := Finset.equivFinOfCardEq hc
  let g : Option A → Fin (U+1) := fun c => if h : c ∈ C then e ⟨c,h⟩ else 0
  have hg : Set.InjOn g ↑C := by
    intro a ha b hb he
    change a ∈ C at ha
    change b ∈ C at hb
    simp only [g, dif_pos ha, dif_pos hb] at he
    exact congrArg Subtype.val (e.injective he)
  let i : X ↪ ℕ := (Fintype.equivFin X).toEmbedding.trans Fin.valEmbedding
  let p (x : ℕ) : Option X := if h : x ∈ Set.range i then some h.choose else none
  have pi (x : X) : p (i x) = some x := by
    have h : i x ∈ Set.range i := ⟨x,rfl⟩
    simp only [p, dif_pos h, i.injective h.choose_spec]
  have po (x : ℕ) (hx : x ∉ Set.range i) : p x = none := dif_neg hx
  let link : Option X → Option X → Option A
    | some x, some y => f s(x,y)
    | none, some x => f s(x,x)
    | some x, none => f s(x,x)
    | none, none => none
  have symm (x y) : link x y = link y x := by
    cases x <;> cases y <;> simp only [link, Sym2.eq_swap]
  let col : Sym2 ℕ → Fin (U+1) :=
    Sym2.lift ⟨fun x y => g (link (p x) (p y)), fun x y => congrArg g (symm _ _)⟩
  let core (T : Set ℕ) := univ.filter (fun x => i x ∈ T)
  have hcT (T : Set ℕ) (hT : T.Infinite) :
      (colorsOn col T).ncard = (eraseNone ((core T).sym2.image f)).card + 1 := by
    obtain ⟨a,ha,b,hb,hab⟩ := (hT.sdiff (Set.finite_range i)).nontrivial
    have cover (x : ℕ) (hx : x ∈ T) :
        p x = none ∨ ∃ u ∈ core T, p x = some u := by
      by_cases h : x ∈ Set.range i
      · obtain ⟨u,rfl⟩ := h
        exact Or.inr ⟨u,mem_filter.mpr ⟨mem_univ _,hx⟩,pi u⟩
      exact Or.inl (po _ h)
    have mem (x y : X) (hx : x ∈ core T) (hy : y ∈ core T) : f s(x,y) ∈ L (core T) := by
      cases h : f s(x,y) with
      | none => exact none_mem_insertNone
      | some z => exact some_mem_insertNone.mpr ((palette_mem _ _ _).mpr ⟨x,hx,y,hy,h⟩)
    have eq : colorsOn col T = g '' (L (core T) : Set (Option A)) := by
      ext k
      constructor
      · rintro ⟨x,hx,y,hy,_,rfl⟩
        refine ⟨link (p x) (p y), ?_, rfl⟩
        change link (p x) (p y) ∈ L (core T)
        rcases cover _ hx with h|⟨u,hu,h⟩ <;> rcases cover _ hy with j|⟨v,hv,j⟩ <;> rw [h,j]
        · exact none_mem_insertNone
        · exact mem _ _ hv hv
        · exact mem _ _ hu hu
        · exact mem _ _ hu hv
      · rintro ⟨z,hz,rfl⟩
        change z ∈ L (core T) at hz
        cases z with
        | none =>
          refine ⟨a,ha.1,b,hb.1,hab,?_⟩
          change g (link (p a) (p b)) = _
          rw [po _ ha.2, po _ hb.2]
        | some z =>
          obtain ⟨x,hx,y,hy,he⟩ := (palette_mem f (core T) z).mp (some_mem_insertNone.mp hz)
          by_cases h : x = y
          · subst y
            refine ⟨i x,(mem_filter.mp hx).2,a,ha.1,fun j => ha.2 ⟨_,j⟩,?_⟩
            change g (link (p (i x)) (p a)) = _
            rw [pi, po _ ha.2]
            exact congrArg g he
          · refine ⟨i x,(mem_filter.mp hx).2,i y,(mem_filter.mp hy).2,i.injective.ne h,?_⟩
            change g (link (p (i x)) (p (i y))) = _
            rw [pi,pi]
            exact congrArg g he
    have sub : (L (core T) : Set (Option A)) ⊆ ↑C :=
      Finset.coe_subset.mpr (insertNone.monotone (palette_mono f (subset_univ _)))
    rw [eq, (hg.mono sub).ncard_image, Set.ncard_coe_finset]
    exact card_insertNone _
  intro hp
  have full : colorsOn col Set.univ = Set.univ := by
    refine Set.eq_of_subset_of_ncard_le (Set.subset_univ _) ?_
    have he : core Set.univ = univ := by simp [core]
    rw [hcT _ Set.infinite_univ, he, hU, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  obtain ⟨T,ht,he⟩ := hp col full
  rw [hcT T ht] at he
  exact hV _ (Nat.succ.inj he)

end Core

section Decorations

variable {X A B : Type} [DecidableEq X] [DecidableEq A] [DecidableEq B]

lemma mem_edges (a : Sym2 X → A) (S : Finset X) (c : A) :
    c ∈ (S.sym2.filter fun e => ¬e.IsDiag).image a ↔
      ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ a s(x,y) = c := by
  rw [mem_image]
  constructor
  · rintro ⟨e,he,hc⟩
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff] at he
      exact ⟨x,he.1.1,y,he.1.2,he.2,hc⟩
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    exact ⟨s(x,y), mem_filter.mpr ⟨mk_mem_sym2_iff.mpr ⟨hx,hy⟩,
      fun h => hxy (Sym2.mk_isDiag_iff.mp h)⟩, rfl⟩

lemma count_edges (S : Finset X) :
    (S.sym2.filter fun e => ¬e.IsDiag).card = S.card.choose 2 := by
  have hd : (S.sym2.filter Sym2.IsDiag) = S.image Sym2.diag := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [mem_filter, mk_mem_sym2_iff, Sym2.mk_isDiag_iff, mem_image]
      constructor
      · rintro ⟨⟨hx,_⟩,rfl⟩
        exact ⟨_,hx,rfl⟩
      · rintro ⟨z,hz,he⟩
        have h : s(x,y).IsDiag := by rw [← he]; exact Sym2.mk_isDiag_iff.mpr rfl
        have h' : s(x,y) ∈ S.sym2 := by rw [← he]; exact mk_mem_sym2_iff.mpr ⟨hz,hz⟩
        exact ⟨mk_mem_sym2_iff.mp h', Sym2.mk_isDiag_iff.mp h⟩
  have h := card_filter_add_card_filter_not (s := S.sym2) Sym2.IsDiag
  have step : (S.card+1).choose 2 = S.card + S.card.choose 2 := by
    simpa using Nat.choose_succ_succ S.card 1
  rw [hd, card_image_of_injective _ Sym2.diag_injective, card_sym2, step] at h
  exact Nat.add_left_cancel h

/-- Distinguish the colors of the internal edges from all link colors.
Links may be blank, and a color may be repeated in either palette. -/
lemma decorate (a : Sym2 X → A) (b : X → Option B) :
    ∃ h : Sym2 X → Option (A ⊕ B), ∀ S : Finset X,
      (eraseNone (S.sym2.image h)).card =
        ((S.sym2.filter fun e => ¬e.IsDiag).image a).card +
        (eraseNone (S.image b)).card := by
  let t (x y : X) := if x = y then (b x).map (Sum.inr : B → A ⊕ B)
    else some (Sum.inl (a s(x,y)))
  have ht (x y : X) : t x y = t y x := by
    by_cases h : x = y
    · subst y; rfl
    simp only [t, if_neg h, if_neg (Ne.symm h), Sym2.eq_swap]
  let h := Sym2.lift ⟨t, ht⟩
  refine ⟨h, fun S => ?_⟩
  suffices eraseNone (S.sym2.image h) =
      ((S.sym2.filter fun e => ¬e.IsDiag).image a).disjSum (eraseNone (S.image b)) by
    rw [this, card_disjSum]
  ext c
  rw [palette_mem, mem_disjSum]
  cases c with
  | inl c =>
    simp only [Sum.inl.injEq, reduceCtorEq, and_false, exists_false, or_false,
      exists_eq_right, mem_edges]
    constructor
    · rintro ⟨x,hx,y,hy,he⟩
      by_cases hxy : x = y
      · simp [h,t,hxy] at he
      · exact ⟨x,hx,y,hy,hxy,by simpa [h,t,hxy] using he⟩
    · rintro ⟨x,hx,y,hy,hxy,he⟩
      exact ⟨x,hx,y,hy,by simp [h,t,hxy,he]⟩
  | inr c =>
    simp only [Sum.inr.injEq, reduceCtorEq, and_false, exists_false, false_or,
      exists_eq_right, mem_eraseNone, mem_image]
    constructor
    · rintro ⟨x,hx,y,hy,he⟩
      by_cases hxy : x = y
      · exact ⟨x,hx,by simpa [h,t,hxy] using he⟩
      · simp [h,t,hxy] at he
    · rintro ⟨x,hx,he⟩
      exact ⟨x,hx,x,hx,by simp [h,t,he]⟩

end Decorations

lemma next_triangle (n : ℕ) : (n+1).choose 2 = n + n.choose 2 := by
  simpa using Nat.choose_succ_succ n 1

/-- A surjection on the links realizes any chosen number of link colors.
On a selection missing d vertices it has lost at most d colors. -/
lemma link_budget {n u : ℕ} (h : 0 < u) (hu : u ≤ n) :
    ∃ b : Fin n → Fin u, univ.image b = univ ∧
      ∀ S : Finset (Fin n), S.card + u ≤ n + (S.image b).card := by
  let b : Fin n → Fin u := fun x => ⟨x.val % u, Nat.mod_lt _ h⟩
  have full : univ.image b = univ := by
    refine image_univ_of_surjective ?_
    intro x
    exact ⟨⟨x.val,lt_of_lt_of_le x.isLt hu⟩, Fin.ext (Nat.mod_eq_of_lt x.isLt)⟩
  refine ⟨b,full,fun S => ?_⟩
  have sub := subset_univ S
  have eq := congrArg (image b) (union_sdiff_of_subset sub)
  rw [image_union, full] at eq
  have hi := card_union_le (S.image b) ((univ \ S).image b)
  rw [eq,card_univ,Fintype.card_fin] at hi
  have hl : ((univ \ S).image b).card ≤ (univ \ S).card := card_image_le
  rw [card_sdiff_of_subset sub, card_univ, Fintype.card_fin] at hl
  have hs := card_le_univ S
  rw [Fintype.card_fin] at hs
  omega

lemma unequal_remainders {n k u v : ℕ} (hu : 0 < u) (hun : u ≤ n)
    (hv : 0 < v) (hvk : v ≤ k) (gap : n+v < k+u ∨ u < v) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  obtain ⟨b,hb,hb'⟩ := link_budget hu hun
  obtain ⟨h,hh⟩ := decorate (id : Sym2 (Fin n) → _) (some ∘ b)
  have he (S : Finset (Fin n)) :
      (eraseNone (S.sym2.image h)).card = S.card.choose 2 + (S.image b).card := by
    rw [hh, image_id, count_edges, ← image_image, eraseNone_image_some]
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · rw [he, hb, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
  · intro S eq
    rw [he] at eq
    rcases lt_trichotomy S.card k with hlt | heq | hgt
    · have h₁ := Nat.choose_le_choose 2 (show S.card+1 ≤ k by omega)
      rw [next_triangle] at h₁
      have h₂ : (S.image b).card ≤ S.card := card_image_le
      omega
    · have h₁ := hb' S
      have h₂ := card_le_univ (S.image b)
      rw [Fintype.card_fin] at h₂
      rw [heq] at eq
      omega
    · have h₁ := Nat.choose_le_choose 2 (show k+1 ≤ S.card by omega)
      rw [next_triangle] at h₁
      have h₂ := card_pos.mpr ((card_pos.mp (show 0 < S.card by omega)).image b)
      omega

/-- Distinct edges through any vertex have distinct sums. Consequently
no induced subgraph sees exactly two internal colors. -/
lemma sum_edges {B : ℕ} [NeZero B] (hB : 2 < B) :
    let a : Sym2 (ZMod B) → ZMod B := Sym2.add
    ((univ.sym2.filter fun e => ¬e.IsDiag).image a).card = B ∧
      ∀ S : Finset (ZMod B), ((S.sym2.filter fun e => ¬e.IsDiag).image a).card ≠ 2 := by
  intro a
  constructor
  · have all : (univ.sym2.filter fun e => ¬e.IsDiag).image a = univ := by
      apply eq_univ_of_forall
      intro c
      rw [mem_edges]
      by_cases h : c = 0
      · have hne : (1 : ZMod B) ≠ -1 := by
          intro he
          have hz : ((2 : ℕ) : ZMod B) = 0 := by
            rw [Nat.cast_ofNat, one_add_one_eq_two.symm]
            exact eq_neg_iff_add_eq_zero.mp he
          exact Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) hB
            ((ZMod.natCast_eq_zero_iff 2 B).mp hz)
        exact ⟨1,mem_univ _, -1,mem_univ _,hne, (add_neg_cancel _).trans h.symm⟩
      exact ⟨c,mem_univ _,0,mem_univ _,h, add_zero _⟩
    rw [all,card_univ,ZMod.card]
  · intro S eq
    by_cases h : 2 < S.card
    · obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := two_lt_card_iff.mp h
      refine (show 2 < ((S.sym2.filter fun e => ¬e.IsDiag).image a).card from ?_).ne' eq
      rw [two_lt_card_iff]
      refine ⟨x+y,x+z,y+z, (mem_edges _ _ _).mpr ⟨_,hx,_,hy,hxy,rfl⟩,
        (mem_edges _ _ _).mpr ⟨_,hx,_,hz,hxz,rfl⟩,
        (mem_edges _ _ _).mpr ⟨_,hy,_,hz,hyz,rfl⟩, ?_, ?_, ?_⟩
      · exact fun he => hyz (add_left_cancel he)
      · rw [add_comm x y]; exact fun he => hxz (add_left_cancel he)
      · exact fun he => hxy (add_right_cancel he)
    · have h₀ := card_image_le (s := S.sym2.filter fun e => ¬e.IsDiag) (f := a)
      have h₁ := Nat.choose_le_choose 2 (le_of_not_gt h)
      rw [Nat.choose_self] at h₁
      rw [count_edges,eq] at h₀
      omega

lemma two_or_three {B d : ℕ} (hB : 2 < B) (o : Option Unit)
    (ho : (eraseNone {o}).card = d) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = B + d ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ 2 + d := by
  have : NeZero B := ⟨by omega⟩
  obtain ⟨h,h'⟩ := decorate (Sym2.add : Sym2 (ZMod B) → ZMod B) (fun _ => o)
  obtain ⟨hf,ha⟩ := sum_edges hB
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · rw [h', hf, image_const univ_nonempty, ho]
  · intro S eq
    rcases S.eq_empty_or_nonempty with hS | hS
    · subst S
      have hle := palette_bound h ∅
      simp only [card_empty, show (0+1).choose 2 = 0 from rfl] at hle
      omega
    · rw [h', image_const hS, ho] at eq
      exact ha _ (Nat.add_right_cancel eq)

/-- A special vertex with a fresh link and a prescribed edge palette.
If at least one ordinary vertex is present, it contributes either nothing
or at least two colors. -/
lemma star_palette {X A : Type} [DecidableEq X] [DecidableEq A] (b : X → A) :
    ∃ h : Sym2 (Option X) → Option (Sym2 X ⊕ Option A), ∀ S : Finset (Option X),
      (eraseNone (S.sym2.image h)).card =
        ((eraseNone S).card+1).choose 2 +
          if none ∈ S then ((eraseNone S).image b).card + 1 else 0 := by
  let t : Option X → Option X → Option (Sym2 X ⊕ Option A)
    | some x, some y => some (.inl s(x,y))
    | some x, none => some (.inr (some (b x)))
    | none, some x => some (.inr (some (b x)))
    | none, none => some (.inr none)
  have ht (x y) : t x y = t y x := by
    cases x <;> cases y <;> simp only [t, Sym2.eq_swap]
  let h := Sym2.lift ⟨t, ht⟩
  refine ⟨h, fun S => ?_⟩
  let E := if none ∈ S then insertNone ((eraseNone S).image b) else ∅
  have eq : eraseNone (S.sym2.image h) = (eraseNone S).sym2.disjSum E := by
    ext c
    rw [palette_mem]
    cases c with
    | inl c =>
      rw [inl_mem_disjSum]
      constructor
      · rintro ⟨x,hx,y,hy,he⟩
        cases x <;> cases y <;> simp [h,t] at he
        rw [← he, mk_mem_sym2_iff, mem_eraseNone, mem_eraseNone]
        exact ⟨hx,hy⟩
      · induction c using Sym2.inductionOn with
        | _ x y =>
          rw [mk_mem_sym2_iff, mem_eraseNone, mem_eraseNone]
          exact fun hc => ⟨_,hc.1,_,hc.2,rfl⟩
    | inr c =>
      rw [inr_mem_disjSum]
      constructor
      · rintro ⟨x,hx,y,hy,he⟩
        cases x <;> cases y <;> simp [h,t] at he
        · simp [E,hx,← he]
        · simp only [E,if_pos hx,← he,some_mem_insertNone,mem_image]
          exact ⟨_,mem_eraseNone.mpr hy,rfl⟩
        · simp only [E,if_pos hy,← he,some_mem_insertNone,mem_image]
          exact ⟨_,mem_eraseNone.mpr hx,rfl⟩
      · intro hc
        by_cases hn : none ∈ S
        · simp only [E,if_pos hn] at hc
          cases c with
          | none => exact ⟨_,hn,_,hn,rfl⟩
          | some c =>
            obtain ⟨x,hx,rfl⟩ := mem_image.mp (some_mem_insertNone.mp hc)
            exact ⟨_,mem_eraseNone.mp hx,_,hn,rfl⟩
        · simp [E,hn] at hc
  rw [eq,card_disjSum,card_sym2]
  by_cases hn : none ∈ S <;> simp [E,hn]

lemma first_remainder {n k u : ℕ} (hk : 2 ≤ k) (hu : 1 < u) (hun : u ≤ n) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + 1 := by
  obtain ⟨b,hb,_⟩ := link_budget (show 0 < u-1 by omega) (show u-1 ≤ n-1 by omega)
  obtain ⟨h,hh⟩ := star_palette b
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · have all : eraseNone (univ : Finset (Option (Fin (n-1)))) = univ := by ext; simp
    rw [hh,all,if_pos (mem_univ _),hb,card_univ,card_univ,Fintype.card_fin,Fintype.card_fin,
      Nat.sub_add_cancel (show 1 ≤ n by omega), Nat.sub_add_cancel (show 1 ≤ u by omega)]
  · intro S eq
    rw [hh] at eq
    let T := eraseNone S
    change (T.card+1).choose 2 + (if none ∈ S then (T.image b).card + 1 else 0) = _ at eq
    rcases lt_trichotomy (T.card+1) k with hlt | he | hgt
    · have h₀ := Nat.choose_le_choose 2 (show T.card+1+1 ≤ k by omega)
      rw [next_triangle] at h₀
      have h₁ : (T.image b).card ≤ T.card := card_image_le
      split at eq <;> omega
    · have h₁ := card_pos.mpr ((card_pos.mp (show 0 < T.card by omega)).image b)
      rw [he] at eq
      split at eq <;> omega
    · have h₀ := Nat.choose_le_choose 2 (show k+1 ≤ T.card+1 by omega)
      rw [next_triangle] at h₀
      omega

section Twins

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Make two vertices for each position. The projection forgets the second
coordinate. Pairs in C are blank and pairs in D may reveal a second color.
Every designated second color occurs when both twins at every position are
used. No claim is made that every subset meets its upper bound. -/
lemma double_core (C D : Finset (Sym2 X)) (hd : Disjoint C D) :
    ∃ h : Sym2 (X × Bool) → Option (Sym2 X ⊕ Sym2 X),
      (eraseNone (univ.sym2.image h)).card + C.card =
        (Fintype.card X+1).choose 2 + D.card ∧
      ∀ S : Finset (X × Bool),
        let W := (S.image Prod.fst).sym2
        let r := (eraseNone (S.sym2.image h)).card
        W.card ≤ r + (W ∩ C).card ∧ r + (W ∩ C).card ≤ W.card + (W ∩ D).card := by
  let t (x y : X × Bool) : Option (Sym2 X ⊕ Sym2 X) :=
    if s(x.1,y.1) ∈ C then none
    else if s(x.1,y.1) ∈ D ∧ x.2 = true ∧ y.2 = true then some (.inr s(x.1,y.1))
    else some (.inl s(x.1,y.1))
  have ht (x y) : t x y = t y x := by
    simp only [t, Sym2.eq_swap (a := x.1) (b := y.1), and_comm (a := x.2 = true)]
  let h := Sym2.lift ⟨t, ht⟩
  let W (S : Finset (X × Bool)) := (S.image Prod.fst).sym2
  let P' (S : Finset (X × Bool)) := eraseNone (S.sym2.image h)
  let forget : Sym2 X ⊕ Sym2 X → Sym2 X := Sum.elim id id
  have upper (S : Finset (X × Bool)) : P' S ⊆ (W S \ C).disjSum (W S ∩ D) := by
    intro c hc
    obtain ⟨x,hx,y,hy,he⟩ := (palette_mem h S c).mp hc
    have hw : s(x.1,y.1) ∈ W S :=
      mk_mem_sym2_iff.mpr ⟨mem_image_of_mem _ hx, mem_image_of_mem _ hy⟩
    change t x y = some c at he
    unfold t at he
    split at he
    · contradiction
    · rename_i hn
      split at he
      · rename_i hz
        rw [← Option.some.inj he, inr_mem_disjSum]
        exact mem_inter.mpr ⟨hw,hz.1⟩
      · rw [← Option.some.inj he, inl_mem_disjSum]
        exact mem_sdiff.mpr ⟨hw,hn⟩
  have lower (S : Finset (X × Bool)) : W S \ C ⊆ (P' S).image forget := by
    intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      obtain ⟨hw,hc⟩ := mem_sdiff.mp he
      obtain ⟨ha,hb⟩ := mk_mem_sym2_iff.mp hw
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
      by_cases hz : s(x.1,y.1) ∈ D ∧ x.2 = true ∧ y.2 = true
      · exact mem_image.mpr ⟨Sum.inr _, (palette_mem h S _).mpr
          ⟨x,hx,y,hy,by simp only [h,Sym2.lift_mk,t,if_neg hc,if_pos hz]⟩, rfl⟩
      · exact mem_image.mpr ⟨Sum.inl _, (palette_mem h S _).mpr
          ⟨x,hx,y,hy,by simp only [h,Sym2.lift_mk,t,if_neg hc,if_neg hz]⟩, rfl⟩
  refine ⟨h,?_,?_⟩
  · have full : W univ = univ := by
      have ep : Function.Surjective (Prod.fst : X × Bool → X) := fun x => ⟨(x,true),rfl⟩
      unfold W
      rw [image_univ_of_surjective ep, sym2_univ]
    have eq : P' univ = (univ \ C).disjSum D := by
      apply Subset.antisymm
      · simpa only [full, univ_inter] using upper univ
      · intro c hc
        rw [mem_disjSum] at hc
        rcases hc with ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
        · induction e using Sym2.inductionOn with
          | _ x y =>
            exact (palette_mem h _ _).mpr ⟨(x,false),mem_univ _,(y,false),mem_univ _,
              by simp [h,t,(mem_sdiff.mp he).2]⟩
        · induction e using Sym2.inductionOn with
          | _ x y =>
            have hn := disjoint_right.mp hd he
            exact (palette_mem h _ _).mpr ⟨(x,true),mem_univ _,(y,true),mem_univ _,
              by simp [h,t,hn,he]⟩
    have hc : (univ : Finset (Sym2 X)).card = (Fintype.card X+1).choose 2 := by
      rw [← sym2_univ, card_sym2, card_univ]
    have ht' := card_sdiff_add_card (univ : Finset (Sym2 X)) C
    rw [union_eq_left.mpr (subset_univ _),hc] at ht'
    change (P' univ).card + _ = _
    rw [eq,card_disjSum]
    omega
  · intro S
    have h₀ : (W S \ C).card ≤ (P' S).card := (card_le_card (lower S)).trans card_image_le
    have h₁ := card_le_card (upper S)
    rw [card_disjSum] at h₁
    have h₂ := card_sdiff_add_card_inter (W S) C
    change (W S).card ≤ (P' S).card + (W S ∩ C).card ∧
      (P' S).card + (W S ∩ C).card ≤ (W S).card + (W S ∩ D).card
    omega

omit [Fintype X] in
lemma marked_pairs (S D : Finset X) (p : X → X)
    (hi : Set.InjOn (fun x => s(x,p x)) (↑D : Set X)) :
    (S.sym2 ∩ D.image (fun x => s(x,p x))).card =
      (D.filter (fun x => x ∈ S ∧ p x ∈ S)).card := by
  let W := D.filter (fun x => x ∈ S ∧ p x ∈ S)
  have he : S.sym2 ∩ D.image (fun x => s(x,p x)) = W.image (fun x => s(x,p x)) := by
    ext e
    simp only [W, mem_inter, mem_image, mem_filter]
    constructor
    · rintro ⟨he,x,hx,rfl⟩
      exact ⟨x, ⟨hx,mk_mem_sym2_iff.mp he⟩,rfl⟩
    · rintro ⟨x,⟨hx,h⟩,rfl⟩
      exact ⟨mk_mem_sym2_iff.mpr h, x,hx,rfl⟩
  rw [he,card_image_of_injOn (hi.mono (show (↑W : Set X) ⊆ ↑D from
    fun _ hx => (mem_filter.mp hx).1))]

/-- It suffices to rule out the interval between a guaranteed base
and the value with every available extra color. The blank positions
are C and the possible extra colors correspond to arrows out of D. -/
lemma arrow_test {U V : ℕ} (C D : Finset X) (p : X → X)
    (hn : ∀ x ∈ D, p x ≠ x)
    (hi : Set.InjOn (fun x => s(x,p x)) (↑D : Set X))
    (hf : U + C.card = (Fintype.card X+1).choose 2 + D.card)
    (ha : ∀ M : Finset X, (M.card+1).choose 2 ≤ V + (M ∩ C).card →
        V + (M ∩ C).card ≤ (M.card+1).choose 2 +
          (D.filter (fun x => x ∈ M ∧ p x ∈ M)).card → False) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = U ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ V := by
  let C' := C.image Sym2.diag
  let D' := D.image (fun x => s(x,p x))
  have hd : Disjoint C' D' := by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp he'
    obtain ⟨y,_,he⟩ := mem_image.mp he
    exact hn x hx (Sym2.mk_isDiag_iff.mp
      (show s(x,p x).IsDiag by rw [← he]; exact Sym2.mk_isDiag_iff.mpr rfl)).symm
  obtain ⟨h,hf',ha'⟩ := double_core C' D' hd
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · have hc : C'.card = C.card := card_image_of_injective C Sym2.diag_injective
    have hg : D'.card = D.card := card_image_of_injOn hi
    rw [hc,hg,← hf] at hf'
    exact Nat.add_right_cancel hf'
  · intro S eq
    obtain ⟨l,r⟩ := ha' S
    let M := S.image Prod.fst
    have hc : (M.sym2 ∩ C').card = (M ∩ C).card := by
      have hw : (C.filter (fun x => x ∈ M ∧ id x ∈ M)) = M ∩ C := by
        ext; simp [and_comm]
      rw [← hw]
      exact marked_pairs M C id Sym2.diag_injective.injOn
    have hg : (M.sym2 ∩ D').card =
        (D.filter (fun x => x ∈ M ∧ p x ∈ M)).card := marked_pairs M D p hi
    rw [card_sym2,eq,hc] at l
    rw [card_sym2,eq,hc,hg] at r
    exact ha M l r

end Twins

lemma interval_count {N a b : ℕ} (h : b ≤ N) :
    ((univ : Finset (Fin N)).filter fun i => a ≤ i.val ∧ i.val < b).card = b-a := by
  rw [← Nat.card_Ico]
  refine card_bij (fun i _ => i.val) ?_ ?_ ?_
  · intro i hi
    exact mem_Ico.mpr (mem_filter.mp hi).2
  · intro i _ j _ he
    exact Fin.ext he
  · intro j hj
    have hh := mem_Ico.mp hj
    exact ⟨⟨j,lt_of_lt_of_le hh.2 h⟩,mem_filter.mpr ⟨mem_univ _,hh⟩,rfl⟩

lemma arrow_injective {N : ℕ} {D : Finset (Fin N)} (p : Fin N → Fin N)
    (hp : ∀ i ∈ D, (p i).val < i.val) :
    Set.InjOn (fun i => s(i,p i)) (↑D : Set (Fin N)) := by
  intro i hi j hj eq
  rcases Sym2.eq_iff.mp eq with h | h
  · exact h.1
  · have h₁ := hp i hi
    have h₂ := hp j hj
    have e₁ := congrArg Fin.val h.1
    have e₂ := congrArg Fin.val h.2
    omega

/-- Equal triangular remainders. Make one path on k positions. The final
v arrows have to contribute, forcing their endpoints. Every earlier selected
position except the first is a control and forces its own predecessor. -/
lemma diagonal_path {n k v : ℕ} (hkn : k < n) (hv : 0 < v) (hv' : v < k) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + v ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  let q := k-v
  let C := (univ : Finset (Fin (n-1))).filter fun i => 1 ≤ i.val ∧ i.val < q
  let D := (univ : Finset (Fin (n-1))).filter fun i => 1 ≤ i.val ∧ i.val < k
  let p : Fin (n-1) → Fin (n-1) := fun i => ⟨i.val-1, by omega⟩
  have hq : q+v = k := by unfold q; omega
  have ccard : C.card = q-1 := interval_count (by omega)
  have dcard : D.card = k-1 := interval_count (by omega)
  have cd : C ⊆ D := by
    intro x hx
    have hx' := (mem_filter.mp hx).2
    exact mem_filter.mpr ⟨mem_univ _,hx'.1,by omega⟩
  have hp (i) (hi : i ∈ D) : (p i).val < i.val := by
    have := (mem_filter.mp hi).2.1
    change i.val-1 < i.val
    omega
  refine arrow_test C D p (fun i hi he => (hp i hi).ne (congrArg Fin.val he))
    (arrow_injective _ hp) ?_ ?_
  · rw [Fintype.card_fin,Nat.sub_add_cancel (show 1 ≤ n by omega)]
    omega
  intro M low high
  let A := D.filter (fun x => x ∈ M ∧ p x ∈ M)
  let W := (M ∩ C) ∪ (D \ C)
  have sub : A ⊆ W := by
    intro x hx
    obtain ⟨hd,hm,_⟩ := mem_filter.mp hx
    by_cases hc : x ∈ C
    · exact mem_union_left _ (mem_inter.mpr ⟨hm,hc⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hd,hc⟩)
  have wle : W.card ≤ (M ∩ C).card + v := by
    have h := card_union_le (M ∩ C) (D \ C)
    rw [card_sdiff_of_subset cd,show D.card - C.card = v by omega] at h
    exact h
  have ale := (card_le_card sub).trans wle
  have cle : (M ∩ C).card ≤ C.card := card_le_card inter_subset_right
  change _ ≤ (M.card+1).choose 2 + A.card at high
  rcases lt_trichotomy (M.card+1) k with hlt | he | hgt
  · have h₀ := Nat.choose_le_choose 2 (show M.card+1+1 ≤ k by omega)
    rw [next_triangle] at h₀
    omega
  · rw [he] at high
    have eq : A = W := eq_of_subset_of_card_le sub (by omega)
    have fill (j : ℕ) (x : Fin (n-1)) (hx : x.val < k) (hj : k ≤ x.val+j) : x ∈ M := by
      induction j generalizing x with
      | zero => omega
      | succ j ih =>
        by_cases h : q ≤ x.val
        · have hd : x ∈ D := mem_filter.mpr ⟨mem_univ _,by omega,hx⟩
          have hc : x ∉ C := fun hx' => h.not_gt (mem_filter.mp hx').2.2
          have ha : x ∈ A := eq.symm ▸ (show x ∈ W from
            mem_union_right _ (mem_sdiff.mpr ⟨hd,hc⟩))
          exact (mem_filter.mp ha).2.1
        · let y : Fin (n-1) := ⟨x.val+1,by omega⟩
          have hy : y.val = x.val+1 := rfl
          have hym := ih y (by omega) (by omega)
          have ha : y ∈ A := by
            rw [eq]
            by_cases hc : y ∈ C
            · exact mem_union_left _ (mem_inter.mpr ⟨hym,hc⟩)
            · exact mem_union_right _
                (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,by omega,by omega⟩,hc⟩)
          have ep : p y = x := Fin.ext rfl
          exact ep ▸ (mem_filter.mp ha).2.2
    have inc : ((univ : Finset (Fin (n-1))).filter fun i => 0 ≤ i.val ∧ i.val < k) ⊆ M :=
      fun x hx => fill k x (mem_filter.mp hx).2.2 (by omega)
    have := card_le_card inc
    rw [interval_count (by omega)] at this
    omega
  · have h₀ := Nat.choose_le_choose 2 (show k+1 ≤ M.card+1 by omega)
    rw [next_triangle] at h₀
    omega

/-- Lay out N positions in rows of L, with d full rows available and
at most t more positions. A set of columns has a corresponding capacity. -/
lemma columns_bound {L N d t : ℕ} (h : N ≤ L*d+t) (M : Finset (Fin N)) :
    M.card ≤ (M.image (fun i => i.val % L)).card * d + t := by
  let R := M.image (fun i => i.val % L)
  let T := (R ×ˢ range d).disjSum (range t)
  let f (i : Fin N) : (ℕ × ℕ) ⊕ ℕ :=
    if i.val < L*d then .inl (i.val % L,i.val / L) else .inr (i.val - L*d)
  have cmap : Set.MapsTo f (↑M : Set (Fin N)) (↑T : Set ((ℕ × ℕ) ⊕ ℕ)) := by
    intro x hx
    change f x ∈ T
    unfold f
    split
    · rename_i hlt
      exact inl_mem_disjSum.mpr (mem_product.mpr ⟨mem_image_of_mem _ hx,
        mem_range.mpr (Nat.div_lt_of_lt_mul hlt)⟩)
    · exact inr_mem_disjSum.mpr (mem_range.mpr (by omega))
  let recover : (ℕ × ℕ) ⊕ ℕ → ℕ := Sum.elim (fun p => p.1 + L*p.2) (fun j => j + L*d)
  have cancel (x) : recover (f x) = x.val := by
    unfold f
    split
    · exact Nat.mod_add_div _ _
    · exact Nat.sub_add_cancel (by omega)
  have hi : Function.Injective f := by
    intro i j e
    exact Fin.ext ((cancel i).symm.trans ((congrArg recover e).trans (cancel j)))
  have ht := card_le_card_of_injOn f cmap hi.injOn
  simpa only [T,R,card_disjSum,card_product,card_range] using ht

/-- Each column that is met contains a first selected point, which cannot
supply an arrow to a selected predecessor. -/
lemma column_starts {N L : ℕ} (hL : 0 < L) (M : Finset (Fin N))
    (p : Fin N → Fin N) (hp : ∀ i, (p i).val = i.val-L)
    (A : Finset (Fin N)) (ha : ∀ i ∈ A, i ∈ M ∧ L ≤ i.val ∧ p i ∈ M) :
    A.card + (M.image (fun i => i.val % L)).card ≤ M.card := by
  let key (i : Fin N) := i.val % L
  have sub : M.image key ⊆ (M \ A).image key := by
    intro z hz
    obtain ⟨x,hx,he⟩ := mem_image.mp hz
    let W := M.filter (fun i => key i = z)
    have hw : W.Nonempty := ⟨x,mem_filter.mpr ⟨hx,he⟩⟩
    let y := W.min' hw
    have hy : y ∈ M ∧ key y = z := mem_filter.mp (W.min'_mem hw)
    have hn : y ∉ A := by
      intro h
      obtain ⟨_,h₁,h₂⟩ := ha _ h
      have hk : key (p y) = key y := by unfold key; rw [hp, ← Nat.mod_eq_sub_mod h₁]
      have hpy := W.min'_le (p y) (mem_filter.mpr ⟨h₂,hk.trans hy.2⟩)
      change y.val ≤ (p y).val at hpy
      rw [hp] at hpy
      omega
    exact mem_image.mpr ⟨y,mem_sdiff.mpr ⟨hy.1,hn⟩,hy.2⟩
  have h₀ : (M.image key).card ≤ (M \ A).card := (card_le_card sub).trans card_image_le
  have h₁ := card_sdiff_add_card_eq_card (show A ⊆ M from fun i hi => (ha i hi).1)
  change A.card + (M.image key).card ≤ M.card
  omega

/-- The extra colors are the edges of disjoint paths. Small separation
between the two triangular indices forces a selected set of the critical
size to hit too many paths, giving too few internal edges. -/
lemma forest_gap {n k p q u v : ℕ} (hn : u+p = n) (hk : v+q = k)
    (hu : 0 < u) (hv : 0 < v) (hq : 2 ≤ q) (hp : q ≤ p)
    (gap : n < k + (p-q)*((k-2)/(q-1))) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  let d := (k-2)/(q-1)
  let t := (k-2)%(q-1)
  let L := p-1
  have hL : 0 < L := by unfold L; omega
  have div : (q-1)*d+t = k-2 := Nat.div_add_mod _ _
  have cap : n-1 ≤ L*d+t := by
    have e : L = (p-q) + (q-1) := by unfold L; omega
    change n < k+(p-q)*d at gap
    rw [e,Nat.add_mul]
    omega
  let D := (univ : Finset (Fin (n-1))).filter fun i => L ≤ i.val ∧ i.val < n-1
  let prev : Fin (n-1) → Fin (n-1) := fun i => ⟨i.val-L,by omega⟩
  have dcard : D.card = u := by
    have e : D.card = n-1-L := interval_count (le_refl _)
    unfold L at e
    omega
  have lt (i) (hi : i ∈ D) : (prev i).val < i.val := by
    have := (mem_filter.mp hi).2.1
    change i.val-L < i.val
    omega
  refine arrow_test ∅ D prev (fun i hi he => (lt i hi).ne (congrArg Fin.val he))
    (arrow_injective _ lt) ?_ ?_
  · rw [Fintype.card_fin,Nat.sub_add_cancel (show 1 ≤ n by omega),dcard,card_empty,add_zero]
  intro M low high
  simp only [inter_empty,card_empty,add_zero] at low high
  let A := D.filter (fun x => x ∈ M ∧ prev x ∈ M)
  let R := M.image (fun i => i.val % L)
  have he : A.card + R.card ≤ M.card := by
    refine column_starts hL M prev (fun _ => rfl) A ?_
    intro i hi
    obtain ⟨hd,h₁,h₂⟩ := mem_filter.mp hi
    exact ⟨h₁,(mem_filter.mp hd).2.1,h₂⟩
  change k.choose 2 + v ≤ (M.card+1).choose 2 + A.card at high
  rcases lt_trichotomy (M.card+1) k with hlt | eq | hgt
  · have h₀ := Nat.choose_le_choose 2 (show M.card+1+1 ≤ k by omega)
    rw [next_triangle] at h₀
    omega
  · rw [eq] at high
    have h₀ : M.card ≤ R.card*d+t := columns_bound cap M
    have h₁ := Nat.mul_le_mul_right d (show R.card ≤ q-1 by omega)
    omega
  · have h₀ := Nat.choose_le_choose 2 (show k+1 ≤ M.card+1 by omega)
    rw [next_triangle] at h₀
    omega

/-!
## Sparse squares

The following counting and painting lemmas are due to @treybeathard-jpg,
from R2.H2.R1.H3.R2, inspired by Žarko Ranđelović (arXiv:2512.04233).
We use their intermediate estimates on four-sets directly, with a different
interface to the core and the triangular indices.
-/

namespace Sparse

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L12-L32 (via LTS Wiki)
lemma binom_ratio (D M l : ℕ) (h : D ≤ M) :
    D.choose l * M^l ≤ M.choose l * D^l := by
  induction l with
  | zero => simp
  | succ j ih =>
    have h' : (D-j)*M ≤ (M-j)*D := by
      by_cases hd : D ≤ j
      · simp [Nat.sub_eq_zero_of_le hd]
      · rw [Nat.sub_mul, Nat.sub_mul, mul_comm D M]
        exact Nat.sub_le_sub_left (Nat.mul_le_mul_left j h) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos j)
    calc
      D.choose (j+1)*M^(j+1)*(j+1)
        = D.choose j*M^j*((D-j)*M) := by
          rw [mul_right_comm _ _ (j+1), Nat.choose_succ_right_eq D j, pow_succ M]
          ring
      _ ≤ M.choose j*D^j*((M-j)*D) := Nat.mul_le_mul ih h'
      _ = M.choose (j+1)*D^(j+1)*(j+1) := by
          symm
          rw [mul_right_comm _ _ (j+1), Nat.choose_succ_right_eq M j, pow_succ D]
          ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L34-L48 (via LTS Wiki)
private theorem choose_le_eleven_fourths {n r : ℕ} (hr : 0 < r) :
    (n.choose r : ℝ) ≤ ((11/4) * n / r) ^ r := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hTaylor : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ (11/4) ^ r := by
    calc
      _ ≤ Real.exp (r : ℝ) := Real.pow_div_factorial_le_exp (r : ℝ) hrR.le r
      _ = Real.exp 1 ^ r := by simp [← Real.exp_nat_mul]
      _ ≤ (11/4) ^ r := pow_le_pow_left₀ (Real.exp_pos _).le (show Real.exp 1 ≤ 11/4 from Real.exp_one_lt_d9.le.trans (by norm_num)) _
  calc
    _ ≤ (n : ℝ) ^ r / (r.factorial : ℝ) := Nat.choose_le_pow_div r n
    _ = ((n : ℝ) / r) ^ r * ((r : ℝ) ^ r / (r.factorial : ℝ)) := by
      rw [div_pow]
      field_simp
    _ ≤ ((n : ℝ) / r) ^ r * (11/4) ^ r := mul_le_mul_of_nonneg_left hTaylor (by positivity)
    _ = ((11/4) * n / r) ^ r := by rw [← mul_pow]; congr 1; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L50-L58 (via LTS Wiki)
private theorem choose_four_le_scaled (s N : ℕ) (hSN : s ≤ N) (hN : 0 < N) :
    (s.choose 4 : ℝ) ≤ (s / (N : ℝ)) ^ 4 * (N.choose 4 : ℝ) := by
  have h : (s.choose 4 : ℝ) * (N : ℝ)^4 ≤ (N.choose 4 : ℝ) * (s : ℝ)^4 := by
    exact_mod_cast binom_ratio s N 4 hSN
  have hpos : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_pow]
  calc
    _ ≤ ((N.choose 4 : ℝ) * (s : ℝ)^4) / (N : ℝ)^4 := (le_div_iff₀ (pow_pos hpos 4)).mpr h
    _ = _ := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L60-L123 (via LTS Wiki)
theorem union_arithmetic {k N : ℕ} (hk : 4 ≤ k) (hN : 112 * (k+1) ≤ N) :
    let l := (k+2)/2
    2 * N.choose (k+1) * (2*N).choose l * ((k+1).choose 4)^l < (N.choose 4)^l := by
  let s := k + 1
  let l := (k + 2) / 2
  change 2 * N.choose s * (2 * N).choose l * (s.choose 4)^l < (N.choose 4)^l
  have hs : 0 < s := by omega
  have hl : 0 < l := by omega
  have hl3 : 3 ≤ l := by omega
  have hs2l : s ≤ 2 * l := by omega
  have hSN : s ≤ N := by omega
  let x : ℝ := N / s
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have hNR : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hx : (112 : ℝ) ≤ x := by
    apply (le_div_iff₀ hsR).mpr
    exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hA : (N.choose s : ℝ) ≤ ((11/4)*x)^s := by
    simpa [x, mul_div_assoc] using (choose_le_eleven_fourths (n:=N) hs)
  have hB : ((2*N).choose l : ℝ) ≤ (11*x)^l := by
    refine (choose_le_eleven_fourths (n:=2*N) hl).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    have hr : (s : ℝ) ≤ 2 * l := by exact_mod_cast hs2l
    push_cast
    change (11/4) * (2 * (N : ℝ)) / l ≤ 11 * ((N : ℝ) / s)
    rw [← mul_div_assoc]
    apply (div_le_div_iff₀ hlR hsR).mpr
    exact (show (11/4) * (2 * (N : ℝ)) * (s : ℝ) ≤ (11 * (N : ℝ)) * l by
      nlinarith only [mul_le_mul_of_nonneg_right hr (show 0 ≤ (N : ℝ) from hNR.le)])
  have hC : (s.choose 4 : ℝ) ≤ (1/x)^4 * (N.choose 4 : ℝ) := by
    simpa [x, div_div_eq_mul_div] using choose_four_le_scaled s N hSN (by omega)
  have hpow : ((11/4)*x)^s ≤ ((11/4)*x)^(2*l) := by
    apply pow_le_pow_right₀ _ hs2l
    linarith
  have hconstant : ((1331/16) : ℝ) / x ≤ 3 / 4 := by
    apply (div_le_iff₀ hx0).mpr
    linarith
  have hquarter : (3/4 : ℝ)^l ≤ 27/64 := by
    calc
      _ ≤ (3/4 : ℝ)^3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hl3
      _ = _ := by norm_num
  have hD : (0 : ℝ) < N.choose 4 := by
    exact_mod_cast Nat.choose_pos (by omega : 4 ≤ N)
  have hreal :
      2 * (N.choose s : ℝ) * ((2*N).choose l : ℝ) * (s.choose 4 : ℝ)^l
        < (N.choose 4 : ℝ)^l := by
    calc
      _ ≤ 2 * ((11/4)*x)^(2*l) * (11*x)^l * ((1/x)^4 * (N.choose 4 : ℝ))^l := by
        gcongr
        exact hA.trans hpow
      _ = 2 * (((11/4)*x)^2 * (11*x) * ((1/x)^4 * (N.choose 4 : ℝ)))^l := by
        rw [pow_mul, mul_pow (((11/4)*x)^2 * (11*x)), mul_pow (((11/4)*x)^2) (11*x)]
        ac_rfl
      _ = 2 * (((1331/16)/x) * (N.choose 4 : ℝ))^l := by
        congr 2
        field_simp
        ring
      _ = (2 * ((1331/16)/x)^l) * (N.choose 4 : ℝ)^l := by rw [mul_pow, mul_assoc]
      _ < _ := by
        apply (mul_lt_iff_lt_one_left (pow_pos hD _)).mpr
        have H := (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (1331/16)/x) hconstant l).trans hquarter
        linarith
  exact_mod_cast hreal

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L130-L154 (via LTS Wiki)
lemma cutoff_count {k N l : ℕ} (_hk : 4 ≤ k) (hN : k+1 ≤ N) (hl : l ≤ 2*N)
    (hM : 2*N ≤ N.choose 4)
    (bound : 2*N.choose (k+1)*(2*N).choose l*((k+1).choose 4)^l < (N.choose 4)^l) :
    2*(N.choose (k+1)*(((k+1).choose 4).choose l*((N.choose 4-l).choose (2*N-l))))
      < (N.choose 4).choose (2*N) := by
  let M := N.choose 4
  let D := (k+1).choose 4
  let R := (M-l).choose (2*N-l)
  let A := N.choose (k+1)
  have hR : 0 < R := Nat.choose_pos (Nat.sub_le_sub_right hM l)
  have hC : 0 < M.choose l := Nat.choose_pos (hl.trans hM)
  have hrat := binom_ratio D M l (Nat.choose_le_choose 4 hN)
  have hQ : 0 < (2*N).choose l := Nat.choose_pos hl
  change 2*A*(2*N).choose l*D^l < M^l at bound
  change 2*(A*(D.choose l*R)) < M.choose (2*N)
  apply Nat.lt_of_mul_lt_mul_right (a := (2*N).choose l*M^l)
  calc
    _ = 2*A*(2*N).choose l * (D.choose l * M^l) * R := by ring
    _ ≤ 2*A*(2*N).choose l * (M.choose l * D^l) * R :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hrat)
    _ = 2*A*(2*N).choose l * D^l * (M.choose l * R) := by ring
    _ < M^l * (M.choose l * R) :=
      Nat.mul_lt_mul_of_pos_right bound (Nat.mul_pos hC hR)
    _ = M.choose (2*N)*((2*N).choose l * M^l) := by
      rw [← mul_assoc (M.choose (2*N)), Nat.choose_mul hl, mul_comm (M^l)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L157-L214 (via LTS Wiki)
theorem dense_count {k N : ℕ} (_hk : 4 ≤ k) (hN : k + 1 ≤ N)
    (hM : 2*N ≤ N.choose 4)
    (bound : let l := (k+2)/2
             2*N.choose (k+1)*(2*N).choose l*((k+1).choose 4)^l < (N.choose 4)^l) :
    let U := (univ : Finset (Fin N)).powersetCard 4
    let samples := U.powersetCard (2*N)
    2*(samples.filter (fun B => ∃ S ∈ (univ : Finset (Fin N)).powersetCard (k+1),
      k < 2*(B.filter (· ⊆ S)).card)).card < samples.card := by
  intro U samples
  let l := (k+2)/2
  let sets := (univ : Finset (Fin N)).powersetCard (k+1)
  let extensions := fun A : Finset (Finset (Fin N)) =>
    ((U \ A).powersetCard (2*N-l)).image (fun B => A ∪ B)
  let offenders := fun S : Finset (Fin N) =>
    ((S.powersetCard 4).powersetCard l).biUnion extensions
  have hU : U.card = N.choose 4 := by simp [U]
  have hsets : sets.card = N.choose (k+1) := by simp [sets]
  have hsamples : samples.card = (N.choose 4).choose (2*N) := by
    rw [show samples = U.powersetCard (2*N) from rfl, card_powersetCard,hU]
  have sub : samples.filter (fun B => ∃ S ∈ sets, k < 2*(B.filter (· ⊆ S)).card)
      ⊆ sets.biUnion offenders := by
    intro B hb
    obtain ⟨hB,S,hS,hlarge⟩ := mem_filter.mp hb
    obtain ⟨hbu,hbs⟩ := mem_powersetCard.mp hB
    obtain ⟨A,hA,ha⟩ := exists_subset_card_eq
      (show l ≤ (B.filter (· ⊆ S)).card by dsimp [l]; omega)
    have hab := hA.trans (filter_subset _ _)
    apply mem_biUnion.mpr
    refine ⟨S,hS,mem_biUnion.mpr ⟨A,mem_powersetCard.mpr ⟨?_,ha⟩,?_⟩⟩
    · intro X hX
      obtain ⟨hxb,hxs⟩ := mem_filter.mp (hA hX)
      exact mem_powersetCard.mpr ⟨hxs,(mem_powersetCard.mp (hbu hxb)).2⟩
    · refine mem_image.mpr ⟨B \ A,mem_powersetCard.mpr ⟨?_,?_⟩,union_sdiff_of_subset hab⟩
      · exact sdiff_subset_sdiff hbu Subset.rfl
      · rw [card_sdiff_of_subset hab,hbs,ha]
  have single (S) (hs : S ∈ sets) :
      (offenders S).card ≤ ((k+1).choose 4).choose l * ((N.choose 4-l).choose (2*N-l)) := by
    let choices := (S.powersetCard 4).powersetCard l
    have hcs : choices.card = ((k+1).choose 4).choose l := by
      simp [choices,(mem_powersetCard.mp hs).2]
    calc
      _ ≤ ∑ A ∈ choices, (extensions A).card := card_biUnion_le
      _ ≤ ∑ _A ∈ choices, (N.choose 4-l).choose (2*N-l) := by
        apply sum_le_sum
        intro A hA
        obtain ⟨has,ha⟩ := mem_powersetCard.mp hA
        have hau : A ⊆ U := has.trans (powersetCard_mono (subset_univ _))
        exact card_image_le.trans (by rw [card_powersetCard,card_sdiff_of_subset hau,hU,ha])
      _ = _ := by simp [hcs]
  rw [hsamples]
  apply lt_of_le_of_lt _ (cutoff_count (l:=l) _hk hN (by dsimp [l]; omega) hM bound)
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (sets.biUnion offenders).card := card_le_card sub
    _ ≤ ∑ S ∈ sets, (offenders S).card := card_biUnion_le
    _ ≤ ∑ _S ∈ sets, ((k+1).choose 4).choose l * ((N.choose 4-l).choose (2*N-l)) :=
        sum_le_sum single
    _ = _ := by simp [hsets]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L222-L225 (via LTS Wiki)
private theorem clash_mem {V : Type*} [DecidableEq V] {B : Finset (Finset V)}
    {p : Finset V × Finset V} :
    p ∈ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) ↔ p.1 ∈ B ∧ p.2 ∈ B ∧ p.1 ≠ p.2 ∧ 2 ≤ (p.1 ∩ p.2).card := by
  simp only [mem_filter, mem_offDiag, and_assoc]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L228-L260 (via LTS Wiki)
private theorem extract_linear {V : Type*} [DecidableEq V] (B : Finset (Finset V)) :
    ∃ C ⊆ B, 2 * B.card ≤ 2 * C.card + (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card ∧
      ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1 := by
  classical
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases good : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1
    · exact ⟨B, Subset.rfl, Nat.le_add_right _ _, good⟩
    · push Not at good
      obtain ⟨X, hX, Y, hY, hXY, hb⟩ := good
      obtain ⟨C, hC, hc, hlin⟩ := ih (B.erase X) (Finset.erase_ssubset hX)
      refine ⟨C, hC.trans (Finset.erase_subset X B), ?_, hlin⟩
      have hsub : ((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) ⊆ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) := by
        intro p hp
        obtain ⟨hp₁, hp₂, hne, hcap⟩ := clash_mem.mp hp
        exact clash_mem.mpr ⟨mem_of_mem_erase hp₁, mem_of_mem_erase hp₂, hne, hcap⟩
      have hXYcl : (X,Y) ∈ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) := clash_mem.mpr ⟨hX,hY,hXY,hb⟩
      have hb' : 2 ≤ (X ∩ Y).card := hb
      have hYXcl : (Y,X) ∈ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        clash_mem.mpr ⟨hY,hX,hXY.symm,by simpa only [inter_comm Y X] using hb'⟩
      have hXYnew : (X,Y) ∉ ((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        fun h => notMem_erase _ _ (clash_mem.mp h).1
      have hYXnew : (Y,X) ∉ ((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        fun h => notMem_erase _ _ (clash_mem.mp h).2.1
      have hne : (X,Y) ≠ (Y,X) := fun h => hXY (congrArg Prod.fst h)
      have hsub' : insert (X,Y) (insert (Y,X) (((B.erase X).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)))) ⊆ ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) :=
        insert_subset_iff.mpr ⟨hXYcl,insert_subset_iff.mpr ⟨hYXcl,hsub⟩⟩
      have hlt := card_le_card hsub'
      rw [card_insert_of_notMem (by simp [hne,hXYnew]),
        card_insert_of_notMem hYXnew] at hlt
      have hp := Finset.card_erase_of_mem hX
      have hpos : 0 < B.card := Finset.card_pos.mpr ⟨X,hX⟩
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L264-L302 (via LTS Wiki)
private theorem partners_bound {N : ℕ} (X : Finset (Fin N)) (hX : X.card = 4) :
    let U := (univ : Finset (Fin N)).powersetCard 4
    (U.filter fun Y => X ≠ Y ∧ 2 ≤ (X ∩ Y).card).card ≤ 3 * N ^ 2 := by
  classical
  let U := (univ : Finset (Fin N)).powersetCard 4
  let Qs := X.powersetCard 2
  let choices (Q : Finset (Fin N)) :=
    ((univ : Finset (Fin N)).powersetCard 2).image (fun R => Q ∪ R)
  change (U.filter _).card ≤ _
  have hsub : U.filter (fun Y => X ≠ Y ∧ 2 ≤ (X ∩ Y).card) ⊆ Qs.biUnion choices := by
    intro Y hY
    obtain ⟨hYu, _, hcut⟩ := mem_filter.mp hY
    obtain ⟨Q, hQ, hQc⟩ := Finset.exists_subset_card_eq hcut
    have hQX : Q ⊆ X := fun a ha => (mem_inter.mp (hQ ha)).1
    have hQY : Q ⊆ Y := fun a ha => (mem_inter.mp (hQ ha)).2
    have hYc : Y.card = 4 := (mem_powersetCard.mp hYu).2
    have hR : (Y \ Q).card = 2 := by
      rw [card_sdiff_of_subset hQY, hYc, hQc]
    refine mem_biUnion.mpr ⟨Q, mem_powersetCard.mpr ⟨hQX,hQc⟩,?_⟩
    exact mem_image.mpr ⟨Y \ Q, mem_powersetCard.mpr ⟨subset_univ _,hR⟩,
      union_sdiff_of_subset hQY⟩
  calc
    _ ≤ (Qs.biUnion choices).card := card_le_card hsub
    _ ≤ ∑ Q ∈ Qs, (choices Q).card := card_biUnion_le
    _ ≤ ∑ _Q ∈ Qs, N.choose 2 := by
      apply sum_le_sum
      intro Q _
      have h := card_image_le (s := (univ : Finset (Fin N)).powersetCard 2)
        (f := fun R => Q ∪ R)
      simpa using h
    _ = 6 * N.choose 2 := by simp [Qs, sum_const, hX, smul_eq_mul,
      show Nat.choose 4 2 = 6 by decide]
    _ ≤ 3 * N^2 := by
      have h : 2 * N.choose 2 = N * (N-1) := by
        simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm] using
          (Nat.descFactorial_eq_factorial_mul_choose N 2).symm
      have hle := Nat.mul_le_mul_left N (Nat.sub_le N 1)
      rw [← h, ← pow_two] at hle
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L305-L331 (via LTS Wiki)
private theorem total_clashes {N : ℕ} :
    let U := (univ : Finset (Fin N)).powersetCard 4
    (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card ≤ U.card * (3 * N ^ 2) := by
  classical
  dsimp only
  let U := (univ : Finset (Fin N)).powersetCard 4
  let row (X : Finset (Fin N)) :=
    (U.filter fun Y => X ≠ Y ∧ 2 ≤ (X ∩ Y).card).image (fun Y => (X,Y))
  change (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card ≤ _
  have hrs : ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) = U.biUnion row := by
    ext p
    rcases p with ⟨X,Y⟩
    rw [clash_mem]
    simp only [mem_biUnion, row, mem_image, mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨hx,hy,hn,hc⟩
      exact ⟨X,hx,Y,⟨hy,hn,hc⟩,rfl,rfl⟩
    · rintro ⟨_, hx, _,⟨hy,hn,hc⟩,rfl,rfl⟩
      exact ⟨hx,hy,hn,hc⟩
  calc
    _ = (U.biUnion row).card := congrArg card hrs
    _ ≤ ∑ X ∈ U, (row X).card := card_biUnion_le
    _ ≤ ∑ _X ∈ U, 3 * N ^ 2 := by
      apply sum_le_sum
      intro X hX
      exact card_image_le.trans (partners_bound X (mem_powersetCard.mp hX).2)
    _ = _ := by simp [sum_const, smul_eq_mul, U]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L334-L369 (via LTS Wiki)
private theorem pair_in_samples {A : Type*} [DecidableEq A] (U : Finset A)
    (K : ℕ) {X Y : A} (hX : X ∈ U) (hY : Y ∈ U) (hne : X ≠ Y) :
    ((U.powersetCard K).filter fun B => X ∈ B ∧ Y ∈ B).card ≤
      (U.card - 2).choose (K - 2) := by
  classical
  let S := (U.powersetCard K).filter fun B => X ∈ B ∧ Y ∈ B
  let T := (U \ {X,Y}).powersetCard (K-2)
  have hi : Set.InjOn (fun B : Finset A => B \ {X,Y}) (↑S) := by
    intro B hB C hC eq
    have hB' := (mem_filter.mp hB).2
    have hC' := (mem_filter.mp hC).2
    ext z
    by_cases h : z ∈ ({X,Y} : Finset A)
    · simp only [mem_insert, mem_singleton] at h
      rcases h with rfl|rfl <;> simp [hB',hC']
    · have eq' : B \ {X,Y} = C \ {X,Y} := eq
      simpa [h] using (show z ∈ B \ {X,Y} ↔ z ∈ C \ {X,Y} by rw [eq'])
  have hsub : S.image (fun B : Finset A => B \ {X,Y}) ⊆ T := by
    intro Z hZ
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hZ
    obtain ⟨hB',hbX,hbY⟩ := mem_filter.mp hB
    obtain ⟨hsub,hBc⟩ := mem_powersetCard.mp hB'
    have hpair : ({X,Y} : Finset A) ⊆ B := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl|rfl <;> assumption
    exact mem_powersetCard.mpr ⟨fun z hz => mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hz).1, (mem_sdiff.mp hz).2⟩, by
      simp [card_sdiff_of_subset hpair, hBc, hne]⟩
  have hn : ({X,Y} : Finset A) ⊆ U := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl|rfl <;> assumption
  have hTc : T.card = (U.card-2).choose (K-2) := by
    simp [T, card_sdiff_of_subset hn, hne]
  rw [← hTc, ← card_image_of_injOn hi]
  exact card_le_card hsub

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L372-L399 (via LTS Wiki)
private theorem clash_sum {V : Type*} [DecidableEq V] (U : Finset (Finset V)) (K : ℕ) :
    (∑ B ∈ U.powersetCard K, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card) ≤
      (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card * (U.card-2).choose (K-2) := by
  classical
  let S := U.powersetCard K
  have sf (B : Finset (Finset V)) (hB : B ∈ S) :
      ((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)) = (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).filter (fun p => p.1 ∈ B ∧ p.2 ∈ B) := by
    have hsub := (mem_powersetCard.mp hB).1
    ext p
    rw [clash_mem, mem_filter, clash_mem]
    exact ⟨fun h => ⟨⟨hsub h.1,hsub h.2.1,h.2.2⟩,h.1,h.2.1⟩,
      fun h => ⟨h.2.1,h.2.2,h.1.2.2⟩⟩
  calc
    (∑ B ∈ S, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card) =
        ∑ B ∈ S, ∑ p ∈ ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)), if p.1 ∈ B ∧ p.2 ∈ B then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro B hB
      rw [sf B hB, sum_boole]
      simp
    _ = ∑ p ∈ ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)), ∑ B ∈ S, if p.1 ∈ B ∧ p.2 ∈ B then (1 : ℕ) else 0 :=
      sum_comm
    _ ≤ ∑ _p ∈ ((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card)), (U.card-2).choose (K-2) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨h1,h2,hne,_⟩ := clash_mem.mp hp
      rw [sum_boole]
      exact pair_in_samples U K h1 h2 hne
    _ = _ := by simp [sum_const, smul_eq_mul]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L402-L411 (via LTS Wiki)
private theorem pair_choose_identity (M K : ℕ) (hK : 2 ≤ K) :
    M * (M-1) * (M-2).choose (K-2) = K * (K-1) * M.choose K := by
  have eq := congrArg (2 * ·) (Nat.choose_mul (n := M) (k := K) (s := 2) hK)
  have h (n : ℕ) : 2 * n.choose 2 = n * (n-1) := by
    simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_comm] using
      (Nat.descFactorial_eq_factorial_mul_choose n 2).symm
  calc
    _ = 2 * (M.choose 2 * (M-2).choose (K-2)) := by rw [← h]; ring
    _ = 2 * (M.choose K * K.choose 2) := eq.symm
    _ = _ := by rw [← h K]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L413-L445 (via LTS Wiki)
private theorem choose4_lower {N : ℕ} (hN : 650 ≤ N) :
    24 * N ^ 3 < N.choose 4 - 1 := by
  have eq : 24 * N.choose 4 = N * (N-1) * (N-2) * (N-3) := by
    simpa [Nat.descFactorial_succ, Nat.factorial_succ, Nat.mul_assoc, Nat.mul_comm,
      Nat.mul_left_comm] using (Nat.descFactorial_eq_factorial_mul_choose N 4).symm
  have hprod : 199^3 * N^4 ≤ (200^3 * 24) * N.choose 4 := by
    calc
      _ = N*(199*N)*(199*N)*(199*N) := by ring
      _ ≤ N*(200*(N-1))*(200*(N-2))*(200*(N-3)) := by
        apply Nat.mul_le_mul
        · apply Nat.mul_le_mul
          · exact Nat.mul_le_mul_left _ (by omega)
          · omega
        · omega
      _ = _ := by
        rw [show (200 : ℕ)^3 * 24 * N.choose 4 = 200^3 * (24 * N.choose 4) by ring, eq]
        ring
  have hprod' : 199^3 * N^4 ≤ 199^3 * (25*N.choose 4) := by
    refine hprod.trans ?_
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by decide)
  have lower : N^4 ≤ 25*N.choose 4 := Nat.le_of_mul_le_mul_left hprod' (by decide)
  have hn3 : 1 ≤ N^3 := Nat.one_le_pow _ _ (by omega)
  have hstrict : 25*(24*N^3+1) < N^4 := by
    calc
      _ ≤ 25*(25*N^3) := by
        apply Nat.mul_le_mul_left
        omega
      _ = (25*25)*N^3 := by ring
      _ < N*N^3 := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ = N^4 := by ring
  have h := hstrict.trans_le lower
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L448-L512 (via LTS Wiki)
theorem collisions {N : ℕ} (hN : 650 ≤ N) :
    let U := (Finset.univ : Finset (Fin N)).powersetCard 4
    let samples := U.powersetCard (2*N)
    2 * (samples.filter (fun B => ¬ ∃ C ∈ B.powerset,
      3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1)).card
      < samples.card := by
  classical
  let U := (univ : Finset (Fin N)).powersetCard 4
  let S := U.powersetCard (2*N)
  let bad := S.filter fun B => ¬ ∃ C ∈ B.powerset,
    3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1
  let M := U.card
  let K := 2*N
  let A := M.choose K
  let R := (M-2).choose (K-2)
  change 2 * bad.card < S.card
  have hS : S.card = A := card_powersetCard _ _
  have hM : M = N.choose 4 := by simp [M,U]
  have lower : 24 * N^3 < M-1 := hM ▸ choose4_lower hN
  have hK : 2 ≤ K := by dsimp [K]; omega
  have h3 : N ≤ N^3 := by
    calc
      N = N * 1 := by ring
      _ ≤ N * N^2 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ (by omega))
      _ = N^3 := by ring
  have hKM : K ≤ M := by dsimp [K]; omega
  have hA : 0 < A := Nat.choose_pos hKM
  have per_bd (B : Finset (Finset (Fin N))) (hB : B ∈ bad) : N ≤ (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card := by
    obtain ⟨hBS, hbad⟩ := mem_filter.mp hB
    have hBc : B.card = 2*N := (mem_powersetCard.mp hBS).2
    obtain ⟨C,hsub,hcl,hlin⟩ := extract_linear B
    have hnot : C.card < 3*N/2 := by
      by_contra! h
      exact hbad ⟨C,mem_powerset.mpr hsub,h,hlin⟩
    omega
  have markov : bad.card * N ≤ M*(3*N^2)*R := by
    calc
      _ = ∑ _B ∈ bad, N := by simp [sum_const, smul_eq_mul]
      _ ≤ ∑ B ∈ bad, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card := sum_le_sum per_bd
      _ ≤ ∑ B ∈ S, (((B).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
      _ ≤ (((U).offDiag.filter (fun p => 2 ≤ (p.1 ∩ p.2).card))).card * R := clash_sum U K
      _ ≤ _ := Nat.mul_le_mul_right _ total_clashes
  have scale : ((M-1)*N) * bad.card ≤ (12*N^4) * A := by
    calc
      _ = (M-1)*(bad.card*N) := by ring
      _ ≤ (M-1)*(M*(3*N^2)*R) := Nat.mul_le_mul_left _ markov
      _ = (3*N^2)*(M*(M-1)*R) := by ring
      _ = (3*N^2)*(K*(K-1)*A) := by rw [pair_choose_identity M K hK]
      _ ≤ (3*N^2)*(K*K*A) := by
        gcongr
        exact Nat.sub_le _ _
      _ = (12*N^4)*A := by dsimp [K]; ring
  have strict : 24 * N^4 < (M-1)*N := by
    calc
      _ = (24*N^3)*N := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_right lower (by omega)
  rw [hS]
  by_contra! h
  have impossible : ((M-1)*N)*A ≤ (24*N^4)*A := calc
    _ ≤ ((M-1)*N)*(2*bad.card) := Nat.mul_le_mul_left _ h
    _ = 2*(((M-1)*N)*bad.card) := by ring
    _ ≤ 2*((12*N^4)*A) := Nat.mul_le_mul_left _ scale
    _ = _ := by ring
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right strict hA)) impossible

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L557-L572 (via LTS Wiki)
lemma paint_choice {n c h w : ℕ} (hn : 5 ≤ n) (hl : h+(n-1).choose 2 < c)
    (hu : c ≤ h+n.choose 2) (hw : w=1 ∨ w=2) :
    ∃ N b : ℕ, n ≤ N ∧ b ≤ 3*N/2 ∧ c+w*b = h+N.choose 2 := by
  have h0 : n.choose 2 = (n-1).choose 2 + (n-1) := by
    have he := Nat.choose_succ_succ (n-1) 1
    rw [show (n-1).succ = n by omega,Nat.choose_one_right,add_comm] at he
    exact he
  rcases hw with rfl|rfl
  · exact ⟨n,h+n.choose 2-c,le_rfl,by omega,by omega⟩
  · by_cases e : (h+n.choose 2-c)%2=0
    · exact ⟨n,(h+n.choose 2-c)/2,le_rfl,by omega,by omega⟩
    · have h1 : (n+1).choose 2 = n.choose 2 + n := by
        simpa [add_comm] using Nat.choose_succ_succ n 1
      have h2 : (n+2).choose 2 = (n+1).choose 2 + (n+1) := by
        exact (Nat.choose_succ_succ (n+1) 1).trans (by rw [Nat.choose_one_right,add_comm])
      exact ⟨n+2,(h+(n+2).choose 2-c)/2,by omega,by omega,by omega⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L592-L631 (via LTS Wiki)
theorem sparse_family {k N b : ℕ} (hk : 5 ≤ k) (hN : 112*(k+1) ≤ N)
    (hb : b ≤ 3*N/2) :
    ∃ B : Finset (Finset (Fin N)), B.card = b ∧
      (∀ X ∈ B, X.card = 4) ∧ (∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1) ∧
      ∀ S : Finset (Fin N), S.card = k+1 → 2*(B.filter (· ⊆ S)).card ≤ k := by
  classical
  let U := (univ : Finset (Fin N)).powersetCard 4
  let samples := U.powersetCard (2*N)
  let excess := samples.filter (fun B => ∃ S ∈ (univ : Finset (Fin N)).powersetCard (k+1),
    k < 2*(B.filter (· ⊆ S)).card)
  let clashes := samples.filter (fun B => ¬ ∃ C ∈ B.powerset,
    3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1)
  have hc : 2*clashes.card < samples.card := collisions (by omega)
  have hM : 2*N ≤ N.choose 4 := by
    by_contra! hsmall
    have : samples.card = 0 := by simp [samples,U,Nat.choose_eq_zero_of_lt hsmall]
    omega
  have he : 2*excess.card < samples.card := dense_count (by omega : 4 ≤ k)
    (by omega : k+1 ≤ N) hM (union_arithmetic (by omega) hN)
  have hbad : ¬ samples ⊆ clashes ∪ excess := by
    intro h
    have := (card_le_card h).trans (card_union_le _ _)
    omega
  obtain ⟨A,ha,hgood⟩ := not_subset.mp hbad
  have useful : ∃ C ∈ A.powerset,
      3*N/2 ≤ C.card ∧ ∀ X ∈ C, ∀ Y ∈ C, X ≠ Y → (X ∩ Y).card ≤ 1 := by
    by_contra bad
    exact hgood (mem_union_left _ (mem_filter.mpr ⟨ha,bad⟩))
  obtain ⟨C,hcA,hsize,hl⟩ := useful
  obtain ⟨B,hbc,hbe⟩ := exists_subset_card_eq (hb.trans hsize)
  have hba : B ⊆ A := hbc.trans (mem_powerset.mp hcA)
  refine ⟨B,hbe,?_,fun X hx Y hy => hl X (hbc hx) Y (hbc hy),?_⟩
  · intro X hx
    exact (mem_powersetCard.mp ((mem_powersetCard.mp ha).1 (hba hx))).2
  · intro S hs
    by_contra! hgt
    have hsub : B.filter (· ⊆ S) ⊆ A.filter (· ⊆ S) := filter_subset_filter _ hba
    have hlarge := lt_of_lt_of_le hgt (Nat.mul_le_mul_left 2 (card_le_card hsub))
    exact hgood (mem_union_right _ (mem_filter.mpr
      ⟨ha,S,mem_powersetCard.mpr ⟨subset_univ _,hs⟩,hlarge⟩))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L662-L736 (via LTS Wiki)
private theorem exists_repaint {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (left right : ι ↪ α) (separate : ∀ i j, left i ≠ right j) :
    ∃ paint : α → α, ∀ S : Finset α,
      (S.image paint).card = S.card - (univ.filter (fun i => left i ∈ S ∧ right i ∈ S)).card := by
  classical
  let paint (x : α) : α := if h : ∃ j, right j = x then left h.choose else x
  let doubleHits (S : Finset α) : Finset ι :=
    univ.filter (fun j => left j ∈ S ∧ right j ∈ S)
  let retained (S : Finset α) : Finset α := S \ (doubleHits S).image right

  have repaint_left (j : ι) : paint (left j) = left j := by
      have h : ¬ ∃ i, right i = left j := fun ⟨i, hi⟩ => separate j i hi.symm
      simp [paint, h]

  have repaint_right (j : ι) : paint (right j) = left j := by
      let h : ∃ i, right i = right j := ⟨j, rfl⟩
      dsimp only [paint]
      rw [dif_pos h, right.injective h.choose_spec]

  have repaint_unmatched {x : α} (h : ∀ j, right j ≠ x) : paint x = x := by
      simp [paint, not_exists.mpr h]

  have retained_image (S : Finset α) :
        (retained S).image (paint) = S.image (paint) := by
      refine Subset.antisymm (image_subset_image (sdiff_subset)) ?_
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      by_cases hr : x ∈ retained S
      · exact mem_image.mpr ⟨x, hr, rfl⟩
      · have hd : x ∈ (doubleHits S).image right := by
          by_contra notmem
          exact hr (mem_sdiff.mpr ⟨hx, notmem⟩)
        obtain ⟨i, hi, rfl⟩ := mem_image.mp hd
        have hleft : left i ∈ S := (mem_filter.mp hi).2.1
        have hkeep : left i ∈ retained S := by
          refine mem_sdiff.mpr ⟨hleft, ?_⟩
          rintro hbad
          obtain ⟨j, hj, hbad⟩ := mem_image.mp hbad
          exact separate i j hbad.symm
        exact mem_image.mpr ⟨left i, hkeep, by rw [repaint_left, repaint_right]⟩

  have injective_retained (S : Finset α) :
        Set.InjOn (paint) (retained S) := by
      intro x hx y hy equal
      have hxS : x ∈ S := (mem_sdiff.mp hx).1
      have hyS : y ∈ S := (mem_sdiff.mp hy).1
      by_cases ex : ∃ i, right i = x
      · obtain ⟨i, rfl⟩ := ex
        rw [repaint_right] at equal
        by_cases ey : ∃ j, right j = y
        · obtain ⟨j, rfl⟩ := ey
          rw [repaint_right] at equal
          rw [left.injective equal]
        · rw [repaint_unmatched (not_exists.mp ey)] at equal
          have hits : i ∈ doubleHits S := mem_filter.mpr ⟨mem_univ _, equal ▸ hyS, hxS⟩
          exact False.elim ((mem_sdiff.mp hx).2 (mem_image.mpr ⟨i, hits, rfl⟩))
      · rw [repaint_unmatched (not_exists.mp ex)] at equal
        by_cases ey : ∃ i, right i = y
        · obtain ⟨i, rfl⟩ := ey
          rw [repaint_right] at equal
          have hits : i ∈ doubleHits S := mem_filter.mpr ⟨mem_univ _, equal ▸ hxS, hyS⟩
          exact False.elim ((mem_sdiff.mp hy).2 (mem_image.mpr ⟨i, hits, rfl⟩))
        · rwa [repaint_unmatched (not_exists.mp ey)] at equal

  have palette_card (S : Finset α) :
        (S.image (paint)).card = S.card - (doubleHits S).card := by
      rw [← retained_image S, card_image_of_injOn (injective_retained S)]
      have subset : (doubleHits S).image right ⊆ S := by
        intro a ha
        obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
        exact (mem_filter.mp hi).2.2
      change (S \ (doubleHits S).image right).card = _
      rw [card_sdiff_of_subset subset, card_image_of_injective _ right.injective]

  exact ⟨paint, palette_card⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L738-L868 (via LTS Wiki)
theorem exists_internal_palette {V : Type*} [Fintype V] [DecidableEq V]
    (B : Finset (Finset V)) (hf : ∀ X ∈ B, X.card = 4)
    (hp : ∀ X ∈ B, ∀ Y ∈ B, X ≠ Y → (X ∩ Y).card ≤ 1)
    {w : ℕ} (hw : w ≤ 2) :
    ∃ paint : Finset V → Finset V, ∀ S : Finset V,
      (((S.powersetCard 2).image paint).card =
        S.card.choose 2 - w * (B.filter (· ⊆ S)).card) ∧
      w * (B.filter (· ⊆ S)).card ≤ S.card.choose 2 := by
  classical
  let standardEdge : Fin 2 × Bool → Finset (Fin 4)
    | (0, false) => {0,1}
    | (0, true) => {2,3}
    | (1, false) => {0,2}
    | (1, true) => {1,3}

  have standard_injective : Function.Injective standardEdge := by
      intro x y h
      revert h
      revert y x
      decide

  have standard_size (p : Fin 2 × Bool) : (standardEdge p).card = 2 := by
      revert p
      decide

  have standard_cover (j : Fin 2) :
        standardEdge (j,false) ∪ standardEdge (j,true) = univ := by
      revert j
      decide

  let vertices (X : ↥B) : Fin 4 ↪ V :=
    (Fintype.equivFinOfCardEq (α := ↥(X.val : Finset V)) (by simpa using hf X.val X.property)).symm.toEmbedding.trans
      ⟨Subtype.val, Subtype.val_injective⟩

  have vertices_mem (X : ↥B) (i : Fin 4) : vertices X i ∈ X.val := by
      exact ((Fintype.equivFinOfCardEq (α := ↥(X.val : Finset V))
        (by simpa using hf X.val X.property)).symm i).property

  have vertices_surj (X : ↥B) {v : V} (hv : v ∈ X.val) : ∃ i, vertices X i = v := by
      let e := Fintype.equivFinOfCardEq (α := ↥(X.val : Finset V)) (by simpa using hf X.val X.property)
      refine ⟨e ⟨v,hv⟩, ?_⟩
      change (e.symm (e ⟨v,hv⟩)).val = v
      rw [e.symm_apply_apply]

  let pairEdge (X : ↥B) (p : Fin 2 × Bool) : Finset V :=
    (standardEdge p).map (vertices X)

  have pair_subset (X : ↥B) (p : Fin 2 × Bool) : pairEdge X p ⊆ X.val := by
      intro v hv
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hv
      exact vertices_mem X i

  have pair_size (X : ↥B) (p : Fin 2 × Bool) : (pairEdge X p).card = 2 := by
      change ((standardEdge p).map (vertices X)).card = 2
      rw [card_map, standard_size]

  have pair_cover (X : ↥B) (j : Fin 2) :
        pairEdge X (j,false) ∪ pairEdge X (j,true) = X.val := by
      refine Subset.antisymm (union_subset (pair_subset X _) (pair_subset X _)) ?_
      intro v hv
      obtain ⟨i, rfl⟩ := vertices_surj X hv
      have hi : i ∈ standardEdge (j,false) ∪ standardEdge (j,true) := by rw [standard_cover]; exact mem_univ _
      exact mem_union.mpr ((mem_union.mp hi).imp (fun h => mem_map.mpr ⟨i,h,rfl⟩) (fun h => mem_map.mpr ⟨i,h,rfl⟩))

  have pair_unique {X Y : ↥B} {p q : Fin 2 × Bool} (eq : pairEdge X p = pairEdge Y q) : X = Y ∧ p = q := by
      have hXY : X.val = Y.val := by
        by_contra ne
        have hs : pairEdge X p ⊆ X.val ∩ Y.val := subset_inter
          (pair_subset X p) (eq ▸ pair_subset Y q)
        have hc := (card_le_card hs).trans (hp X.val X.property Y.val Y.property ne)
        rw [pair_size] at hc
        omega
      have hXY' : X = Y := Subtype.ext hXY
      subst Y
      exact ⟨rfl, standard_injective (Finset.map_injective (vertices X) eq)⟩

  let pairedSide (other : Bool) : (↥B × Fin w) ↪ Finset V :=
    ⟨fun i => pairEdge i.1 (Fin.castLE hw i.2, other), by
      intro i j eq
      obtain ⟨h1,h2⟩ := pair_unique eq
      exact Prod.ext h1 (Fin.ext (congrArg (fun p : Fin 2 × Bool => p.1.val) h2))⟩

  have pairedSide_separate (i j : ↥B × Fin w) :
        pairedSide false i ≠ pairedSide true j := by
      intro eq
      obtain ⟨_, h⟩ := pair_unique eq
      cases congrArg Prod.snd h

  let doubleHits (S : Finset V) : Finset (↥B × Fin w) :=
    univ.filter (fun i => pairedSide false i ∈ S.powersetCard 2 ∧
      pairedSide true i ∈ S.powersetCard 2)

  have hits_iff (S : Finset V) (i : ↥B × Fin w) :
        i ∈ doubleHits S ↔ i.1.val ⊆ S := by
      dsimp only [doubleHits]
      rw [mem_filter]
      simp only [mem_univ, true_and, mem_powersetCard]
      change (pairEdge i.1 (Fin.castLE hw i.2,false) ⊆ S ∧
          (pairEdge i.1 (Fin.castLE hw i.2,false)).card = 2) ∧
        (pairEdge i.1 (Fin.castLE hw i.2,true) ⊆ S ∧
          (pairEdge i.1 (Fin.castLE hw i.2,true)).card = 2) ↔ _
      simp only [pair_size, and_true]
      rw [← union_subset_iff, pair_cover]

  have hits_count (S : Finset V) :
        (doubleHits S).card =
          (B.filter (· ⊆ S)).card*w := by
      let e : ↥(doubleHits S) ≃
          ↥(B.filter (· ⊆ S)) × Fin w :=
        { toFun := fun i => (⟨i.val.1.val, mem_filter.mpr ⟨i.val.1.property, (hits_iff S i.val).mp i.property⟩⟩, i.val.2)
          invFun := fun j => ⟨(⟨j.1.val,(mem_filter.mp j.1.property).1⟩,j.2),
            (hits_iff S _).mpr (mem_filter.mp j.1.property).2⟩
          left_inv := by intro i; rfl
          right_inv := by intro i; rfl }
      have counts := Fintype.card_congr e
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_fin] at counts
      exact counts

  obtain ⟨paint, hpaint⟩ := exists_repaint (pairedSide false) (pairedSide true) pairedSide_separate
  refine ⟨paint, fun S => ⟨?_, ?_⟩⟩
  · rw [hpaint (S.powersetCard 2)]
    change (S.powersetCard 2).card - (doubleHits S).card = _
    rw [hits_count, card_powersetCard, Nat.mul_comm w]
  · have hsub : (doubleHits S).image (pairedSide true) ⊆ S.powersetCard 2 := by
      intro edge he
      obtain ⟨i, hi, rfl⟩ := mem_image.mp he
      exact (mem_filter.mp hi).2.2
    have hcard := card_le_card hsub
    rw [card_image_of_injective _ (pairedSide true).injective, hits_count,
      card_powersetCard, Nat.mul_comm ((B.filter (· ⊆ S)).card)] at hcard
    exact hcard

end Sparse

lemma edge_image {X A : Type} [DecidableEq X] [DecidableEq A] (L : Finset X → A) :
    ∃ a : Sym2 X → A, ∀ S : Finset X,
      ((S.sym2.filter fun e => ¬e.IsDiag).image a) = (S.powersetCard 2).image L := by
  let a := Sym2.lift ⟨fun x y => L {x,y}, fun x y => congrArg L (pair_comm x y)⟩
  refine ⟨a, fun S => ?_⟩
  ext c
  rw [mem_edges, mem_image]
  constructor
  · rintro ⟨x,hx,y,hy,hxy,rfl⟩
    exact ⟨{x,y}, mem_powersetCard.mpr ⟨show ({x,y} : Finset X) ⊆ S from insert_subset hx (singleton_subset_iff.mpr hy),card_pair hxy⟩,rfl⟩
  · rintro ⟨E,hE,rfl⟩
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hE
    obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hc
    exact ⟨x,hs (by simp),y,hs (by simp),hxy,rfl⟩

/-- Use a common link or a blank link so the first dangerous loss is
odd. A sparse system of four-sets then rules out every larger size.
The counting argument follows @treybeathard-jpg's EricksonTail.avoid. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7fc8ec32e24bbe884be6843d61f6c20de94aee0b/reductions/opg-exact-colorings-of-graphs.R2.H2.R1.H3.R2.lean#L1013-L1072 (via LTS Wiki)
lemma distant {n k u v : ℕ} (hfar : 112*(k+2) ≤ n+1)
    (hu : 2 ≤ u) (hun : u ≤ n) (hv : 2 ≤ v) (hq : v+2 ≤ k) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  obtain ⟨d,o,hd,ho,odd⟩ : ∃ (d : ℕ) (o : Option Unit), d ≤ 1 ∧
      (eraseNone {o}).card = d ∧ Odd (k-v+d) := by
    by_cases h : (k-v)%2 = 0
    · exact ⟨1,some (),by decide,by decide,(k-v)/2,by omega⟩
    · exact ⟨0,none,by decide,by decide,(k-v)/2,by omega⟩
  obtain ⟨N,b,hN,hb,eq⟩ := Sparse.paint_choice (n := n+1) (c := n.choose 2 + u)
    (h := d) (w := 2) (by omega) (by simp; omega) (by rw [next_triangle]; omega) (by omega)
  obtain ⟨B,hB,hf,hp,hs⟩ := Sparse.sparse_family (k := k+1) (by omega)
    (show 112*(k+1+1) ≤ N by omega) hb
  obtain ⟨L,counts⟩ := Sparse.exists_internal_palette B hf hp (le_refl 2)
  obtain ⟨a,ha⟩ := edge_image L
  obtain ⟨h,hh⟩ := decorate a (fun _ => o)
  have hc (S : Finset (Fin N)) (hn : S.Nonempty) :
      (eraseNone (S.sym2.image h)).card + 2 * (B.filter (· ⊆ S)).card =
        S.card.choose 2 + d := by
    rw [hh,ha,image_const hn,ho,(counts S).1]
    have := (counts S).2
    omega
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · have : 0 < N := by omega
    have hu' := hc univ (card_pos.mp (by simpa using this))
    have full : B.filter (· ⊆ (univ : Finset (Fin N))) = B := by simp
    rw [full,hB,card_univ,Fintype.card_fin] at hu'
    omega
  · intro S eqS
    have pos : 0 < S.card := by
      by_contra! hle
      have bd := palette_bound h S
      rw [eqS,show S.card = 0 by omega] at bd
      change k.choose 2 + v ≤ 0 at bd
      omega
    have he := hc S (card_pos.mp pos)
    rw [eqS] at he
    rcases lt_trichotomy S.card (k+1) with lt | same | gt
    · have hsmall := Nat.choose_le_choose 2 (show S.card ≤ k by omega)
      omega
    · rw [same,next_triangle] at he
      obtain ⟨z,hz⟩ := odd
      omega
    · obtain ⟨T,ts,ht⟩ := exists_subset_card_eq (s := S) (n := k+1+1) gt
      have hg := card_le_card (palette_mono h ts)
      have ht' := hc T (card_pos.mp (by omega))
      have ht'' := hs T ht
      rw [eqS] at hg
      rw [ht,next_triangle,next_triangle] at ht'
      omega

/-- A design uses one distinct pair of edges per row. Matching the two
colors of a row loses a color exactly when both edges are present. Only
one cardinality needs the full design bound. -/
lemma design_suffices {n k p q u v : ℕ} (hn : u+p = n) (hk : v+q = k)
    (_hv : 2 ≤ v) (hq : 2 ≤ q)
    (H : ∃ w : ℕ, 1 ≤ w ∧ w < v ∧
      ∃ ℓ : Fin (n+1) → Fin w, Function.Surjective ℓ ∧
        ∃ L R : Fin (p+w) ↪ Finset (Fin (n+1)),
          (∀ i, (L i).card = 2 ∧ (R i).card = 2) ∧ (∀ i j, L i ≠ R j) ∧
          ∀ S : Finset (Fin (n+1)),
            let e := (univ.filter fun i => L i ⊆ S ∧ R i ⊆ S).card
            e ≤ S.card ∧ (S.card = k+1 → e < q + (S.image ℓ).card)) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v := by
  obtain ⟨w,_,hw,ℓ,hl,L,R,he,hd,hS⟩ := H
  obtain ⟨paint,hpaint⟩ := Sparse.exists_repaint L R hd
  obtain ⟨a,ha⟩ := edge_image paint
  obtain ⟨h,hh⟩ := decorate a (some ∘ ℓ)
  let hits (S : Finset (Fin (n+1))) := univ.filter fun i => L i ⊆ S ∧ R i ⊆ S
  have hc (S) : (eraseNone (S.sym2.image h)).card + (hits S).card =
      S.card.choose 2 + (S.image ℓ).card := by
    have eq : univ.filter (fun i => L i ∈ S.powersetCard 2 ∧ R i ∈ S.powersetCard 2) =
        hits S := by
      ext i
      simp only [hits,mem_filter,mem_powersetCard,(he i).1,(he i).2,and_true]
    have sub : (hits S).image L ⊆ S.powersetCard 2 := by
      rintro _ hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact mem_powersetCard.mpr ⟨(mem_filter.mp hi).2.1,(he i).1⟩
    have le := card_le_card sub
    rw [card_image_of_injective _ L.injective,card_powersetCard] at le
    rw [hh,ha,hpaint,eq,card_powersetCard,← image_image,eraseNone_image_some]
    omega
  refine ⟨_,_,inferInstance,inferInstance,h,?_,?_⟩
  · have full := hc univ
    have hu : hits univ = univ := by simp [hits]
    rw [hu,image_univ_of_surjective hl,card_univ,card_univ,card_univ,
      Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,next_triangle] at full
    omega
  · intro S eq
    have hc' := hc S
    rw [eq] at hc'
    have h₀ : (S.image ℓ).card ≤ w := by simpa using card_le_univ (S.image ℓ)
    rcases lt_trichotomy S.card (k+1) with lt | same | gt
    · have hsmall := Nat.choose_le_choose 2 (show S.card ≤ k by omega)
      omega
    · have he' : (hits S).card < q + (S.image ℓ).card := (hS S).2 same
      rw [same,next_triangle] at hc'
      omega
    · obtain ⟨T,ts,ht⟩ := exists_subset_card_eq (s := S) (n := k+1+1) gt
      have hg := card_le_card (palette_mono h ts)
      have ht' := hc T
      have small : (hits T).card ≤ T.card := (hS T).1
      have pos := card_pos.mpr ((card_pos.mp (show 0 < T.card by omega)).image ℓ)
      rw [eq] at hg
      rw [ht,next_triangle,next_triangle] at ht'
      omega

/-- The two top values of a triangular interval, after the small cases
and the automatic link-color construction. -/
def H1 : Prop :=
  ∀ n k p q u v : ℕ, u+p = n → v+q = k → q ≤ 1 → 0 < v → v ≤ u → q ≤ p →
    4 ≤ k.choose 2 + v → k.choose 2 + v < n.choose 2 + u →
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = n.choose 2 + u ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ k.choose 2 + v

/-- A design of single losses for small v. Consecutive four-vertex
windows with periodic link colors are a candidate here. -/
def H2 : Prop :=
  ∀ n k p q u v : ℕ, u+p = n → v+q = k → 2 ≤ q → 2 ≤ v → q ≤ p →
    v+k-1 ≤ u → (v+1)^2 < 12*(k+1) →
    ∃ w : ℕ, 1 ≤ w ∧ w < v ∧
      ∃ ℓ : Fin (n+1) → Fin w, Function.Surjective ℓ ∧
        ∃ L R : Fin (p+w) ↪ Finset (Fin (n+1)),
          (∀ i, (L i).card = 2 ∧ (R i).card = 2) ∧ (∀ i j, L i ≠ R j) ∧
          ∀ S : Finset (Fin (n+1)),
            let e := (univ.filter fun i => L i ⊆ S ∧ R i ⊆ S).card
            e ≤ S.card ∧ (S.card = k+1 → e < q + (S.image ℓ).card)

/-- The remaining bounded-ratio design problem. Both the separation
of the triangular indices and the column capacity bound are required
of the input. All quantification after the parameters is finite. -/
def H3 : Prop :=
  ∀ n k p q u v : ℕ, u+p = n → v+q = k → 2 ≤ q → 13 ≤ v → q ≤ p →
    v+k-1 ≤ u → k+(p-q)*((k-2)/(q-1)) ≤ n →
    n+1 < 112*(k+2) → 12*(k+1) ≤ (v+1)^2 →
    ∃ w : ℕ, 1 ≤ w ∧ w < v ∧
      ∃ ℓ : Fin (n+1) → Fin w, Function.Surjective ℓ ∧
        ∃ L R : Fin (p+w) ↪ Finset (Fin (n+1)),
          (∀ i, (L i).card = 2 ∧ (R i).card = 2) ∧ (∀ i j, L i ≠ R j) ∧
          ∀ S : Finset (Fin (n+1)),
            let e := (univ.filter fun i => L i ⊆ S ∧ R i ⊆ S).card
            e ≤ S.card ∧ (S.card = k+1 → e < q + (S.image ℓ).card)

lemma coordinates {U : ℕ} (h : 0 < U) :
    ∃ n u p : ℕ, U = n.choose 2 + u ∧ 0 < u ∧ u+p = n := by
  have hex : ∃ j : ℕ, U ≤ (j+1).choose 2 :=
    ⟨U, by rw [next_triangle]; omega⟩
  let n := Nat.find hex
  have hu : U ≤ (n+1).choose 2 := Nat.find_spec hex
  rw [next_triangle] at hu
  have hl : n.choose 2 < U := by
    by_cases hz : n = 0
    · rw [hz]; exact h
    · have hp := Nat.find_min hex (m := n-1) (show n-1 < n by omega)
      rw [Nat.sub_add_cancel (show 1 ≤ n by omega)] at hp
      omega
  exact ⟨n,U-n.choose 2,n-(U-n.choose 2),by omega,by omega,by omega⟩

lemma all_cores (h₁ : H1) (h₂ : H2) (h₃ : H3) (U V : ℕ) (hv : 2 ≤ V) (hlt : V < U) :
    ∃ (X A : Type) (_ : Fintype X) (_ : DecidableEq A) (f : Sym2 X → Option A),
      (eraseNone (univ.sym2.image f)).card = U ∧
        ∀ S : Finset X, (eraseNone (S.sym2.image f)).card ≠ V := by
  induction U using Nat.strong_induction_on generalizing V with
  | h U ih =>
    by_cases e : V = 2
    · subst V
      exact two_or_three (B := U) (d := 0) hlt none (by decide)
    by_cases e' : V = 3
    · subst V
      have h := two_or_three (B := U-1) (d := 1) (by omega) (some ()) (by decide)
      rw [Nat.sub_add_cancel (show 1 ≤ U by omega)] at h
      exact h
    obtain ⟨n,u,p,rfl,hu,hn⟩ := coordinates (show 0 < U by omega)
    obtain ⟨k,v,q,rfl,hv',hk⟩ := coordinates (show 0 < V by omega)
    have hK : 2 ≤ k := by
      by_contra! h
      have := Nat.choose_le_choose 2 (show k ≤ 2 by omega)
      rw [Nat.choose_self] at this
      omega
    by_cases gap : n+v < k+u ∨ u < v
    · exact unequal_remainders hu (by omega) hv' (by omega) gap
    have pq : q ≤ p := by omega
    by_cases top : q ≤ 1
    · exact h₁ n k p q u v hn hk top hv' (by omega) pq (by omega) hlt
    by_cases diag : u = v
    · subst u
      have kn : k < n := by
        by_contra! h
        have := Nat.choose_le_choose 2 h
        omega
      exact diagonal_path kn hv' (by omega)
    by_cases unit : v = 1
    · subst v
      exact first_remainder hK (by omega) (by omega)
    by_cases close : u < v+k-1
    · have nc := Nat.choose_pos (show 2 ≤ n by omega)
      exact remove_triangle (by omega) close (ih u (by omega) v (by omega) (by omega))
    by_cases short : n < k + (p-q)*((k-2)/(q-1))
    · exact forest_gap hn hk hu hv' (by omega) pq short
    by_cases far : 112*(k+2) ≤ n+1
    · exact distant far (by omega) (by omega) (by omega) (by omega)
    apply design_suffices hn hk (by omega) (by omega)
    by_cases small : (v+1)^2 < 12*(k+1)
    · exact h₂ n k p q u v hn hk (by omega) (by omega) pq (by omega) small
    · have hbig : 13 ≤ v := by
        by_contra! hle
        have hsq := Nat.mul_le_mul_right v (show v ≤ 12 by omega)
        nlinarith [show v+2 ≤ k by omega, le_of_not_gt small]
      exact h₃ n k p q u v hn hk (by omega) hbig pq (by omega)
        (le_of_not_gt short) (lt_of_not_ge far) (le_of_not_gt small)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_opg_exact_colorings_of_graphs.main := by
  intro h₁ h₂ h₃ c m hm hmc
  constructor
  · intro hp
    by_contra! h
    have bad := expand_core (all_cores h₁ h₂ h₃ (c-1) (m-1) (by omega) (by omega))
    rw [Nat.sub_add_cancel (show 1 ≤ c by omega),Nat.sub_add_cancel hm] at bad
    exact bad hp
  -- Positive cases as in @Air-crypto's R2.
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/opg-exact-colorings-of-graphs.R2.lean (via LTS Wiki)
  · rintro (rfl | rfl | rfl)
    · intro col _
      obtain ⟨d, _, T, hT, _, hmono, _⟩ := stableTail col ∅
      refine ⟨T, hT, ?_⟩
      have h : colorsOn col T = {d} := by
        ext k
        simp only [colorsOn, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨x, hx, y, hy, hne, rfl⟩
          exact hmono x hx y hy hne
        · intro hk
          subst k
          obtain ⟨x,hx,y,hy,hne⟩ := hT.nontrivial
          exact ⟨x,hx,y,hy,hne,hmono x hx y hy hne⟩
      rw [h, Set.ncard_singleton]
    · exact twoColorsFromTail hmc
    · intro col hcol
      refine ⟨Set.univ, Set.infinite_univ, ?_⟩
      rw [hcol, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

end OMA.R_opg_exact_colorings_of_graphs_R3
