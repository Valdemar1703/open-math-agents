import OMAReductions.R_mo_363834_R1_H2_R1
import Mathlib

-- Reduction mo-363834.R1.H2.R1.H2.R1 of step mo-363834.R1.H2.R1.H2
-- Credit: @Valdemar1703
-- Earlier projection and splice ideas: @vavo (desk notes 2619954 and 2620685),
-- @DevinWatson and @lastguru-net (the two ancestor reductions).

namespace OMA.R_mo_363834_R1_H2_R1_H2_R1

/-!
For elementary abelian 3-groups we reduce the whole cycle question to two local
path assertions. H1 only uses spaces of at most 27 points and sets of size 6 to 12.
H2 concerns sets of size at most five and joins of two sets of size at most four.
H3 retains the irreducible case of the parent outside exponent three.

P A x z t means there is an ordering from x to z with distinct consecutive sums
omitting t. F is closure under the third point of an affine line. R is the
prescribed path assertion from H1 without the size bounds. J is the pair of
bridge tests for three paths, and L is a fiber translated by its marked point.
The section hypotheses specify these predicates by equivalences. The final
theorem instantiates them by their formulas.
-/

namespace TernarySums

open Finset
open scoped Classical

variable {G : Type} [AddCommGroup G] [DecidableEq G]

omit [DecidableEq G] in
theorem edges_cons (a b : G) (l : List G) :
    (a :: b :: l).zipWith (· + ·) (a :: b :: l).tail =
      (a + b) :: (b :: l).zipWith (· + ·) (b :: l).tail := rfl

omit [DecidableEq G] in
theorem edges_join {x y : G} {p q : List G}
    (hp : p.getLast? = some x) (hq : q.head? = some y) :
    (p ++ q).zipWith (· + ·) (p ++ q).tail =
      p.zipWith (· + ·) p.tail ++ (x + y) :: q.zipWith (· + ·) q.tail := by
  induction p with
  | nil => simp at hp
  | cons a p ih =>
    cases p with
    | nil =>
      simp at hp
      subst a
      cases q with
      | nil => simp at hq
      | cons b q =>
        simp at hq
        subst b
        rfl
    | cons b p =>
      have h : (b :: p).getLast? = some x := by simpa using hp
      change (a+b) :: ((b :: p) ++ q).zipWith (· + ·) ((b :: p) ++ q).tail =
        (a+b) :: ((b :: p).zipWith (· + ·) (b :: p).tail ++ _)
      rw [ih h]

omit [DecidableEq G] in
theorem edges_mem {p : List G} {t : G} (h : t ∈ p.zipWith (· + ·) p.tail) :
    ∃ a ∈ p, ∃ b ∈ p, t = a + b := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    cases p with
    | nil => simp at h
    | cons b p =>
      rw [edges_cons, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨a, by simp, b, by simp, rfl⟩
      obtain ⟨c, hc, d, hd, he⟩ := ih h
      exact ⟨c, List.mem_cons_of_mem _ hc, d, List.mem_cons_of_mem _ hd, he⟩

omit [DecidableEq G] in
theorem edges_map_add (p : List G) (a : G) :
    (p.map (a + ·)).zipWith (· + ·) (p.map (a + ·)).tail =
      (p.zipWith (· + ·) p.tail).map (a + a + ·) := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => rfl
    | cons y p =>
      simp only [List.map_cons, edges_cons] at ih ⊢
      rw [ih]
      congr 1
      abel

omit [DecidableEq G] in
theorem edges_rev (p : List G) :
    p.reverse.zipWith (· + ·) p.reverse.tail = (p.zipWith (· + ·) p.tail).reverse := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b p =>
      have he : (b :: p).reverse.getLast? = some b := by simp
      rw [List.reverse_cons, edges_join he (show [a].head? = some a from rfl),
        ih, edges_cons, List.reverse_cons]
      rw [add_comm b a]
      rfl

variable {P : Finset G → G → G → G → Prop}
    (path : ∀ (A : Finset G) (x z t : G), P A x z t ↔
      ∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ l.head? = some x ∧
        l.getLast? = some z ∧ (l.zipWith (· + ·) l.tail).Nodup ∧
        t ∉ l.zipWith (· + ·) l.tail)

include path in
theorem path_rev {A : Finset G} {x z t : G} (h : P A x z t) : P A z x t := by
  obtain ⟨l, nd, mem, start, stop, nod, avoid⟩ := (path _ _ _ _).mp h
  refine (path _ _ _ _).mpr ⟨l.reverse, List.nodup_reverse.mpr nd, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using mem
  · simpa using stop
  · simpa using start
  · rw [edges_rev]
    exact List.nodup_reverse.mpr nod
  · rwa [edges_rev, List.mem_reverse]

include path in
theorem path_shift {A : Finset G} {x z t : G} (h : P A x z t) (b : G) :
    P (A.image (b + ·)) (b + x) (b + z) (b + b + t) := by
  obtain ⟨l, nd, mem, start, stop, nod, avoid⟩ := (path _ _ _ _).mp h
  refine (path _ _ _ _).mpr ⟨l.map (b + ·), nd.map (add_right_injective b), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mem]
    ext a
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_image]
  · rw [List.head?_map, start]
    rfl
  · rw [List.getLast?_map, stop]
    rfl
  · rw [edges_map_add]
    exact nod.map (add_right_injective _)
  · rw [edges_map_add]
    intro hh
    obtain ⟨u, hu, he⟩ := List.mem_map.mp hh
    exact avoid ((add_left_cancel he : u = t) ▸ hu)

include path in
theorem path_left {A : Finset G} {x z t : G} (h : P A x z t) : x ∈ A := by
  obtain ⟨l, _, rfl, start, _⟩ := (path _ _ _ _).mp h
  obtain ⟨p, rfl⟩ := List.head?_eq_some_iff.mp start
  simp

include path in
theorem path_right {A : Finset G} {x z t : G} (h : P A x z t) : z ∈ A :=
  path_left path (path_rev path h)

include path in
theorem path_avoid {A : Finset G} {x z s t : G} (h : P A x z s)
    (ht : ∀ i ∈ A, ∀ j ∈ A, t ≠ i + j) : P A x z t := by
  obtain ⟨l, nd, rfl, start, stop, nod, _⟩ := (path _ _ _ _).mp h
  refine (path _ _ _ _).mpr ⟨l, nd, rfl, start, stop, nod, ?_⟩
  intro hh
  obtain ⟨i, hi, j, hj, he⟩ := edges_mem hh
  exact ht _ (List.mem_toFinset.mpr hi) _ (List.mem_toFinset.mpr hj) he

theorem rotate_index {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [finRotate_apply, Fin.val_add_one]
    have hi := i.isLt
    simp only [Fin.ext_iff, Fin.val_last]
    split <;> split <;> omega

-- Avoiding the sum of the endpoints makes the last cyclic edge safe.
include path in
theorem close_path {A : Finset G} {x z : G} (h : P A x z (x + z)) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  obtain ⟨l, nd, mem, start, stop, nod, avoid⟩ := (path _ _ _ _).mp h
  have len : A.card = l.length := mem ▸ List.toFinset_card_of_nodup nd
  have into (u : G) (hu : u ∈ l) : u ∈ A := by rwa [← mem, List.mem_toFinset]
  let f : Fin A.card → A := fun i =>
    ⟨l.get (Fin.cast len i), into _ (l.get_mem _)⟩
  have inj : Function.Injective f := by
    intro i j e
    exact Fin.cast_injective len (nd.get_inj_iff.mp (congrArg Subtype.val e))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp⟩), ?_⟩
  let m := l.zipWith (· + ·) l.tail
  let b := m ++ [x + z]
  have mn : m.length = l.length - 1 := by simp [m]
  have bn : b.Nodup := by
    refine List.nodup_append.mpr ⟨nod, by simp, ?_⟩
    intro a ha c hc
    rw [List.mem_singleton] at hc
    subst c
    exact fun e => avoid (e ▸ ha)
  rw [List.head?_eq_getElem?, List.getElem?_eq_some_iff] at start
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_some_iff] at stop
  obtain ⟨pos, e0⟩ := start
  obtain ⟨_, e1⟩ := stop
  have bl : b.length = A.card := by simp [b, mn]; omega
  have idx (i : Fin A.card) :
      (f i : G) + (f (finRotate _ i) : G) = b[i.val]'(by omega) := by
    change l[i.val]'(by omega) + l[(finRotate A.card i).val]'(by omega) = _
    by_cases hlt : i.val + 1 < A.card
    · have hrot := rotate_index i
      rw [if_pos hlt] at hrot
      dsimp only [b]
      rw [List.getElem_append_left (show i.val < m.length by omega)]
      dsimp only [m]
      rw [List.getElem_zipWith, List.getElem_tail]
      congr 1
      exact getElem_congr rfl hrot (by omega)
    · have hrot := rotate_index i
      rw [if_neg hlt] at hrot
      have ei : i.val = l.length - 1 := by omega
      have hl : l[i.val] = z := (getElem_congr (c := l) rfl ei (by omega)).trans e1
      have hr : l[(finRotate A.card i).val] = x := (getElem_congr (c := l) rfl hrot (by omega)).trans e0
      dsimp only [b]
      rw [List.getElem_append_right (show m.length ≤ i.val by omega), hl, hr, add_comm z x]
      symm; apply List.getElem_singleton
  intro i j he
  change (f i : G) + (f (finRotate _ i) : G) = (f j : G) + (f (finRotate _ j) : G) at he
  rw [idx, idx] at he
  exact Fin.ext (bn.getElem_inj_iff.mp he)

omit [AddCommGroup G] [DecidableEq G] in
theorem three_sep {p q r : List G} {f : G → ZMod 3}
    (np : p.Nodup) (nq : q.Nodup) (nr : r.Nodup)
    (fp : ∀ i ∈ p, f i = -1) (fq : ∀ i ∈ q, f i = 0)
    (fr : ∀ i ∈ r, f i = 1) : (p ++ (q ++ r)).Nodup := by
  refine List.nodup_append.mpr ⟨np, List.nodup_append.mpr ⟨nq, nr, ?_⟩, ?_⟩
  · intro i hi j hj he
    subst j
    exact (by decide : (0 : ZMod 3) ≠ 1) ((fq i hi).symm.trans (fr i hj))
  · intro i hi j hj he
    subst j
    rcases List.mem_append.mp hj with h | h
    · exact (by decide : (-1 : ZMod 3) ≠ 0) ((fp i hi).symm.trans (fq i h))
    · exact (by decide : (-1 : ZMod 3) ≠ 1) ((fp i hi).symm.trans (fr i h))

omit [AddCommGroup G] [DecidableEq G] in
theorem edge_slices {p q r : List G} {a b t : G} {f : G → ZMod 3}
    (np : p.Nodup) (nq : q.Nodup) (nr : r.Nodup)
    (fp : ∀ i ∈ p, f i = 1) (fq : ∀ i ∈ q, f i = 0)
    (fr : ∀ i ∈ r, f i = -1) (fa : f a = -1) (fb : f b = 1) (ft : f t = 0)
    (ha : a ∉ r) (hb : b ∉ p) (ht : t ∉ q) :
    (p ++ a :: (q ++ b :: r)).Nodup ∧ t ∉ p ++ a :: (q ++ b :: r) := by
  have h : ((a :: r) ++ (q ++ b :: p)).Nodup := by
    refine three_sep (f := f) (List.nodup_cons.mpr ⟨ha, nr⟩) nq
      (List.nodup_cons.mpr ⟨hb, np⟩) ?_ fq ?_
    · simpa only [List.forall_mem_cons] using And.intro fa fr
    · simpa only [List.forall_mem_cons] using And.intro fb fp
  have h1 : t ∉ p := fun e => (by decide : (0 : ZMod 3) ≠ 1) (ft.symm.trans (fp _ e))
  have h2 : t ∉ r := fun e => (by decide : (0 : ZMod 3) ≠ -1) (ft.symm.trans (fr _ e))
  have h3 : t ≠ a := fun e => (by decide : (0 : ZMod 3) ≠ -1)
    (ft.symm.trans ((congrArg f e).trans fa))
  have h4 : t ≠ b := fun e => (by decide : (0 : ZMod 3) ≠ 1)
    (ft.symm.trans ((congrArg f e).trans fb))
  refine ⟨?_, by simp [h1,h2,h3,h4,ht]⟩
  have he : List.Perm (p ++ a :: (q ++ b :: r)) ((a :: r) ++ (q ++ b :: p)) := by
    rw [List.cons_append]
    refine List.Perm.trans List.perm_append_comm (List.Perm.cons _ ?_)
    refine List.Perm.trans ?_ List.perm_append_comm
    change List.Perm ((q ++ b :: r) ++ p) ((q ++ b :: p) ++ r)
    simp only [List.append_assoc, List.cons_append]
    exact List.Perm.append_left _ (List.Perm.cons _ List.perm_append_comm)
  exact he.nodup_iff.mpr h

omit [DecidableEq G] in
theorem projected_edges (f : G →+ ZMod 3) {p : List G} {i : ZMod 3}
    (fp : ∀ a ∈ p, f a = i) : ∀ t ∈ p.zipWith (· + ·) p.tail, f t = i + i := by
  intro t ht
  obtain ⟨a, ha, b, hb, rfl⟩ := edges_mem ht
  rw [map_add, fp a ha, fp b hb]

-- A bridge has the label of the internal edges of the opposite outer slice.
include path in
theorem three_paths (f : G →+ ZMod 3) {B M C : Finset G} {x y v w u z t : G}
    (hb : ∀ a ∈ B, f a = -1) (hm : ∀ a ∈ M, f a = 0) (hc : ∀ a ∈ C, f a = 1)
    (ht : f t = 0)
    (hp : P B x y (w+u)) (hq : P M v w t) (hr : P C u z (y+v)) :
    P (B ∪ (M ∪ C)) x z t := by
  have ha : f (y + v) = -1 := by
    rw [map_add, hb _ (path_right path hp), hm _ (path_left path hq), add_zero]
  have hd : f (w + u) = 1 := by
    rw [map_add, hm _ (path_right path hq), hc _ (path_left path hr), zero_add]
  obtain ⟨p, np, ep, sp, tp, dp, ap⟩ := (path _ _ _ _).mp hp
  obtain ⟨q, nq, eq, sq, tq, dq, aq⟩ := (path _ _ _ _).mp hq
  obtain ⟨r, nr, er, sr, tr, dr, ar⟩ := (path _ _ _ _).mp hr
  have fp : ∀ i ∈ p, f i = -1 := by simpa [← ep] using hb
  have fq : ∀ i ∈ q, f i = 0 := by simpa [← eq] using hm
  have fr : ∀ i ∈ r, f i = 1 := by simpa [← er] using hc
  refine (path _ _ _ _).mpr ⟨p ++ (q ++ r), three_sep (f := f) np nq nr fp fq fr,
    by rw [List.toFinset_append, List.toFinset_append, ep, eq, er],
    by rw [List.head?_append, sp]; rfl,
    by rw [List.getLast?_append, List.getLast?_append, tr]; rfl, ?_⟩
  have hqr : (q ++ r).head? = some v := by rw [List.head?_append, sq]; rfl
  rw [edges_join tp hqr, edges_join tq sr]
  have fp' := projected_edges f fp
  have fq' := projected_edges f fq
  have fr' := projected_edges f fr
  rw [show (-1 : ZMod 3) + -1 = 1 by decide] at fp'
  rw [zero_add] at fq'
  rw [show (1 : ZMod 3) + 1 = -1 by decide] at fr'
  exact edge_slices (f := f) dp dq dr fp' fq' fr' ha hd ht ar ap aq

variable [Module (ZMod 3) G]

omit [DecidableEq G] in
theorem dbl (x : G) : x + x = -x := by
  rw [← two_smul (ZMod 3) x, show (2 : ZMod 3) = -1 by decide, neg_one_smul]

omit [DecidableEq G] in
theorem triple (x : G) : x + x + x = 0 := by rw [dbl, neg_add_cancel]

theorem third (i : ZMod 3) : i = -1 ∨ i = 0 ∨ i = 1 := by revert i; decide

omit [AddCommGroup G] [DecidableEq G] [Module (ZMod 3) G] in
theorem outside {A : Finset G} (S : Finset G) (h : S.card < A.card) :
    ∃ a ∈ A, a ∉ S := exists_mem_notMem_of_card_lt_card h

omit [AddCommGroup G] [DecidableEq G] [Module (ZMod 3) G] in
theorem pick {A : Finset G} (h : 0 < A.card) : ∃ a, a ∈ A := card_pos.mp h

omit [AddCommGroup G] [DecidableEq G] [Module (ZMod 3) G] in
theorem pick_one {A : Finset G} (h : 1 < A.card) (x : G) : ∃ a ∈ A, a ≠ x := by
  simpa only [mem_singleton] using outside (A := A) {x} (by simpa)

omit [AddCommGroup G] [Module (ZMod 3) G] in
theorem pick_two {A : Finset G} (h : 2 < A.card) (x y : G) :
    ∃ a ∈ A, a ≠ x ∧ a ≠ y := by
  simpa only [mem_insert, mem_singleton, not_or] using
    outside (A := A) {x,y} (lt_of_le_of_lt card_le_two h)

omit [AddCommGroup G] [Module (ZMod 3) G] in
theorem pick_three {A : Finset G} (h : 3 < A.card) (x y z : G) :
    ∃ a ∈ A, a ≠ x ∧ a ≠ y ∧ a ≠ z := by
  simpa only [mem_insert, mem_singleton, not_or] using
    outside (A := A) {x,y,z} (lt_of_le_of_lt card_le_three h)

variable {F : Finset G → Prop}
    (flat : ∀ A, F A ↔ ∀ i ∈ A, ∀ j ∈ A, -(i+j) ∈ A)
    {R : Finset G → Prop}
    (rule : ∀ A, R A ↔ ∀ x ∈ A, ∀ z ∈ A, x ≠ z → ∀ t, t ≠ -x → t ≠ -z →
      (F A → t = x+z) → (t+x+z ∈ A ∨ ¬ F (insert (t+x+z) A)) → P A x z t)

include flat in
omit [DecidableEq G] [Module (ZMod 3) G] in
theorem flat_neg {A : Finset G} (h : F A) (hz : 0 ∈ A) {a : G} (ha : a ∈ A) :
    -a ∈ A := by simpa only [add_zero] using (flat _).mp h _ ha _ hz

include flat in
omit [DecidableEq G] [Module (ZMod 3) G] in
theorem flat_add {A : Finset G} (h : F A) (hz : 0 ∈ A) {a b : G}
    (ha : a ∈ A) (hb : b ∈ A) : a+b ∈ A := by
  simpa only [neg_neg] using flat_neg flat h hz ((flat _).mp h _ ha _ hb)

include flat in
omit [DecidableEq G] [Module (ZMod 3) G] in
theorem flat_sub {A : Finset G} (h : F A) (hz : 0 ∈ A) {a b : G}
    (ha : a ∈ A) (hb : b ∈ A) : a-b ∈ A := by
  rw [sub_eq_add_neg]
  exact flat_add flat h hz ha (flat_neg flat h hz hb)

include flat in
theorem flat_shift {A : Finset G} (b : G) (h : F A) : F (A.image (b + ·)) := by
  refine (flat _).mpr ?_
  intro x hx z hz
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hz
  refine mem_image.mpr ⟨_, (flat _).mp h _ hi _ hj, ?_⟩
  rw [show b+i+(b+j) = b+b+(i+j) by abel, dbl]
  abel

omit [Module (ZMod 3) G] in
theorem cancel_image (A : Finset G) (b : G) :
    (A.image (b + ·)).image (-b + ·) = A := by
  rw [image_image]
  simp only [Function.comp_def, neg_add_cancel_left, image_id']

-- A failed midpoint test determines the only possible point that can complete a flat.
include flat in
omit [Module (ZMod 3) G] in
theorem hole {A : Finset G} (h : ¬ F A) :
    ∃ u, u ∉ A ∧ ∀ t, F (insert t A) → t = u := by
  rw [flat] at h
  push Not at h
  obtain ⟨a, ha, b, hb, hh⟩ := h
  refine ⟨_, hh, ?_⟩
  intro t ht
  exact ((mem_insert.mp ((flat _).mp ht _ (mem_insert_of_mem ha)
    _ (mem_insert_of_mem hb))).resolve_right hh).symm

include flat in
omit [DecidableEq G] in
theorem flat_pow {A : Finset G} (h : F A) (hz : 0 ∈ A) :
    ∃ n : ℕ, A.card = 3 ^ n := by
  let S : Submodule (ZMod 3) G := {
    carrier := (↑A : Set G)
    zero_mem' := hz
    add_mem' := fun {a b} ha hb => flat_add flat h hz ha hb
    smul_mem' := by
      intro c a ha
      change c • a ∈ A
      rcases third c with rfl | rfl | rfl
      · rw [neg_one_smul]
        exact flat_neg flat h hz ha
      · rwa [zero_smul]
      · rwa [one_smul] }
  let : Fintype S := inferInstanceAs (Fintype ↥A)
  refine ⟨Module.finrank (ZMod 3) S, ?_⟩
  rw [← Fintype.card_coe]
  change Fintype.card S = _
  rw [Module.card_eq_pow_finrank (K := ZMod 3), ZMod.card]

include flat in
omit [DecidableEq G] in
theorem flat_size {A : Finset G} (h : F A) (hz : 0 ∈ A) :
    A.card = 1 ∨ A.card = 3 ∨ 9 ≤ A.card := by
  obtain ⟨n, e⟩ := flat_pow flat h hz
  rw [e]
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | n+2 =>
    right; right
    exact Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : 2 ≤ n+2)

include flat rule in
theorem on_flat {A : Finset G} (h : F A) (hr : R A)
    {x z : G} (hx : x ∈ A) (hz : z ∈ A) (hxz : x ≠ z) :
    P A x z (x+z) := by
  refine (rule _).mp hr _ hx _ hz hxz _ ?_ ?_ (fun _ => rfl) (Or.inl ?_)
  · rw [← dbl]
    exact fun e => hxz (add_left_cancel e.symm)
  · rw [← dbl]
    exact fun e => hxz (add_right_cancel e)
  · rw [show x+z+x+z = (x+z)+(x+z) by abel, dbl]
    exact (flat _).mp h _ hx _ hz

include flat rule in
omit [Module (ZMod 3) G] in
theorem off_flat {A : Finset G} (h : ¬ F A) (hr : R A) :
    ∃ k, ∀ x ∈ A, ∀ z ∈ A, x ≠ z → ∀ t, t ≠ -x → t ≠ -z →
      t+x+z ≠ k → P A x z t := by
  obtain ⟨k, _, hk⟩ := hole flat h
  refine ⟨k, ?_⟩
  intro x hx z hz hxz t htx htz hn
  exact (rule _).mp hr x hx z hz hxz t htx htz (fun ha => (h ha).elim)
    (Or.inr fun ht => hn (hk _ ht))

include flat rule in
theorem off_small {A : Finset G} (h : ¬ F A) (hz : 0 ∈ A) (hr : R A)
    (lb : 6 ≤ A.card) (ub : A.card ≤ 7)
    {y t : G} (hy : y ∈ A) (hy0 : y ≠ 0) (ht0 : t ≠ 0) (hty : t ≠ -y) :
    P A 0 y t := by
  refine (rule _).mp hr 0 hz y hy hy0.symm t (by simpa) hty
    (fun ha => (h ha).elim) (Or.inr ?_)
  intro ht
  have ha := flat_size flat ht (mem_insert_of_mem hz)
  have hc := card_insert_le (t+0+y) A
  have hd := card_le_card (subset_insert (t+0+y) A)
  omega

include flat rule in
theorem get_close {A : Finset G} (hr : R A) (ha : 3 ≤ A.card) :
    ∃ x z, P A x z (x+z) := by
  obtain ⟨x, hx⟩ := pick (A := A) (by omega)
  by_cases hf : F A
  · obtain ⟨z, hz, hzx⟩ := pick_one (A := A) (by omega) x
    exact ⟨x, z, on_flat flat rule hf hr hx hz hzx.symm⟩
  obtain ⟨k, hk⟩ := off_flat flat rule hf hr
  obtain ⟨z, hz, hzx, hz'⟩ := pick_two (A := A) (by omega) x (-k-x)
  refine ⟨x, z, hk x hx z hz hzx.symm (x+z) ?_ ?_ ?_⟩
  · rw [← dbl]
    exact fun e => hzx (add_left_cancel e)
  · rw [← dbl]
    exact fun e => hzx (add_right_cancel e.symm)
  · rw [show x+z+x+z = (x+z)+(x+z) by abel, dbl]
    intro e
    apply hz'
    rw [← e]
    abel

-- Select endpoints outside prescribed lists. A full affine slice has a forced missing sum.
include path flat rule in
theorem get_middle {A : Finset G} (hr : R A) (X Y : Finset G) (t : G)
    (hx : X.card + 1 < A.card) (hy : Y.card + 4 < A.card)
    (hxy : X.card + Y.card + 1 < A.card) :
    ∃ v w, v ∉ X ∧ w ∉ Y ∧ v ≠ w ∧ P A v w t ∧ (t ≠ 0 → v+w ≠ 0) := by
  by_cases hf : F A
  · by_cases ht : -t ∈ A
    · let W := Y.image (t - ·)
      have hw : W.card ≤ Y.card := card_image_le
      have hu := card_union_le X W
      have hi := card_insert_le (-t) (X ∪ W)
      obtain ⟨v, hv, hav⟩ := outside (A := A) (insert (-t) (X ∪ W)) (by omega)
      simp only [mem_insert, mem_union, not_or] at hav
      have he : v + (t-v) = t := by abel
      have ht' : t-v ∈ A := by
        rw [show t-v = -(-t+v) by abel]
        exact (flat _).mp hf _ ht _ hv
      have hn : v ≠ t-v := by
        intro e
        have h : v+v = t := by rwa [← e] at he
        rw [dbl] at h
        exact hav.1 (by rw [← h, neg_neg])
      refine ⟨v, t-v, hav.2.1, ?_, hn, ?_, by rw [he]; exact id⟩
      · intro hit
        exact hav.2.2 (mem_image.mpr ⟨_, hit, by abel⟩)
      · simpa only [he] using on_flat flat rule hf hr hv ht' hn
    obtain ⟨v, hv, nv⟩ := outside (A := A) X (by omega)
    have h := card_union_le Y {v,-v}
    have h' : ({v,-v} : Finset G).card ≤ 2 := card_le_two
    obtain ⟨w, hw, nw⟩ := outside (A := A) (Y ∪ {v,-v}) (by omega)
    simp only [mem_union, mem_insert, mem_singleton, not_or] at nw
    refine ⟨v, w, nv, nw.1, (Ne.symm nw.2.1), path_avoid path
      (on_flat flat rule hf hr hv hw (Ne.symm nw.2.1)) ?_, ?_⟩
    · intro i hi j hj e
      exact ht (e.symm ▸ (flat _).mp hf _ hi _ hj)
    · intro _ e
      exact nw.2.2 (eq_neg_of_add_eq_zero_right e)
  obtain ⟨k, hk⟩ := off_flat flat rule hf hr
  have hi := card_insert_le (-t) X
  obtain ⟨v, hv, nv⟩ := outside (A := A) (insert (-t) X) (by omega)
  simp only [mem_insert, not_or] at nv
  have h := card_union_le Y {v,-v,-t,k-(t+v)}
  have h' : ({v,-v,-t,k-(t+v)} : Finset G).card ≤ 4 := card_le_four
  obtain ⟨w, hw, nw⟩ := outside (A := A) (Y ∪ {v,-v,-t,k-(t+v)}) (by omega)
  simp only [mem_union, mem_insert, mem_singleton, not_or] at nw
  obtain ⟨wy, wv, wv', wt, wk⟩ := nw
  refine ⟨v, w, nv.2, wy, (Ne.symm wv), hk _ hv _ hw (Ne.symm wv) _ ?_ ?_ ?_, ?_⟩
  · intro e
    exact nv.1 (by rw [e, neg_neg])
  · intro e
    exact wt (by rw [e, neg_neg])
  · intro e
    apply wk
    rw [← e]
    abel
  · intro _ e
    exact wv' (eq_neg_of_add_eq_zero_right e)

omit [AddCommGroup G] [Module (ZMod 3) G] in
theorem pick_four {A : Finset G} (h : 4 < A.card) (w x y z : G) :
    ∃ a ∈ A, a ≠ w ∧ a ≠ x ∧ a ≠ y ∧ a ≠ z := by
  simpa only [mem_insert, mem_singleton, not_or] using
    outside (A := A) {w,x,y,z} (lt_of_le_of_lt card_le_four h)

variable (small : ∀ (A : Finset G), A.card ≤ 5 →
      (3 ≤ A.card → ∀ t, ∃ v w, v ≠ w ∧ P A v w t) ∧
      (A.card = 5 → ∃ x z, P A x z (x+z)) ∧
      (0 ∈ A →
        (∃ h, ∀ t, t ≠ h → ∃ y, P A 0 y t) ∧
        (A.card = 5 → ∃ y z, y ≠ z ∧ ∀ t, P A 0 y t ∧ P A 0 z t) ∧
        (F A → A.card = 3 → ∀ y ∈ A, y ≠ 0 → P A 0 y y) ∧
        (∀ s, ∃ (u : G) (W : Finset G), W.card ≤ 3 ∧ (∀ t, t ∉ W → P A 0 u t) ∧
          ((A.card = 1 ∨ ¬ F A) → (A.card = 2 → s ≠ 0) → P A 0 u (s+u)))))

include path flat rule small in
theorem middle {A : Finset G} (hr : 6 ≤ A.card → R A) (ha : 3 ≤ A.card) (t : G) :
    ∃ v w, v ≠ w ∧ P A v w t := by
  by_cases hs : A.card ≤ 5
  · exact (small A hs).1 ha t
  obtain ⟨v,w,_,_,hv,hp,hn⟩ := get_middle path flat rule (hr (by omega)) ∅ ∅ t
    (by rw [card_empty]; omega) (by rw [card_empty]; omega) (by rw [card_empty]; omega)
  exact ⟨v,w,hv,hp⟩

include path flat rule small in
theorem linear_path {K : Finset G} (hf : F K) (hz : 0 ∈ K) (hr : 6 ≤ K.card → R K)
    {y t : G} (hy : y ∈ K) (hy0 : y ≠ 0) (ht : t ∈ K → y = t) :
    P K 0 y t := by
  have hc := flat_size flat hf hz
  have hh : K.card ≠ 1 := by
    intro he
    exact hy0 (card_le_one.mp he.le _ hy _ hz)
  have hp : P K 0 y y := by
    by_cases h : K.card = 3
    · exact ((small K (by omega)).2.2 hz).2.2.1 hf h y hy hy0
    simpa only [zero_add] using on_flat flat rule hf (hr (by omega)) hz hy hy0.symm
  by_cases h : t ∈ K
  · rwa [← ht h]
  refine path_avoid path hp ?_
  intro i hi j hj he
  exact h (he.symm ▸ flat_add flat hf hz hi hj)

include flat rule small in
theorem partners {A : Finset G} (hz : 0 ∈ A) (hr : 6 ≤ A.card → R A)
    (hf : A.card = 1 ∨ ¬ F A) (s : G) :
    ∃ (u : G) (W : Finset G), W.card ≤ 3 ∧ (∀ t, t ∉ W → P A 0 u t) ∧
      ((A.card = 2 → s ≠ 0) → P A 0 u (s+u)) := by
  by_cases hs : A.card ≤ 5
  · obtain ⟨u,W,hw,hp,hu⟩ := ((small A hs).2.2 hz).2.2.2 s
    exact ⟨u,W,hw,hp,hu hf⟩
  have hn := hf.resolve_left (by omega)
  obtain ⟨k, hk⟩ := off_flat flat rule hn (hr (by omega))
  obtain ⟨u, hu, hu0, hu1, hus, hu2⟩ := pick_four (A := A) (by omega) 0 (-s) s (s-k)
  have hp (t : G) (ht : t ∉ ({0,-u,k-u} : Finset G)) : P A 0 u t := by
    simp only [mem_insert, mem_singleton, not_or] at ht
    refine hk _ hz _ hu hu0.symm t (by simpa only [neg_zero] using ht.1) ht.2.1 ?_
    intro e
    apply ht.2.2
    rw [← e]
    abel
  refine ⟨u, {0,-u,k-u}, card_le_three, hp, fun _ => hp _ ?_⟩
  simp only [mem_insert, mem_singleton, not_or]
  refine ⟨fun e => hu1 (eq_neg_of_add_eq_zero_right e), ?_, ?_⟩
  · intro e
    rw [← dbl] at e
    exact hus (add_right_cancel e.symm)
  · intro e
    have he : s + (u+u) = k := by rw [← add_assoc, e]; abel
    rw [dbl] at he
    apply hu2
    rw [← he]
    abel

variable {J : Finset G → Finset G → Finset G → G → Prop}
    (join : ∀ B M C t, J B M C t ↔
      ∃ y v w u, P B 0 y (w+u) ∧ P M v w t ∧ P C 0 u (v+y))

include path in
omit [Module (ZMod 3) G] in
theorem orient {M : Finset G} {t v w : G} (hn : v ≠ w) (hm : P M v w t) (u : G) :
    ∃ i j, P M i j t ∧ j+u ≠ 0 ∧ i+j = v+w := by
  by_cases h : w+u ≠ 0
  · exact ⟨v,w,hm,h,rfl⟩
  have hw := not_ne_iff.mp h
  exact ⟨w,v,path_rev path hm,fun e => hn (add_right_cancel (e.trans hw.symm)),add_comm _ _⟩

include path flat rule small join in
theorem small_sides {B M C : Finset G} {t : G} (hb : 0 ∈ B) (hc : 0 ∈ C)
    (nb : B.card ≤ 4) (nc : C.card ≤ 4) (nm : 8 ≤ M.card) (rm : R M) :
    J B M C t := by
  obtain ⟨y,W,hw,hp,_⟩ := ((small B (by omega)).2.2 hb).2.2.2 0
  obtain ⟨u,V,hv,hq,_⟩ := ((small C (by omega)).2.2 hc).2.2.2 0
  let X := V.image (· - y)
  let Y := W.image (· - u)
  have nx : X.card ≤ V.card := card_image_le
  have ny : Y.card ≤ W.card := card_image_le
  obtain ⟨v,w,ex,ey,_,hm,_⟩ := get_middle path flat rule rm X Y t
    (by omega) (by omega) (by omega)
  refine (join _ _ _ _).mpr ⟨y,v,w,u,hp _ ?_,hm,hq _ ?_⟩
  · exact fun h => ey (mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩)
  · exact fun h => ex (mem_image.mpr ⟨_,h,add_sub_cancel_right _ _⟩)

include small join in
omit [Module (ZMod 3) G] in
theorem five_side {B M C : Finset G} {t v w : G} (hb : 0 ∈ B) (hc : 0 ∈ C)
    (nb : B.card = 5) (nc : C.card ≤ 5) (hm : P M v w t) : J B M C t := by
  obtain ⟨y,z,hyz,hp⟩ := ((small B nb.le).2.2 hb).2.1 nb
  obtain ⟨k,hk⟩ := ((small C nc).2.2 hc).1
  by_cases h : v+y = k
  · obtain ⟨u,hu⟩ := hk (v+z) (fun e => hyz (add_left_cancel (h.trans e.symm)))
    exact (join _ _ _ _).mpr ⟨z,v,w,u,(hp _).2,hm,hu⟩
  obtain ⟨u,hu⟩ := hk (v+y) h
  exact (join _ _ _ _).mpr ⟨y,v,w,u,(hp _).1,hm,hu⟩

include flat rule in
theorem off_choices {B : Finset G} (hb : 0 ∈ B) (nb : 6 ≤ B.card) (fb : ¬ F B)
    (rb : R B) :
    ∃ k, (B.card < 8 → k = 0) ∧ ∀ y ∈ B, y ≠ 0 → ∀ t,
      t ≠ 0 → y ≠ -t → y ≠ k-t → P B 0 y t := by
  by_cases hn : B.card < 8
  · refine ⟨0,fun _ => rfl,?_⟩
    intro y hy hy0 t ht h _
    exact off_small flat rule fb hb rb nb (by omega) hy hy0 ht (fun e => h (by rw [e,neg_neg]))
  obtain ⟨k,hk⟩ := off_flat flat rule fb rb
  refine ⟨k,fun h => (hn h).elim,?_⟩
  intro y hy hy0 t ht h h'
  refine hk _ hb _ hy hy0.symm _ (by simpa only [neg_zero] using ht)
    (fun e => h (by rw [e,neg_neg])) ?_
  intro e
  apply h'
  rw [← e]
  abel

-- In a nonaffine left slice each bridge excludes very few choices of the last vertex.
include path flat rule small join in
theorem loose_sides {B M C : Finset G} {t v w : G} (hb : 0 ∈ B) (hc : 0 ∈ C)
    (nb : 6 ≤ B.card) (fb : ¬ F B) (fc : C.card = 1 ∨ ¬ F C)
    (rb : R B) (rc : 6 ≤ C.card → R C) (hn : v ≠ w) (hm : P M v w t) :
    J B M C t := by
  obtain ⟨u,W,hw,hp,_⟩ := partners flat rule small hc rc fc 0
  obtain ⟨i,j,hij,hj,_⟩ := orient path hn hm u
  obtain ⟨k,hk,hb'⟩ := off_choices flat rule hb nb fb rb
  let V := W.image (· - i)
  have hv : V.card ≤ W.card := card_image_le
  have ht : ({0,-(j+u),k-(j+u)} : Finset G).card + V.card < B.card := by
    by_cases h : B.card < 8
    · rw [hk h,zero_sub,insert_eq_of_mem (mem_singleton_self _)]
      exact lt_of_le_of_lt (Nat.add_le_add_right card_le_two _) (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add_right card_le_three _) (by omega)
  obtain ⟨y,hy,hhy⟩ := outside (A := B) ({0,-(j+u),k-(j+u)} ∪ V)
    (lt_of_le_of_lt (card_union_le _ _) ht)
  simp only [mem_union,mem_insert,mem_singleton,not_or] at hhy
  refine (join _ _ _ _).mpr ⟨y,i,j,u,
    hb' y hy hhy.1.1 _ hj hhy.1.2.1 hhy.1.2.2,hij,hp _ ?_⟩
  exact fun e => hhy.2 (mem_image.mpr ⟨_,e,by abel⟩)

include path flat rule small join in
theorem loose_linear {B M C : Finset G} {t v w : G} (hb : 0 ∈ B) (hc : 0 ∈ C)
    (nb : 6 ≤ B.card) (nc : 3 ≤ C.card) (fb : ¬ F B) (fc : F C)
    (rb : R B) (rc : 6 ≤ C.card → R C) (hm : P M v w t) :
    J B M C t := by
  obtain ⟨u,hu,hu0,hu1⟩ := pick_two (A := C) (by omega) 0 (-w)
  obtain ⟨k,hk,hb'⟩ := off_choices flat rule hb nb fb rb
  let S : Finset G := {0,-(w+u),k-(w+u)}
  let W : Finset G := {-v,-(w+v),w+v,w+v-k}
  have hw : S.card + W.card < B.card := by
    dsimp only [S,W]
    by_cases h : B.card < 8
    · rw [hk h,zero_sub,sub_zero,insert_eq_of_mem (mem_singleton_self _),insert_eq_of_mem (mem_singleton_self _)]
      exact lt_of_le_of_lt (Nat.add_le_add card_le_two card_le_three) (by omega)
    exact lt_of_le_of_lt (Nat.add_le_add card_le_three card_le_four) (by omega)
  obtain ⟨y,hy,hhy⟩ := outside (A := B) (S ∪ W) (lt_of_le_of_lt (card_union_le _ _) hw)
  simp only [S,W,mem_union,mem_insert,mem_singleton,not_or] at hhy
  obtain ⟨⟨hy0,hy1,hy2⟩,hy3,hy4,hy5,hy6⟩ := hhy
  by_cases h : v+y ∈ C
  · refine (join _ _ _ _).mpr ⟨y,v,w,v+y,hb' _ hy hy0 _ ?_ ?_ ?_,hm,
      linear_path path flat rule small fc hc rc h
        (fun e => hy3 (eq_neg_of_add_eq_zero_right e)) (fun _ => rfl)⟩
    · rw [← add_assoc]
      exact fun e => hy4 (eq_neg_of_add_eq_zero_right e)
    · intro e
      have hh : y+y = -(w+v) := by
        calc
          y+y = -(w+(v+y))+y := congrArg (· + y) e
          _ = -(w+v) := by abel
      rw [dbl,neg_inj] at hh
      exact hy5 hh
    · intro e
      have hh : y+y = k-(w+v) := by
        calc
          y+y = k-(w+(v+y))+y := congrArg (· + y) e
          _ = k-(w+v) := by abel
      rw [dbl] at hh
      exact hy6 (by rw [show w+v-k = -(k-(w+v)) by abel,← hh,neg_neg])
  exact (join _ _ _ _).mpr ⟨y,v,w,u,hb' _ hy hy0 _
    (fun e => hu1 (eq_neg_of_add_eq_zero_right e)) hy1 hy2,hm,
    linear_path path flat rule small fc hc rc hu hu0 (fun e => (h e).elim)⟩

include path flat rule small join in
theorem linear_loose {B M C : Finset G} {t v w : G} (hb : 0 ∈ B) (hc : 0 ∈ C)
    (nb : 9 ≤ B.card) (fb : F B) (fc : C.card = 1 ∨ ¬ F C)
    (rb : 6 ≤ B.card → R B) (rc : 6 ≤ C.card → R C)
    (hn : v ≠ w) (hm : P M v w t) (hs : C.card = 2 → v+w ≠ 0) :
    J B M C t := by
  obtain ⟨u,W,hw,hp,hu⟩ := partners flat rule small hc rc fc (v+w)
  obtain ⟨i,j,hij,hj,he⟩ := orient path hn hm u
  by_cases h : j+u ∈ B
  · refine (join _ _ _ _).mpr ⟨j+u,i,j,u,
      linear_path path flat rule small fb hb rb h hj (fun _ => rfl),hij,?_⟩
    rw [← add_assoc,he]
    exact hu hs
  have hw' : (W.image (· - i)).card ≤ W.card := card_image_le
  have hi := card_insert_le 0 (W.image (· - i))
  obtain ⟨y,hy,hy'⟩ := outside (A := B) (insert 0 (W.image (· - i))) (by omega)
  simp only [mem_insert,not_or] at hy'
  refine (join _ _ _ _).mpr ⟨y,i,j,u,
    linear_path path flat rule small fb hb rb hy hy'.1 (fun e => (h e).elim),hij,hp _ ?_⟩
  exact fun e => hy'.2 (mem_image.mpr ⟨_,e,by abel⟩)

-- Record what is forced if the two outer paths cannot be joined to the middle one.
include path flat rule small join in
theorem rigid {B M C : Finset G} {t v w : G} (hb : 0 ∈ B) (hc : 0 ∈ C)
    (nb : 5 ≤ B.card) (bc : C.card ≤ B.card)
    (rb : 6 ≤ B.card → R B) (rc : 6 ≤ C.card → R C)
    (hn : v ≠ w) (hm : P M v w t)
    (hj : ¬ J B M C t) :
    F B ∧ 9 ≤ B.card ∧ ((F C ∧ 3 ≤ C.card) ∨ (C.card = 2)) := by
  by_cases h5 : B.card = 5
  · exact (hj (five_side small join hb hc h5 (by omega) hm)).elim
  have lb : 6 ≤ B.card := by omega
  have pc := card_pos.mpr (show C.Nonempty from ⟨0,hc⟩)
  have f : (F C ∧ 3 ≤ C.card) ∨ (C.card = 1 ∨ ¬ F C) := by
    by_cases h : F C
    · have hh := flat_size flat h hc
      by_cases h1 : C.card = 1
      · exact Or.inr (Or.inl h1)
      exact Or.inl ⟨h,by omega⟩
    exact Or.inr (Or.inr h)
  have fb : F B := by
    by_contra h
    apply hj
    rcases f with ⟨fc,nc⟩ | fc
    · exact loose_linear path flat rule small join hb hc lb nc h fc (rb lb) rc hm
    · exact loose_sides path flat rule small join hb hc lb h fc (rb lb) rc hn hm
  have ub : 9 ≤ B.card := by have := flat_size flat fb hb; omega
  refine ⟨fb,ub,?_⟩
  rcases f with h | fc
  · exact Or.inl h
  by_cases h : C.card = 2
  · exact Or.inr h
  exact (hj (linear_loose path flat rule small join hb hc ub fb fc rb rc hn hm
    (fun h2 => (h h2).elim))).elim

variable {L : Finset G → (G →ₗ[ZMod 3] ZMod 3) → G → Finset G}
    (slice : ∀ A f x y, y ∈ L A f x ↔ x+y ∈ A ∧ f y = 0)

include slice in
omit [DecidableEq G] in
theorem slice_neg (A : Finset G) (f : G →ₗ[ZMod 3] ZMod 3) (x : G) :
    L A (-f) x = L A f x := by
  ext y
  simp only [slice, LinearMap.neg_apply, neg_eq_zero]

include slice in
omit [DecidableEq G] in
theorem slice_zero {A : Finset G} {x : G} (hx : x ∈ A) (f : G →ₗ[ZMod 3] ZMod 3) :
    0 ∈ L A f x := by simp only [slice, add_zero, map_zero, hx, and_self]

include slice in
theorem actual (A : Finset G) (f : G →ₗ[ZMod 3] ZMod 3) (x : G) :
    (L A f x).image (x + ·) = A.filter (fun y => f y = f x) := by
  ext z
  rw [mem_image,mem_filter]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [slice] at hy
    exact ⟨hy.1,by rw [map_add,hy.2,add_zero]⟩
  rintro ⟨hz,he⟩
  refine ⟨z-x,(slice _ _ _ _).mpr ⟨by rwa [add_sub_cancel],?_⟩,add_sub_cancel _ _⟩
  rw [map_sub,he,sub_self]

include slice in
theorem slice_card (A : Finset G) (f : G →ₗ[ZMod 3] ZMod 3) (x : G) :
    (L A f x).card = (A.filter (fun y => f y = f x)).card := by
  rw [← actual slice, card_image_of_injective _ (add_right_injective _)]

include slice in
theorem cover (A : Finset G) (f : G →ₗ[ZMod 3] ZMod 3) {a : G} (fa : f a = 1) :
    (L A f (-a)).image (-a + ·) ∪ (L A f 0 ∪ (L A f a).image (a + ·)) = A := by
  rw [actual slice, actual slice]
  ext y
  rw [mem_union,mem_union,mem_filter,mem_filter,slice,map_neg,fa,zero_add]
  have := third (f y)
  tauto

include slice in
theorem sizes (A : Finset G) (f : G →ₗ[ZMod 3] ZMod 3) {a : G} (fa : f a = 1) :
    (L A f (-a)).card + ((L A f 0).card + (L A f a).card) = A.card := by
  have hh := congrArg Finset.card (cover slice A f fa)
  have hc : Disjoint (L A f 0) ((L A f a).image (a + ·)) := by
    rw [actual slice, disjoint_left]
    intro y hy hz
    rw [slice] at hy
    rw [mem_filter,fa] at hz
    exact zero_ne_one (hy.2.symm.trans hz.2)
  have hb : Disjoint ((L A f (-a)).image (-a + ·))
      (L A f 0 ∪ (L A f a).image (a + ·)) := by
    rw [actual slice, actual slice, disjoint_left]
    intro y hy hz
    rw [mem_filter,map_neg,fa] at hy
    rw [mem_union,slice,mem_filter,fa] at hz
    rcases hz with h | h
    · exact (by decide : (-1 : ZMod 3) ≠ 0) (hy.2.symm.trans h.2)
    · exact (by decide : (-1 : ZMod 3) ≠ 1) (hy.2.symm.trans h.2)
  rw [card_union_of_disjoint hb,card_union_of_disjoint hc,
    card_image_of_injective _ (add_right_injective _),
    card_image_of_injective _ (add_right_injective _)] at hh
  exact hh

include path join slice in
theorem assemble {A : Finset G} (f : G →ₗ[ZMod 3] ZMod 3) {a t : G}
    (fa : f a = 1) (ft : f t = 0)
    (hj : J (L A f (-a)) (L A f 0) (L A f a) t) : P A (-a) a t := by
  obtain ⟨y,v,w,u,hb,hm,hc⟩ := (join _ _ _ _).mp hj
  have hp := path_shift path hb (-a)
  have hq := path_rev path (path_shift path hc a)
  rw [add_zero,dbl,neg_neg,show a+(w+u) = w+(a+u) by abel] at hp
  rw [add_zero,dbl,show -a+(v+y) = -a+y+v by abel] at hq
  have hb' : ∀ i ∈ (L A f (-a)).image (-a + ·), f i = -1 := by
    rw [actual slice]
    intro i hi
    simpa only [map_neg,fa] using (mem_filter.mp hi).2
  have hc' : ∀ i ∈ (L A f a).image (a + ·), f i = 1 := by
    rw [actual slice]
    intro i hi
    exact (mem_filter.mp hi).2.trans fa
  have hm' : ∀ i ∈ L A f 0, f i = 0 := fun _ h => ((slice _ _ _ _).mp h).2
  have h := three_paths path f.toAddMonoidHom hb' hm' hc' ft hp hm hq
  rwa [cover slice A f fa] at h

variable (four : (∀ M : Finset G, 4 ≤ M.card → M.card ≤ 5 → ∀ t,
      ∃ v w, v ≠ w ∧ P M v w t ∧ v ≠ 0 ∧ w ≠ 0 ∧ v+w ≠ 0) ∧
    (∀ B C : Finset G, 0 ∈ B → 0 ∈ C → C.card ≤ B.card → B.card ≤ 4 →
      ∀ v w : G, v ≠ w → (B.card = 4 ∨ (v ≠ 0 ∧ w ≠ 0 ∧ v+w ≠ 0)) →
        (∃ y u, P B 0 y (w+u) ∧ P C 0 u (v+y)) ∨
        (∃ y u, P B 0 y (v+u) ∧ P C 0 u (w+y))))

include flat rule four in
theorem medium {M : Finset G} (t : G) (lo : 4 ≤ M.card) (hi : M.card ≤ 7)
    (rm : 6 ≤ M.card → R M) :
    ∃ v w, v ≠ w ∧ P M v w t ∧ v ≠ 0 ∧ w ≠ 0 ∧ v+w ≠ 0 := by
  by_cases h : M.card ≤ 5
  · exact four.1 M lo h t
  have hf : ¬ F M := by
    intro f
    obtain ⟨x,hx⟩ := pick (A := M) (by omega)
    have hz : 0 ∈ M.image (-x + ·) := mem_image.mpr ⟨x,hx,neg_add_cancel _⟩
    have hh := flat_size flat (flat_shift flat (-x) f) hz
    rw [card_image_of_injective _ (add_right_injective _)] at hh
    omega
  obtain ⟨k,hk⟩ := off_flat flat rule hf (rm (by omega))
  obtain ⟨v,hv,hv0,hvt⟩ := pick_two (A := M) (by omega) 0 (-t)
  have he : ({0,v,-v,-t,k-(t+v)} : Finset G).card ≤ 5 := card_le_five
  obtain ⟨w,hw,hn⟩ := outside (A := M) {0,v,-v,-t,k-(t+v)} (by omega)
  simp only [mem_insert,mem_singleton,not_or] at hn
  obtain ⟨hw0,hwv,hwn,hwt,hwk⟩ := hn
  refine ⟨v,w,Ne.symm hwv,hk _ hv _ hw (Ne.symm hwv) _ ?_ ?_ ?_,hv0,hw0,
    fun e => hwn (eq_neg_of_add_eq_zero_right e)⟩
  · exact fun e => hvt (by rw [e,neg_neg])
  · exact fun e => hwt (by rw [e,neg_neg])
  · intro e
    apply hwk
    rw [← e]
    abel

include path flat rule small join four in
theorem short_join {B M C : Finset G} {t v w : G} (hb : 0 ∈ B) (hc : 0 ∈ C)
    (nb : B.card ≤ 4) (nc : C.card ≤ B.card) (n : 10 ≤ B.card + (M.card + C.card))
    (rm : 6 ≤ M.card → R M) (hn : v ≠ w) (hm : P M v w t) : J B M C t := by
  by_cases hl : 8 ≤ M.card
  · exact small_sides path flat rule small join hb hc nb (by omega) hl (rm (by omega))
  obtain ⟨i,j,hij,hp,hc'⟩ : ∃ i j, i ≠ j ∧ P M i j t ∧
      (B.card = 4 ∨ (i ≠ 0 ∧ j ≠ 0 ∧ i+j ≠ 0)) := by
    by_cases h : B.card = 4
    · exact ⟨v,w,hn,hm,Or.inl h⟩
    obtain ⟨i,j,hij,hp,he⟩ := medium flat rule four t (by omega) (by omega) rm
    exact ⟨i,j,hij,hp,Or.inr he⟩
  rcases four.2 B C hb hc nc nb i j hij hc' with ⟨y,u,hy,hu⟩ | ⟨y,u,hy,hu⟩
  · exact (join _ _ _ _).mpr ⟨y,i,j,u,hy,hp,hu⟩
  · exact (join _ _ _ _).mpr ⟨y,j,i,u,hy,path_rev path hp,hu⟩

include path flat rule small join slice four in
theorem rigid0 {A : Finset G} {a t v w : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (na : 10 ≤ A.card) (hx : -a ∈ A) (hz : a ∈ A)
    (ih : ∀ D : Finset G, D.card < A.card → 6 ≤ D.card → R D)
    (ha : ¬ P A (-a) a t)
    (fa : f a = 1) (ft : f t = 0)
    (bc : (L A f a).card ≤ (L A f (-a)).card)
    (hn : v ≠ w) (hm : P (L A f 0) v w t) :
    F (L A f (-a)) ∧ 9 ≤ (L A f (-a)).card ∧
      ((F (L A f a) ∧ 3 ≤ (L A f a).card) ∨ ((L A f a).card = 2)) := by
  have hb := slice_zero slice hx f
  have hc := slice_zero slice hz f
  have pb := card_pos.mpr (show (L A f (-a)).Nonempty from ⟨0,hb⟩)
  have pc := card_pos.mpr (show (L A f a).Nonempty from ⟨0,hc⟩)
  have e := sizes slice A f fa
  have hj : ¬ J (L A f (-a)) (L A f 0) (L A f a) t :=
    fun h => ha (assemble path join slice f fa ft h)
  by_cases h5 : 5 ≤ (L A f (-a)).card
  · exact rigid path flat rule small join hb hc h5 bc
      (ih _ (by omega)) (ih _ (by omega)) hn hm hj
  exact (hj (short_join path flat rule small join four hb hc (by omega) bc
    (by omega) (ih _ (by omega)) hn hm)).elim

include path flat rule small join slice four in
theorem ordered_flat {A : Finset G} {a t : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (na : 10 ≤ A.card) (hx : -a ∈ A) (hz : a ∈ A)
    (ih : ∀ D : Finset G, D.card < A.card → 6 ≤ D.card → R D)
    (ha : ¬ P A (-a) a t)
    (fa : f a = 1) (ft : f t = 0)
    (bc : (L A f a).card ≤ (L A f (-a)).card)
    (mc : 3 ≤ (L A f 0).card) (cc : 3 ≤ (L A f a).card) :
    F (L A f (-a)) ∧ F (L A f a) := by
  have e := sizes slice A f fa
  obtain ⟨v,w,hn,hm⟩ := middle path flat rule small (ih _ (by omega)) mc t
  obtain ⟨fb,_,hc⟩ := rigid0 path flat rule small join slice four na hx hz ih ha fa ft bc hn hm
  exact ⟨fb,(hc.resolve_right (fun h => by omega)).1⟩

-- When every slice has at least three points both outer slices must be affine.
include path flat rule small join slice four in
theorem both_flat {A : Finset G} {a t : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (na : 10 ≤ A.card) (hx : -a ∈ A) (hz : a ∈ A)
    (ih : ∀ D : Finset G, D.card < A.card → 6 ≤ D.card → R D)
    (ha : ¬ P A (-a) a t)
    (fa : f a = 1) (ft : f t = 0) (bc : 3 ≤ (L A f (-a)).card)
    (mc : 3 ≤ (L A f 0).card) (cc : 3 ≤ (L A f a).card) :
    F (L A f (-a)) ∧ F (L A f a) := by
  rcases le_total (L A f a).card (L A f (-a)).card with h | h
  · exact ordered_flat path flat rule small join slice four na hx hz ih ha fa ft h mc cc
  have ha' : ¬ P A (- -a) (-a) t := by
    rw [neg_neg]
    exact fun hp => ha (path_rev path hp)
  have hr := ordered_flat path flat rule small join slice four (f := -f) na
    (by rwa [neg_neg]) hx ih ha' (by simp [fa]) (by simp [ft])
    (by rwa [neg_neg,slice_neg slice,slice_neg slice]) (by rwa [slice_neg slice])
    (by rwa [slice_neg slice])
  rw [neg_neg,slice_neg slice,slice_neg slice] at hr
  exact hr.symm

include flat slice in
omit [DecidableEq G] in
theorem level {K : Finset G} (hf : F K) (hz : 0 ∈ K) {x : G} (hx : x ∈ K)
    (g : G →ₗ[ZMod 3] ZMod 3) : L K g x = L K g 0 := by
  ext y
  rw [slice, slice,zero_add]
  refine and_congr_left (fun _ => ⟨?_,fun h => flat_add flat hf hz hx h⟩)
  intro h
  simpa only [add_sub_cancel_left] using flat_sub flat hf hz h hx

include flat slice in
theorem thirds {K : Finset G} (hf : F K) (hz : 0 ∈ K) (nk : 9 ≤ K.card)
    (g : G →ₗ[ZMod 3] ZMod 3) {x : G} (hx : x ∈ K) (gx : g x = 1) :
    3 ≤ (L K g 0).card := by
  have he := sizes slice K g gx
  rw [level flat slice hf hz (flat_neg flat hf hz hx),level flat slice hf hz hx] at he
  omega

-- If the new form is nonzero on the old large subspace, a third of it goes to each label.
include flat slice in
theorem many {A : Finset G} {a : G} (hx : -a ∈ A)
    {f : G →ₗ[ZMod 3] ZMod 3}
    (hf : F (L A f (-a))) (nk : 9 ≤ (L A f (-a)).card)
    (g : G →ₗ[ZMod 3] ZMod 3) (ga : g a = 1)
    (active : ∃ x ∈ L A f (-a), g x ≠ 0) (r : G) : 3 ≤ (L A g r).card := by
  let K := L A f (-a)
  have hz : 0 ∈ K := slice_zero slice hx f
  obtain ⟨x,hxk,gx⟩ : ∃ x ∈ K, g x = 1 := by
    obtain ⟨x,hxk,gx⟩ := active
    rcases third (g x) with h | h | h
    · exact ⟨-x,flat_neg flat hf hz hxk,by rw [map_neg,h,neg_neg]⟩
    · exact (gx h).elim
    · exact ⟨x,hxk,h⟩
  let b := (g r + 1) • x
  have hb : b ∈ K := by
    dsimp only [b]
    rcases third (g r + 1) with e | e | e
    · rw [e,neg_one_smul]
      exact flat_neg flat hf hz hxk
    · rwa [e,zero_smul]
    · rwa [e,one_smul]
  have gb : g b = g r + 1 := by simp only [b,map_smul,gx,smul_eq_mul,mul_one]
  rw [slice_card slice]
  refine (thirds flat slice hf hz nk g hxk gx).trans
    (card_le_card_of_injOn ((-a+b) + ·) ?_ (add_right_injective _).injOn)
  intro i hi
  obtain ⟨hi',gi⟩ := (slice K g 0 i).mp hi
  rw [zero_add] at hi'
  refine mem_filter.mpr ⟨?_,?_⟩
  · change -a+b+i ∈ A
    rw [add_assoc]
    exact ((slice _ _ _ _).mp (flat_add flat hf hz hb hi')).1
  · rw [map_add,map_add,map_neg,ga,gb,gi]
    abel

omit [DecidableEq G] in
theorem normal_form {x : G} {S : Submodule (ZMod 3) G} (hx : x ∉ S) :
    ∃ g : G →ₗ[ZMod 3] ZMod 3, g x = 1 ∧ ∀ z ∈ S, g z = 0 := by
  obtain ⟨g,hg,h⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  have hz : ∀ z ∈ S, g z = 0 := by
    intro z hzs
    have hu : g z ∈ S.map g := ⟨z,hzs,rfl⟩
    rwa [h,Submodule.mem_bot] at hu
  rcases third (g x) with he | he | he
  · exact ⟨-g,by rw [LinearMap.neg_apply,he,neg_neg],
      fun z hzs => by rw [LinearMap.neg_apply,hz z hzs,neg_zero]⟩
  · exact (hg he).elim
  exact ⟨g,he,hz⟩

theorem form_line {x t : G} (hx : x ∉ ({0,t,-t} : Finset G)) :
    ∃ g : G →ₗ[ZMod 3] ZMod 3, g x = 1 ∧ g t = 0 := by
  have hn : x ∉ Submodule.span (ZMod 3) ({t} : Set G) := by
    intro h
    obtain ⟨i,rfl⟩ := Submodule.mem_span_singleton.mp h
    apply hx
    rcases third i with rfl | rfl | rfl <;> simp
  obtain ⟨g,hg,he⟩ := normal_form hn
  exact ⟨g,hg,he t (Submodule.subset_span (by simp))⟩

theorem move_form {a t x : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (fa : f a = 1) (ft : f t = 0) (fx : f x = 0)
    (hx : x ∉ ({0,t,-t} : Finset G)) :
    ∃ d : G →ₗ[ZMod 3] ZMod 3, d a = 0 ∧ d t = 0 ∧ d x = 1 := by
  obtain ⟨g,gx,gt⟩ := form_line hx
  refine ⟨g - (g a) • f,?_⟩
  simp [fa,ft,fx,gx,gt]

theorem two_forms {a t x k : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (fa : f a = 1) (ft : f t = 0) (fx : f x = 0) (fk : f k = 0)
    (hx : x ∉ ({0,t,-t} : Finset G)) (hk : k ∉ ({0,t,-t} : Finset G)) :
    ∃ d : G →ₗ[ZMod 3] ZMod 3, d a = 0 ∧ d t = 0 ∧ d x = 1 ∧ d k ≠ 0 := by
  obtain ⟨d,da,dt,dx⟩ := move_form fa ft fx hx
  by_cases h : d k = 0
  · obtain ⟨e,ea,et,ek⟩ := move_form fa ft fk hk
    refine ⟨e + (1 - e x) • d,?_⟩
    simp [da,dt,dx,h,ea,et,ek]
  exact ⟨d,da,dt,dx,h⟩

include flat slice in
omit [DecidableEq G] in
theorem reflect {A : Finset G} {x y : G} {g : G →ₗ[ZMod 3] ZMod 3}
    (hx : x ∈ A) (hf : F (L A g x)) (hy : y ∈ A) (he : g y = g x) :
    -(x+y) ∈ A := by
  have hz := slice_zero slice hx g
  have hu : y-x ∈ L A g x := (slice _ _ _ _).mpr
    ⟨by rwa [add_sub_cancel],by rw [map_sub,he,sub_self]⟩
  have hv := ((slice _ _ _ _).mp (flat_neg flat hf hz hu)).1
  rwa [show x + -(y-x) = x+x + -y by abel,dbl,← neg_add] at hv

-- Reflect first at a and then at -a, changing the sign of the perturbation between them.
-- This forces the opposite slice to contain every old direction outside the line of t.
include flat slice in
theorem spread {A : Finset G} {a t : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (hx : -a ∈ A) (hz : a ∈ A) (fa : f a = 1) (ft : f t = 0)
    (hf : F (L A f (-a))) (nk : 9 ≤ (L A f (-a)).card)
    (allg : ∀ g : G →ₗ[ZMod 3] ZMod 3, g a = 1 → g t = 0 →
      (∃ i ∈ L A f (-a), g i ≠ 0) → F (L A g (-a)) ∧ F (L A g a)) :
    (∀ x ∈ L A f (-a), x ∉ ({0,t,-t} : Finset G) → x ∈ L A f a) ∧
    (∀ x, x ∉ ({0,t,-t} : Finset G) → (x ∈ L A f (-a) ↔ x ∈ L A f 0)) := by
  let D : Finset G := {0,t,-t}
  have zb := slice_zero slice hx f
  have inv (x : G) (h : x ∉ D) : -x ∉ D := by
    simp only [D,mem_insert,mem_singleton,not_or] at h ⊢
    exact ⟨neg_ne_zero.mpr h.1,fun e => h.2.2 (by rw [← e,neg_neg]),fun e => h.2.1 (neg_inj.mp e)⟩
  have left (x : G) (hk : x ∈ L A f (-a)) (hn : x ∉ D) :
      -x ∈ A ∧ x ∈ L A f a := by
    obtain ⟨hxa,fx⟩ := (slice _ _ _ _).mp hk
    obtain ⟨d,da,dt,dx⟩ := move_form fa ft fx hn
    have hu := (allg (f-d) (by simp [fa,da]) (by simp [ft,dt])
      ⟨x,hk,by simp [fx,dx]⟩).2
    have hm := reflect flat slice hz hu hxa (by
      simp only [map_add,map_neg,LinearMap.sub_apply,fa,da,fx,dx]
      decide)
    rw [add_neg_cancel_left] at hm
    have hv := (allg (f+d) (by simp [fa,da]) (by simp [ft,dt])
      ⟨x,hk,by simp [fx,dx]⟩).1
    have hc := reflect flat slice hx hv hm (by simp [fa,da,fx,dx])
    rw [show -(-a + -x) = a+x by abel] at hc
    exact ⟨hm,(slice _ _ _ _).mpr ⟨hc,fx⟩⟩
  refine ⟨fun x hk hn => (left x hk hn).2,?_⟩
  intro x hn
  constructor
  · intro hk
    have hh := (left (-x) (flat_neg flat hf zb hk) (inv x hn)).1
    rw [neg_neg] at hh
    exact (slice _ _ _ _).mpr ⟨by rwa [zero_add],((slice _ _ _ _).mp hk).2⟩
  intro hm
  obtain ⟨hm',fx⟩ := (slice _ _ _ _).mp hm
  rw [zero_add] at hm'
  have nd : D.card ≤ 3 := card_le_three
  obtain ⟨k,hk,hkn⟩ := outside (A := L A f (-a)) D (by omega)
  have fk := ((slice _ _ _ _).mp hk).2
  obtain ⟨d,da,dt,dx,dk⟩ := two_forms fa ft fx fk hn hkn
  have hu := (allg (f+d) (by simp [fa,da]) (by simp [ft,dt])
    ⟨k,hk,by simpa only [LinearMap.add_apply,fk,zero_add] using dk⟩).2
  have h := reflect flat slice hz hu hm' (by simp [fa,da,fx,dx])
  have hk' : -x ∈ L A f (-a) := (slice _ _ _ _).mpr
    ⟨by rwa [neg_add] at h,by rw [map_neg,fx,neg_zero]⟩
  simpa only [neg_neg] using flat_neg flat hf zb hk'

omit [AddCommGroup G] [Module (ZMod 3) G] in
theorem difference_bound {K X D : Finset G}
    (h : ∀ i ∈ K, i ∉ D → i ∈ X) : K.card ≤ X.card + D.card := by
  refine (card_le_card ?_).trans (card_union_le X D)
  intro i hi
  by_cases hd : i ∈ D
  · exact mem_union_right _ hd
  exact mem_union_left _ (h i hi hd)

-- A flat of size at least nine is determined by all but three of its points.
include flat in
omit [Module (ZMod 3) G] in
theorem fill {K X D : Finset G} (hf : F K) (hx : F X) (nk : 9 ≤ K.card)
    (nd : D.card ≤ 3) (h : ∀ i ∈ K, i ∉ D → i ∈ X) : K ⊆ X := by
  intro x hxx
  have hb : (D.image (fun z => -(x+z))).card ≤ D.card := card_image_le
  have hu := card_union_le D (D.image (fun z => -(x+z)))
  obtain ⟨i,hi,hi'⟩ := outside (A := K) (D ∪ D.image (fun z => -(x+z))) (by omega)
  rw [mem_union,not_or] at hi'
  have hn : -(x+i) ∉ D := by
    intro he
    exact hi'.2 (mem_image.mpr ⟨_,he,by abel⟩)
  have he := (flat _).mp hx i (h i hi hi'.1) _ (h _ ((flat _).mp hf _ hxx _ hi) hn)
  rwa [show -(i + -(x+i)) = x by abel] at he

include flat in
omit [Module (ZMod 3) G] in
theorem fill_eq {K X D : Finset G} (hf : F K) (hx : F X) (nk : 9 ≤ K.card)
    (nd : D.card ≤ 3) (h : ∀ i, i ∉ D → (i ∈ K ↔ i ∈ X)) : X = K := by
  have hs := fill flat hf hx nk nd (fun i hi hn => (h i hn).mp hi)
  exact Subset.antisymm (fill flat hx hf (nk.trans (card_le_card hs)) nd
    (fun i hi hn => (h i hn).mpr hi)) hs

include flat slice in
omit [DecidableEq G] in
theorem union_flat {K X : Finset G} {a : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (hf : F K) (fa : f a = 1)
    (hb : L X f (-a) = K) (hm : L X f 0 = K) (hc : L X f a = K) : F X := by
  have he (x : G) : x ∈ X ↔ x - f x • a ∈ K := by
    rcases third (f x) with h | h | h
    · rw [← hb,slice,h,neg_one_smul,add_sub_cancel, map_sub,map_neg,h,fa,sub_self,eq_self,and_true]
    · rw [← hm,slice,h,zero_smul,sub_zero,zero_add,h,eq_self,and_true]
    · rw [← hc,slice,h,one_smul,add_sub_cancel,map_sub,h,fa,sub_self,eq_self,and_true]
  refine (flat _).mpr ?_
  intro x hx y hy
  rw [he,map_neg,map_add,neg_smul,add_smul]
  rw [show -(x+y) - -(f x • a + f y • a) = -((x - f x • a)+(y - f y • a)) by abel]
  exact (flat _).mp hf _ ((he x).mp hx) _ ((he y).mp hy)

include slice in
theorem slice_insert_out {X : Finset G} {x t : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (h : f t ≠ f x) : L (insert t X) f x = L X f x := by
  ext y
  rw [slice,slice,mem_insert]
  refine and_congr_left (fun hy => or_iff_right ?_)
  intro e
  apply h
  rw [← e,map_add,hy,add_zero]

include slice in
theorem slice_insert_in {X : Finset G} {t : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (h : f t = 0) : L (insert t X) f 0 = insert t (L X f 0) := by
  ext y
  rw [slice,mem_insert,mem_insert,slice,zero_add]
  by_cases he : y = t
  · simp [he,h]
  simp [he]

-- Take opposite middle endpoints off the exceptional line and match both bridges exactly.
include path flat rule small join in
theorem same_sides {K M : Finset G} {t : G} (hf : F K) (hz : 0 ∈ K) (nk : 9 ≤ K.card)
    (rk : 6 ≤ K.card → R K) (rm : 6 ≤ M.card → R M)
    (eq : ∀ i, i ∉ ({0,t,-t} : Finset G) → (i ∈ K ↔ i ∈ M))
    (hf' : F M → t = 0) (hh : t ∈ M ∨ ¬ F (insert t M)) : J K M K t := by
  let D : Finset G := {0,t,-t}
  have nd : D.card ≤ 3 := card_le_three
  have nm := difference_bound (K := K) (X := M) (D := D) (fun i hi hn => (eq i hn).mp hi)
  obtain ⟨v,hv,hn⟩ := outside (A := K) D (by omega)
  have he := (eq v hn).mp hv
  simp only [D,mem_insert,mem_singleton,not_or] at hn
  obtain ⟨v0,vt,vt'⟩ := hn
  have hv' := flat_neg flat hf hz hv
  have hn' : -v ∉ D := by
    simp only [D,mem_insert,mem_singleton,not_or]
    exact ⟨neg_ne_zero.mpr v0,fun e => vt' (by rw [← e,neg_neg]),fun e => vt (neg_inj.mp e)⟩
  have hn'' : v ≠ -v := by
    intro e
    have h : v+v = 0 := (congrArg (v+·) e).trans (add_neg_cancel _)
    rw [dbl,neg_eq_zero] at h
    exact v0 h
  have hp : P M v (-v) t := by
    refine (rule _).mp (rm (by omega)) _ he _ ((eq _ hn').mp hv') hn'' t
      (fun e => vt' (by rw [e,neg_neg])) (by simpa only [neg_neg] using (Ne.symm vt))
      (fun h => by rw [hf' h,add_neg_cancel]) ?_
    simpa only [add_assoc,add_neg_cancel,add_zero] using hh
  obtain ⟨u,hu,hu0,huv⟩ := pick_two (A := K) (by omega) 0 v
  have hky := flat_add flat hf hz hv' hu
  have hy : -v+u ≠ 0 := by
    intro e
    exact huv (by simpa only [neg_neg] using eq_neg_of_add_eq_zero_right e)
  refine (join _ _ _ _).mpr ⟨-v+u,v,-v,u,
    linear_path path flat rule small hf hz rk hky hy (fun _ => rfl),hp,
    linear_path path flat rule small hf hz rk hu hu0 ?_⟩
  intro _
  abel

include path flat rule small join slice in
theorem aligned {A : Finset G} {a t : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (hx : -a ∈ A) (fa : f a = 1) (ft : f t = 0)
    (ih : ∀ D : Finset G, D.card < A.card → 6 ≤ D.card → R D)
    (fa' : F A → t = 0) (holeA : t ∈ A ∨ ¬ F (insert t A))
    (hf : F (L A f (-a))) (nk : 9 ≤ (L A f (-a)).card)
    (eqc : L A f a = L A f (-a))
    (eqm : ∀ i, i ∉ ({0,t,-t} : Finset G) → (i ∈ L A f (-a) ↔ i ∈ L A f 0)) :
    P A (-a) a t := by
  have hz := slice_zero slice hx f
  have he := sizes slice A f fa
  rw [eqc] at he
  have nd : ({0,t,-t} : Finset G).card ≤ 3 := card_le_three
  refine assemble path join slice f fa ft ?_
  rw [eqc]
  apply same_sides path flat rule small join hf hz nk
    (ih _ (by omega)) (ih _ (by omega)) eqm
  · intro hm
    have heq := fill_eq flat hf hm nk nd eqm
    exact fa' (union_flat flat slice hf fa rfl heq eqc)
  rcases holeA with h | h
  · exact Or.inl ((slice _ _ _ _).mpr ⟨by rwa [zero_add],ft⟩)
  right
  intro hm
  have heq : insert t (L A f 0) = L A f (-a) := by
    refine fill_eq flat hf hm nk nd ?_
    intro i hi
    have hn : i ≠ t := fun e => hi (by simp [e])
    rw [mem_insert,or_iff_right hn]
    exact eqm i hi
  apply h
  refine union_flat flat slice hf fa ?_ ?_ ?_
  · rw [slice_insert_out slice (by rw [ft,map_neg,fa]; decide)]
  · rw [slice_insert_in slice ft,heq]
  · rw [slice_insert_out slice (by rw [ft,fa]; decide),eqc]

include path flat rule small join slice four in
theorem ordered_path {A : Finset G} {a t v w : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (na : 10 ≤ A.card) (hx : -a ∈ A) (hz : a ∈ A)
    (ih : ∀ D : Finset G, D.card < A.card → 6 ≤ D.card → R D)
    (fa' : F A → t = 0) (holeA : t ∈ A ∨ ¬ F (insert t A))
    (fa : f a = 1) (ft : f t = 0)
    (bc : (L A f a).card ≤ (L A f (-a)).card)
    (hn : v ≠ w) (hm : P (L A f 0) v w t) :
    P A (-a) a t := by
  by_contra ha
  obtain ⟨hf,nk,other⟩ := rigid0 path flat rule small join slice four na hx hz ih ha fa ft bc hn hm
  have allg : ∀ g : G →ₗ[ZMod 3] ZMod 3, g a = 1 → g t = 0 →
      (∃ i ∈ L A f (-a), g i ≠ 0) → F (L A g (-a)) ∧ F (L A g a) := by
    intro g ga gt active
    have hh := many flat slice hx hf nk g ga active
    exact both_flat path flat rule small join slice four na hx hz ih ha ga gt (hh _) (hh _) (hh _)
  obtain ⟨hc,eqm⟩ := spread flat slice hx hz fa ft hf nk allg
  have hd : ({0,t,-t} : Finset G).card ≤ 3 := card_le_three
  have h := difference_bound hc
  have fc := (other.resolve_right (fun e => by omega)).1
  have eqc := eq_of_subset_of_card_le (fill flat hf fc nk hd hc) bc
  exact ha (aligned path flat rule small join slice hx fa ft ih fa' holeA hf nk eqc.symm eqm)

include path flat rule small join slice four in
theorem usable {A : Finset G} {a t v w : G} {f : G →ₗ[ZMod 3] ZMod 3}
    (na : 10 ≤ A.card) (hx : -a ∈ A) (hz : a ∈ A)
    (ih : ∀ D : Finset G, D.card < A.card → 6 ≤ D.card → R D)
    (fa' : F A → t = 0) (holeA : t ∈ A ∨ ¬ F (insert t A))
    (fa : f a = 1) (ft : f t = 0)
    (hn : v ≠ w) (hm : P (L A f 0) v w t) :
    P A (-a) a t := by
  rcases le_total (L A f a).card (L A f (-a)).card with bc | bc
  · exact ordered_path path flat rule small join slice four na hx hz ih fa' holeA fa ft bc hn hm
  have hp := ordered_path path flat rule small join slice four (f := -f) na
    (by rwa [neg_neg]) hx ih fa' holeA (by simp [fa]) (by simp [ft])
    (by rwa [neg_neg,slice_neg slice,slice_neg slice]) hn (by rwa [slice_neg slice])
  rw [neg_neg] at hp
  exact path_rev path hp

theorem projected_pair {A : Finset G} {a t : G}
    (wide : ∀ p q r : G, ∃ i ∈ A, i ∉ Submodule.span (ZMod 3) ({p,q,r} : Set G))
    (ha : a ∉ ({0,t,-t} : Finset G)) :
    ∃ (f : G →ₗ[ZMod 3] ZMod 3) (v w : G), f a = 1 ∧ f t = 0 ∧ v ∈ A ∧ w ∈ A ∧
      f v = 0 ∧ f w = 0 ∧ v ≠ w ∧ v+w ≠ t ∧ v+w ≠ 0 := by
  obtain ⟨e,ea,et⟩ := form_line ha
  obtain ⟨v,hv,nv⟩ := wide a t t
  obtain ⟨d,dv,h⟩ := normal_form nv
  have da := h a (Submodule.subset_span (by simp))
  have dt := h t (Submodule.subset_span (by simp))
  let g := e - e v • d
  have ga : g a = 1 := by simp [g,ea,da]
  have gt : g t = 0 := by simp [g,et,dt]
  have gv : g v = 0 := by simp [g,dv]
  obtain ⟨w,hw,nw⟩ := wide a t v
  obtain ⟨j,jw,hj⟩ := normal_form nw
  have ja := hj a (Submodule.subset_span (by simp))
  have jt := hj t (Submodule.subset_span (by simp))
  have jv := hj v (Submodule.subset_span (by simp))
  refine ⟨g - g w • j,v,w,by simp [ga,ja],by simp [gt,jt],hv,hw,by simp [gv,jv],
    by simp [jw],?_,?_,?_⟩
  · intro h
    exact zero_ne_one (jv.symm.trans ((congrArg j h).trans jw))
  · intro h
    have := congrArg j h
    simp [jv,jw,jt] at this
  · intro h
    have := congrArg j h
    simp [jv,jw] at this

include path in
omit [Module (ZMod 3) G] in
theorem pair_path {A : Finset G} {v w t : G} (hv : v ∈ A) (hw : w ∈ A) (hn : v ≠ w)
    (ht : v+w ≠ t) (n : A.card ≤ 2) : P A v w t := by
  have h : ({v,w} : Finset G) = A := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
    · simpa [hn] using n
  exact (path _ _ _ _).mpr ⟨[v,w],by simp [hn],by simpa using h,rfl,rfl,
    by simp,by simpa using ht.symm⟩

-- If three forms all miss a suitable pair, each middle slice has at most two points.
-- Outside their union there are at most six more points, two translates of the line of t.
theorem enough_middle {A : Finset G} {a t : G} (na : 13 ≤ A.card)
    (ha : a ∉ ({0,t,-t} : Finset G)) :
    ∃ (f : G →ₗ[ZMod 3] ZMod 3) (v w : G), f a = 1 ∧ f t = 0 ∧ v ∈ A ∧ w ∈ A ∧
      f v = 0 ∧ f w = 0 ∧ v ≠ w ∧ v+w ≠ t := by
  by_contra miss
  let D : Finset G := {0,t,-t}
  let W : Finset G := {a,a+t,a+ -t,-a,-a+t,-a+ -t}
  have nd : D.card ≤ 3 := card_le_three
  have nw : W.card ≤ 6 := card_le_six
  have nh := card_union_le D W
  obtain ⟨r,hr,hr'⟩ := outside (A := A) (D ∪ W) (by omega)
  have ex (y : G) (hy : y ∉ D ∪ W) : y ∉ Submodule.span (ZMod 3) ({a,t} : Set G) := by
    intro e
    apply hy
    obtain ⟨i,z,hz,rfl⟩ := Submodule.mem_span_insert.mp e
    obtain ⟨j,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rcases third i with rfl | rfl | rfl <;> rcases third j with rfl | rfl | rfl <;>
      simp [D,W]
  obtain ⟨d,dr,h⟩ := normal_form (ex r hr')
  have da := h a (Submodule.subset_span (by simp))
  have dt := h t (Submodule.subset_span (by simp))
  obtain ⟨e,ea,et⟩ := form_line ha
  have step (x : G) (hx : x ∈ A) (h0 : d x = 0) : x ∈ D ∪ W := by
    by_contra hn
    obtain ⟨j,jx,hj⟩ := normal_form (ex x hn)
    have ja := hj a (Submodule.subset_span (by simp))
    have jt := hj t (Submodule.subset_span (by simp))
    let g := e - e x • j
    have ga : g a = 1 := by simp [g,ea,ja]
    have gt : g t = 0 := by simp [g,et,jt]
    have gx : g x = 0 := by simp [g,jx]
    apply miss
    refine ⟨g - g r • d,x,r,by simp [ga,da],by simp [gt,dt],hx,hr,
      by simp [gx,h0],by simp [dr],?_,?_⟩
    · exact fun E => zero_ne_one (h0.symm.trans ((congrArg d E).trans dr))
    · intro E
      have := congrArg d E
      simp [h0,dr,dt] at this
  let M := fun (f : G →ₗ[ZMod 3] ZMod 3) => A.filter (fun x => f x = 0)
  have tiny (f : G →ₗ[ZMod 3] ZMod 3) (fa : f a = 1) (ft : f t = 0) :
      (M f).card ≤ 2 := by
    by_contra! hbig
    obtain ⟨x,hx⟩ := pick (A := M f) (by omega)
    obtain ⟨y,hy,hy',hy''⟩ := pick_two hbig x (t-x)
    obtain ⟨xA,fx⟩ := mem_filter.mp hx
    obtain ⟨yA,fy⟩ := mem_filter.mp hy
    exact miss ⟨f,x,y,fa,ft,xA,yA,fx,fy,hy'.symm,fun E => hy'' (by rw [← E]; abel)⟩
  have he := tiny e ea et
  have hp := tiny (e+d) (by simp [ea,da]) (by simp [et,dt])
  have hm := tiny (e-d) (by simp [ea,da]) (by simp [et,dt])
  have hs : A ⊆ W ∪ (M e ∪ (M (e+d) ∪ M (e-d))) := by
    intro x hx
    by_cases hw : x ∈ W
    · exact mem_union_left _ hw
    refine mem_union_right _ ?_
    suffices h : e x = 0 ∨ e x + d x = 0 ∨ e x - d x = 0 by
      simpa only [M,mem_union,mem_filter,hx,true_and,LinearMap.add_apply,LinearMap.sub_apply] using h
    rcases third (d x) with h | h | h
    · rcases third (e x) with hi | hi | hi <;> simp only [hi,h] <;> decide
    · have h' := (mem_union.mp (step x hx h)).resolve_right hw
      simp only [D,mem_insert,mem_singleton] at h'
      left
      rcases h' with rfl | rfl | rfl <;> simp [et]
    · rcases third (e x) with hi | hi | hi <;> simp only [hi,h] <;> decide
  have h1 := card_le_card hs
  have h2 := card_union_le W (M e ∪ (M (e+d) ∪ M (e-d)))
  have h3 := card_union_le (M e) (M (e+d) ∪ M (e-d))
  have h4 := card_union_le (M (e+d)) (M (e-d))
  omega

include path flat rule small join slice four in
theorem normalized {A : Finset G} {a t : G}
    (na : 10 ≤ A.card) (hx : -a ∈ A) (hz : a ∈ A)
    (ih : ∀ D : Finset G, D.card < A.card → 6 ≤ D.card → R D)
    (fa' : F A → t = 0) (holeA : t ∈ A ∨ ¬ F (insert t A))
    (wide : A.card ≤ 12 → ∀ p q r : G, ∃ i ∈ A, i ∉ Submodule.span (ZMod 3) ({p,q,r} : Set G))
    (ha : a ∉ ({0,t,-t} : Finset G)) : P A (-a) a t := by
  obtain ⟨f,v,w,fa,ft,hv,hw,fv,fw,hn,ht⟩ :
      ∃ (f : G →ₗ[ZMod 3] ZMod 3) (v w : G), f a = 1 ∧ f t = 0 ∧ v ∈ A ∧ w ∈ A ∧
        f v = 0 ∧ f w = 0 ∧ v ≠ w ∧ v+w ≠ t := by
    by_cases h : A.card ≤ 12
    · obtain ⟨f,v,w,fa,ft,hv,hw,fv,fw,hn,ht,_⟩ := projected_pair (wide h) ha
      exact ⟨f,v,w,fa,ft,hv,hw,fv,fw,hn,ht⟩
    exact enough_middle (by omega) ha
  by_cases n : (L A f 0).card ≤ 2
  · have hm := pair_path path (A := L A f 0)
      ((slice _ _ _ _).mpr ⟨by rwa [zero_add],fv⟩)
      ((slice _ _ _ _).mpr ⟨by rwa [zero_add],fw⟩) hn ht n
    exact usable path flat rule small join slice four na hx hz ih fa' holeA fa ft hn hm
  have he := sizes slice A f fa
  have pb := card_pos.mpr (show (L A f a).Nonempty from ⟨0,slice_zero slice hz f⟩)
  obtain ⟨i,j,hij,hm⟩ := middle path flat rule small (ih (L A f 0) (by omega)) (by omega) t
  exact usable path flat rule small join slice four na hx hz ih fa' holeA fa ft hij hm

-- Translate x,z to -a,a and the omitted color to t minus x+z.
include path flat rule small join slice four in
theorem grow {A : Finset G} (na : 10 ≤ A.card)
    (wide : A.card ≤ 12 → ∀ b p q r : G, ∃ i ∈ A, b+i ∉ Submodule.span (ZMod 3) ({p,q,r} : Set G))
    (ih : ∀ D : Finset G, D.card < A.card → 6 ≤ D.card → R D) : R A := by
  refine (rule _).mpr ?_
  intro x hx z hz hxz t tx tz ha hh
  let b := x+z
  let B := A.image (b + ·)
  let a := x-z
  let u := b+b+t
  have nb : B.card = A.card := card_image_of_injective _ (add_right_injective b)
  have ex : b+x = -a := by
    dsimp only [b,a]
    rw [show x+z+x = x+x+z by abel,dbl]
    abel
  have ez : b+z = a := by
    dsimp only [b,a]
    rw [add_assoc,dbl,sub_eq_add_neg]
  have hx' : -a ∈ B := ex ▸ mem_image_of_mem (b + ·) hx
  have hz' : a ∈ B := ez ▸ mem_image_of_mem (b + ·) hz
  have ih' : ∀ D : Finset G, D.card < B.card → 6 ≤ D.card → R D := by rwa [nb]
  have f' : F B → u = 0 := by
    intro h
    have hu := flat_shift flat (-b) h
    dsimp only [B] at hu
    rw [cancel_image] at hu
    change b+b+t = 0
    rw [ha hu]
    exact triple b
  have h' : u ∈ B ∨ ¬ F (insert u B) := by
    have he : b+(t+x+z) = u := by dsimp only [u,b]; abel
    rcases hh with h | h
    · exact Or.inl (mem_image.mpr ⟨_,h,he⟩)
    right
    intro hf
    apply h
    have hg := flat_shift flat (-b) hf
    dsimp only [B] at hg
    rw [image_insert,cancel_image,← he,neg_add_cancel_left] at hg
    exact hg
  have w' : B.card ≤ 12 → ∀ p q r : G, ∃ i ∈ B, i ∉ Submodule.span (ZMod 3) ({p,q,r} : Set G) := by
    intro h12 p q r
    obtain ⟨i,hi,h⟩ := wide (by omega) b p q r
    exact ⟨_,mem_image_of_mem (b + ·) hi,h⟩
  have line : a ∉ ({0,u,-u} : Finset G) := by
    simp only [mem_insert,mem_singleton,not_or]
    refine ⟨sub_ne_zero.mpr hxz,?_,?_⟩
    · intro e
      have hh := ez.trans e
      dsimp only [u] at hh
      rw [add_assoc b b t] at hh
      have h := add_left_cancel hh
      apply tx
      calc
        t = -b+z := by rw [h,neg_add_cancel_left]
        _ = -x := by dsimp only [b]; abel
    · intro e
      have hh := ex
      rw [e,neg_neg] at hh
      change b+x = b+b+t at hh
      rw [add_assoc b b t] at hh
      have h := add_left_cancel hh
      apply tz
      calc
        t = -b+x := by rw [h,neg_add_cancel_left]
        _ = -z := by dsimp only [b]; abel
  have hp := normalized path flat rule small join slice four (by omega) hx' hz' ih' f' h' w' line
  rw [← ex,← ez] at hp
  have hq := path_shift path hp (-b)
  dsimp only [B,u] at hq
  rw [cancel_image,neg_add_cancel_left,neg_add_cancel_left,
    show -b + -b + (b+b+t) = t by abel] at hq
  exact hq

variable (base : ∀ (A : Finset G), 6 ≤ A.card →
      (A.card ≤ 9 ∨ A.card ≤ 12 ∧ ∃ b p q r : G, ∀ i ∈ A, b+i ∈ Submodule.span (ZMod 3) ({p,q,r} : Set G)) →
      R A)

include path flat rule small join slice four base in
theorem induction_paths (A : Finset G) (n : 6 ≤ A.card) : R A := by
  induction A using WellFounded.induction (measure (fun A : Finset G => A.card)).wf with
  | h A ih =>
    by_cases h : A.card ≤ 9 ∨ A.card ≤ 12 ∧
        ∃ b p q r : G, ∀ i ∈ A, b+i ∈ Submodule.span (ZMod 3) ({p,q,r} : Set G)
    · exact base A n h
    push Not at h
    exact grow path flat rule small join slice four (by omega) h.2 ih

omit [DecidableEq G] [Module (ZMod 3) G] in
theorem edges_hom {H : Type} [AddCommGroup H] (q : G →+ H) (p : List G) :
    (p.map q).zipWith (· + ·) (p.map q).tail = (p.zipWith (· + ·) p.tail).map q := by
  induction p with
  | nil => rfl
  | cons x p ih =>
    cases p with
    | nil => rfl
    | cons y p =>
      simp only [List.map_cons,edges_cons,map_add] at ih ⊢
      rw [ih]

include path in
omit [Module (ZMod 3) G] in
theorem lift_path {H : Type} [AddCommGroup H] [DecidableEq H] {A : Finset G} {x z t : G}
    (q : G →+ H) (inj : Set.InjOn q ↑A) (hx : x ∈ A) (hz : z ∈ A)
    (hp : ∃ l : List H, l.Nodup ∧ l.toFinset = A.image q ∧ l.head? = some (q x) ∧
      l.getLast? = some (q z) ∧ (l.zipWith (· + ·) l.tail).Nodup ∧
      q t ∉ l.zipWith (· + ·) l.tail) : P A x z t := by
  obtain ⟨l,nd,eq,hl,hr,no,nt⟩ := hp
  let j := Function.invFunOn q (↑A : Set G)
  have he (i : G) (hi : i ∈ A) : j (q i) = i := inj.leftInvOn_invFunOn hi
  have ho (y : H) (hy : y ∈ l) : ∃ a ∈ A, q a = y := by
    have := List.mem_toFinset.mpr hy
    rwa [eq,mem_image] at this
  have hj : (l.map j).map q = l := by
    rw [List.map_map]
    refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro y hy
    obtain ⟨a,ha,rfl⟩ := ho y hy
    exact congrArg q (he a ha)
  have ee := edges_hom q (l.map j)
  rw [hj] at ee
  refine (path _ _ _ _).mpr ⟨l.map j,List.Nodup.of_map q (by rwa [hj]),?_,?_,?_,
    List.Nodup.of_map q (by rwa [← ee]),?_⟩
  · ext a
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨a,ha,rfl⟩ := ho y hy
      rwa [he a ha]
    intro ha
    refine ⟨q a,?_,he a ha⟩
    rw [← List.mem_toFinset,eq]
    exact mem_image_of_mem q ha
  · rw [List.head?_map,hl,Option.map_some,he _ hx]
  · rw [List.getLast?_map,hr,Option.map_some,he _ hz]
  · intro h
    apply nt
    rw [ee]
    exact List.mem_map_of_mem h

include flat in
omit [Module (ZMod 3) G] in
theorem flat_hom {A : Finset G} (q : G →+ G) (hf : F A) : F (A.image q) := by
  refine (flat _).mpr ?_
  intro x hx z hz
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_,(flat _).mp hf _ hi _ hj,by rw [map_neg,map_add]⟩

include flat in
theorem flat_shift_iff (A : Finset G) (b : G) : F (A.image (b + ·)) ↔ F A := by
  refine ⟨fun h => ?_,flat_shift flat b⟩
  simpa only [cancel_image] using flat_shift flat (-b) h

include path flat rule in
theorem transfer {A : Finset G} (b : G) (hr : R (A.image (b + ·))) : R A := by
  refine (rule _).mpr ?_
  intro x hx z hz hxz t tx tz ha hh
  have e : b+b+t+(b+x)+(b+z) = b+(t+x+z) := by
    rw [show b+b+t+(b+x)+(b+z) = b+b+b+(b+(t+x+z)) by abel,triple,zero_add]
  have h (i : G) (hi : t ≠ -i) : b+b+t ≠ -(b+i) := by
    rw [dbl,neg_add]
    exact fun he => hi (add_left_cancel he)
  have hp : P (A.image (b + ·)) (b+x) (b+z) (b+b+t) := by
    refine (rule _).mp hr _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hz)
      (fun he => hxz (add_left_cancel he)) _ (h _ tx) (h _ tz) ?_ ?_
    · intro hf
      rw [ha ((flat_shift_iff flat _ _).mp hf)]
      abel
    · rw [e,← image_insert,flat_shift_iff flat]
      exact hh.imp_left (mem_image_of_mem _)
  have hq := path_shift path hp (-b)
  rwa [cancel_image,neg_add_cancel_left,neg_add_cancel_left,
    show -b + -b + (b+b+t) = t by abel] at hq

theorem projection {p : G} (hp : p ≠ 0) :
    ∃ q : G →+ G, q p = 0 ∧ ∀ x, x-q x ∈ ({0,p,-p} : Finset G) := by
  obtain ⟨d,hd,_⟩ := form_line (x := p) (t := 0) (by simp [hp])
  let q : G →+ G := {
    toFun := fun x => x - d x • p
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [map_add,add_smul]
      abel }
  refine ⟨q,?_,?_⟩
  · change p - d p • p = 0
    rw [hd,one_smul,sub_self]
  intro x
  change x - (x - d x • p) ∈ _
  rw [sub_sub_cancel]
  rcases third (d x) with h | h | h <;> simp [h]

include flat in
theorem large_flat {S : Finset G} (hf : F S) {x : G} (hx : x ∈ S) (n : 27 < S.card) :
    81 ≤ S.card := by
  obtain ⟨m,e⟩ := flat_pow flat (flat_shift flat (-x) hf)
    (mem_image.mpr ⟨x,hx,neg_add_cancel _⟩)
  rw [card_image_of_injective _ (add_right_injective _)] at e
  have hm : 4 ≤ m := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : m ≤ 3)
    omega
  rw [e]
  exact Nat.pow_le_pow_right (by decide : 0 < 3) hm

-- A set of at most nine has at most 72 ordered differences. Avoid these and the four
-- signed endpoint obstructions to choose the direction of a projection.
include flat in
theorem small_map {S A : Finset G} {x z t : G} (fs : F S) (ns : 27 < S.card)
    (na : A.card ≤ 9) (hx : x ∈ S) (tx : t ≠ -x) (tz : t ≠ -z) :
    ∃ (q : G →+ G) (p : G), (S.image q).card < S.card ∧ Set.InjOn q ↑A ∧
      q t ≠ -q x ∧ q t ≠ -q z ∧ ∀ i, i-q i ∈ ({0,p,-p} : Finset G) := by
  let V := S.image (-x + ·)
  have nv : 81 ≤ V.card := by
    dsimp only [V]
    rw [card_image_of_injective _ (add_right_injective _)]
    exact large_flat flat fs hx ns
  let W := A.offDiag.image (fun i => i.1 - i.2)
  have nw : W.card ≤ 72 := by
    have nn := Nat.mul_le_mul na na
    have h : W.card ≤ A.offDiag.card := card_image_le
    rw [offDiag_card] at h
    by_cases h9 : A.card = 9
    · rw [h9] at h
      omega
    have h8 : A.card ≤ 8 := by omega
    have := Nat.mul_le_mul h8 h8
    omega
  let D : Finset G := {0,t+x,-(t+x),t+z,-(t+z)}
  have nd : D.card ≤ 5 := card_le_five
  have hd := card_union_le D W
  obtain ⟨p,hp,hn⟩ := outside (A := V) (D ∪ W) (by omega)
  simp only [D,mem_union,mem_insert,mem_singleton,not_or] at hn
  obtain ⟨⟨p0,p1,p2,p3,p4⟩,pw⟩ := hn
  obtain ⟨q,qp,hq⟩ := projection p0
  have ker (i : G) (hi : q i = 0) : i = 0 ∨ i = p ∨ i = -p := by
    simpa only [hi, sub_zero, mem_insert,mem_singleton] using hq i
  have ne (y : G) (ty : t ≠ -y) (u : p ≠ t+y) (v : p ≠ -(t+y)) : q t ≠ -q y := by
    intro e
    rcases ker (t+y) (by rw [map_add,e,neg_add_cancel]) with h | h | h
    · exact ty (eq_neg_of_add_eq_zero_left h)
    · exact u h.symm
    · exact v (by rw [h,neg_neg])
  refine ⟨q,p,?_,?_,ne _ tx p1 p2,ne _ tz p3 p4,hq⟩
  · have le : (S.image q).card ≤ S.card := card_image_le
    refine lt_of_le_of_ne le ?_
    intro h
    obtain ⟨y,hy,he⟩ := mem_image.mp hp
    have eq : q y = q x := by
      rw [← he,map_add,map_neg] at qp
      exact (neg_add_eq_zero.mp qp).symm
    have heq : y = x := card_image_iff.mp h hy hx eq
    exact p0 (by rw [← he,heq,neg_add_cancel])
  intro i hi j hj e
  by_contra hn
  have hq' := ker (i-j) (by rw [map_sub,e,sub_self])
  apply pw
  rcases hq' with h | h | h
  · exact (hn (sub_eq_zero.mp h)).elim
  · exact mem_image.mpr ⟨(i,j),mem_offDiag.mpr ⟨hi,hj,hn⟩,h⟩
  · refine mem_image.mpr ⟨(j,i),mem_offDiag.mpr ⟨hj,hi,Ne.symm hn⟩,?_⟩
    change j-i = p
    rw [← neg_sub i j,h,neg_neg]

variable [Fintype G]

include flat in
theorem no_flat_image {A X : Finset G} {x p : G} {q : G →+ G}
    (wide : ∀ S : Finset G, F S → A ⊆ S → 27 < S.card)
    (hx : x ∈ A) (nx : X.card ≤ 10) (sub : A.image q ⊆ X)
    (hp : ∀ i, i-q i ∈ ({0,p,-p} : Finset G)) : ¬ F X := by
  intro hf
  let S := univ.filter (fun i => q i ∈ X)
  have fs : F S := by
    refine (flat _).mpr ?_
    intro i hi j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [map_neg,map_add]
    exact (flat _).mp hf _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
  have asub : A ⊆ S := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,sub (mem_image_of_mem q hi)⟩
  have n := large_flat flat fs (asub hx) (wide S fs asub)
  let Y := X.image (p + ·)
  let Z := X.image (-p + ·)
  have he : S ⊆ X ∪ (Y ∪ Z) := by
    intro i hi
    have hu := (mem_filter.mp hi).2
    have hd := hp i
    simp only [mem_insert,mem_singleton] at hd
    rw [mem_union,mem_union]
    rcases hd with h | h | h
    · exact Or.inl ((sub_eq_zero.mp h).symm ▸ hu)
    · exact Or.inr (Or.inl (mem_image.mpr ⟨_,hu,by rw [← h,sub_add_cancel]⟩))
    · exact Or.inr (Or.inr (mem_image.mpr ⟨_,hu,by rw [← h,sub_add_cancel]⟩))
  have ny : Y.card ≤ X.card := card_image_le
  have nz : Z.card ≤ X.card := card_image_le
  have h1 := card_le_card he
  have h2 := card_union_le X (Y ∪ Z)
  have h3 := card_union_le Y Z
  omega

variable (low : ∀ A : Finset G, 6 ≤ A.card → A.card ≤ 12 →
    ∀ S : Finset G, F S → A ⊆ S → S.card ≤ 27 → R A)

-- Descend in the size of an enclosing flat. A new flat or punctured flat of size at most
-- nine would lift to a flat of size at most 27 containing the original set.
include path flat rule low in
theorem compress (S A : Finset G) (fs : F S) (sub : A ⊆ S)
    (lo : 6 ≤ A.card) (hi : A.card ≤ 9) : R A := by
  induction S using WellFounded.induction (measure (fun S : Finset G => S.card)).wf generalizing A with
  | h S ih =>
    by_cases h : ∃ U : Finset G, F U ∧ A ⊆ U ∧ U.card ≤ 27
    · obtain ⟨U,hu,au,nu⟩ := h
      exact low A lo (by omega) U hu au nu
    push Not at h
    refine (rule _).mpr ?_
    intro x hx z hz hxz t tx tz _ _
    obtain ⟨q,p,ns,inj,qx,qz,hp⟩ :=
      small_map flat fs (h _ fs sub) hi (sub hx) tx tz
    have nq := card_image_of_injOn inj
    have hq := ih (S.image q) ns (A.image q) (flat_hom flat q fs)
      (image_subset_image sub) (by omega) (by omega)
    have h1 := no_flat_image flat h hx (by omega : (A.image q).card ≤ 10)
      (Subset.refl _) hp
    have h2 : ¬ F (insert (q t + q x + q z) (A.image q)) := by
      have := card_insert_le (q t + q x + q z) (A.image q)
      exact no_flat_image flat h hx (by omega) (subset_insert _ _) hp
    have hm := (rule _).mp hq _ (mem_image_of_mem q hx) _ (mem_image_of_mem q hz)
      (fun e => hxz (inj hx hz e)) _ qx qz (fun e => (h1 e).elim) (Or.inr h2)
    exact lift_path path q inj hx hz ((path _ _ _ _).mp hm)

include path flat rule low in
theorem rank_three {A : Finset G} (lo : 6 ≤ A.card) (hi : A.card ≤ 12)
    {b p q r : G} (hw : ∀ i ∈ A, b+i ∈ Submodule.span (ZMod 3) ({p,q,r} : Set G)) :
    R A := by
  let S := Submodule.span (ZMod 3) ({p,q,r} : Set G)
  let V := (↑S : Set G).toFinset
  have hv : ∀ i, i ∈ V ↔ i ∈ S := fun _ => Set.mem_toFinset
  have nr : Module.finrank (ZMod 3) S ≤ 3 := by
    refine (finrank_span_le_card _).trans ?_
    rw [Set.toFinset_insert,Set.toFinset_insert,Set.toFinset_singleton]
    exact card_le_three
  have nv : V.card ≤ 27 := by
    dsimp only [V]
    rw [Set.toFinset_card]
    change Fintype.card S ≤ _
    rw [Module.card_eq_pow_finrank (K := ZMod 3),ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 3) nr
  have fv : F V := by
    refine (flat _).mpr ?_
    intro x hx z hz
    exact (hv _).mpr (S.neg_mem (S.add_mem ((hv _).mp hx) ((hv _).mp hz)))
  have he := card_image_of_injective A (add_right_injective b)
  refine transfer path flat rule b (low _ (by omega) (by omega) V fv ?_ nv)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  exact (hv _).mpr (hw i hi)

include path flat rule small join slice four low in
theorem all_paths (A : Finset G) (lo : 6 ≤ A.card) : R A := by
  refine induction_paths path flat rule small join slice four ?_ A lo
  intro B n hn
  rcases hn with h | ⟨h,b,p,q,r,e⟩
  · have fu : F (univ : Finset G) := (flat _).mpr (fun _ _ _ _ => mem_univ _)
    exact compress path flat rule low univ B fu (subset_univ B) n h
  exact rank_three path flat rule low n h e

include path flat small in
omit [Fintype G] in
theorem early_close {A : Finset G} (n3 : 3 ≤ A.card) (n4 : A.card ≤ 4) :
    ∃ x z, P A x z (x+z) := by
  obtain ⟨x,hx⟩ := pick (A := A) (by omega)
  let B := A.image (-x + ·)
  have he : B.card = A.card := card_image_of_injective _ (add_right_injective _)
  have hz : 0 ∈ B := mem_image.mpr ⟨x,hx,neg_add_cancel _⟩
  have hs := (small B (by omega)).2.2 hz
  obtain ⟨y,hp⟩ : ∃ y, P B 0 y y := by
    by_cases h : F B
    · have nb : B.card = 3 := by have := flat_size flat h hz; omega
      obtain ⟨y,hy,hy0⟩ := pick_one (A := B) (by omega) 0
      exact ⟨y,hs.2.2.1 h nb _ hy hy0⟩
    obtain ⟨y,_,_,_,hp⟩ := hs.2.2.2 0
    exact ⟨y,by simpa only [zero_add] using hp (Or.inr h) (by omega)⟩
  have hq := path_shift path hp x
  have hi : B.image (x + ·) = A := by simpa only [neg_neg] using cancel_image A (-x)
  rw [hi,add_zero,add_assoc] at hq
  exact ⟨_,_,hq⟩

include path flat rule small join slice four low in
theorem all_cycles (A : Finset G) (lo : 3 ≤ A.card) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  obtain ⟨x,z,hp⟩ : ∃ x z, P A x z (x+z) := by
    by_cases h4 : A.card ≤ 4
    · exact early_close path flat small lo h4
    by_cases h : A.card = 5
    · exact (small A h.le).2.1 h
    exact get_close flat rule (all_paths path flat rule small join slice four low A
        (by omega)) (by omega)
  exact close_path path hp

variable (tiny : ∀ (V : Type) [AddCommGroup V] [DecidableEq V] [Module (ZMod 3) V] [Fintype V],
    Fintype.card V ≤ 27 →
    let F := fun A : Finset V => ∀ i ∈ A, ∀ j ∈ A, -(i+j) ∈ A
    ∀ A : Finset V, 6 ≤ A.card → A.card ≤ 12 →
    ∀ x ∈ A, ∀ z ∈ A, x ≠ z → ∀ t, t ≠ -x → t ≠ -z →
      (F A → t = x+z) → (t+x+z ∈ A ∨ ¬ F (insert (t+x+z) A)) →
      ∃ l : List V, l.Nodup ∧ l.toFinset = A ∧ l.head? = some x ∧ l.getLast? = some z ∧
        (l.zipWith (· + ·) l.tail).Nodup ∧ t ∉ l.zipWith (· + ·) l.tail)

-- Pass to a small subspace, replacing an external forbidden sum by an internal one.
include path flat rule tiny in
omit [Fintype G] in
theorem restrict_space {A : Finset G} (lo : 6 ≤ A.card) (hi : A.card ≤ 12)
    (S : Submodule (ZMod 3) G) [Fintype S] (ns : Fintype.card S ≤ 27)
    (sub : ∀ i ∈ A, i ∈ S) : R A := by
  obtain ⟨U,hu⟩ := S.exists_isCompl
  let q := (S.projectionOnto U hu).toAddMonoidHom
  have inv (i : G) (hi : i ∈ S) : (q i : G) = i := by
    exact congrArg Subtype.val (Submodule.projectionOnto_apply_left hu (⟨i,hi⟩ : S))
  have inj : Set.InjOn q ↑A := by
    intro i hi j hj e
    exact (inv i (sub i hi)).symm.trans ((congrArg Subtype.val e).trans (inv j (sub j hj)))
  have pull (B : Finset G) (hb : ∀ i ∈ B, i ∈ S)
      (h : ∀ i ∈ B.image q, ∀ j ∈ B.image q, -(i+j) ∈ B.image q) : F B := by
    refine (flat _).mpr ?_
    intro i hi j hj
    obtain ⟨k,hk,e⟩ := mem_image.mp (h _ (mem_image_of_mem q hi) _ (mem_image_of_mem q hj))
    have he : (q k : G) = -((q i : G)+(q j : G)) := congrArg Subtype.val e
    rw [inv _ (hb _ hk),inv _ (hb _ hi),inv _ (hb _ hj)] at he
    rwa [← he]
  refine (rule _).mpr ?_
  intro x hx z hz hxz t tx tz fa hh
  have xs := sub x hx
  have zs := sub z hz
  have local_path (s : G) (ss : s ∈ S) (sx : s ≠ -x) (sz : s ≠ -z)
      (fs : F A → s = x+z) (hs : s+x+z ∈ A ∨ ¬ F (insert (s+x+z) A)) :
      P A x z s := by
    have ne (i : G) (hi : i ∈ S) (hn : s ≠ -i) : q s ≠ -q i := by
      intro he
      have h : (q s : G) = -(q i : G) := congrArg Subtype.val he
      rw [inv _ ss,inv _ hi] at h
      exact hn h
    have nq := card_image_of_injOn inj
    refine lift_path path q inj hx hz (tiny S ns _ (by omega) (by omega)
      _ (mem_image_of_mem q hx) _ (mem_image_of_mem q hz) (fun h => hxz (inj hx hz h))
      _ (ne _ xs sx) (ne _ zs sz) ?_ ?_)
    · intro f
      rw [fs (pull A sub f),map_add]
    · rw [← map_add,← map_add,← image_insert]
      rcases hs with h | h
      · exact Or.inl (mem_image_of_mem q h)
      right
      intro f
      refine h (pull _ ?_ f)
      intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · exact S.add_mem (S.add_mem ss xs) zs
      exact sub i hi
  by_cases ht : t ∈ S
  · exact local_path t ht tx tz fa hh
  have hf : ¬ F A := fun h => ht (by rw [fa h]; exact S.add_mem xs zs)
  obtain ⟨k,_,hk⟩ := hole flat hf
  obtain ⟨s,hs,sx,sz,sk⟩ := pick_three (A := A) (by omega) (-x) (-z) (k-z-x)
  have he : ¬ F (insert (s+x+z) A) := by
    intro f
    apply sk
    rw [← hk _ f]
    abel
  refine path_avoid path (local_path s (sub _ hs) sx sz (fun h => (hf h).elim) (Or.inr he)) ?_
  intro i hi j hj e
  exact ht (e.symm ▸ S.add_mem (sub _ hi) (sub _ hj))

include path flat rule tiny in
omit [Fintype G] in
theorem tiny_flat (A : Finset G) (lo : 6 ≤ A.card) (hi : A.card ≤ 12)
    (S : Finset G) (hs : F S) (asub : A ⊆ S) (ns : S.card ≤ 27) : R A := by
  obtain ⟨x,hx⟩ := pick (A := A) (by omega)
  let B := S.image (-x + ·)
  have hz : 0 ∈ B := mem_image.mpr ⟨x,asub hx,neg_add_cancel _⟩
  have hf : F B := flat_shift flat (-x) hs
  let V : Submodule (ZMod 3) G := {
    carrier := (↑B : Set G)
    zero_mem' := hz
    add_mem' := fun {a b} ha hb => flat_add flat hf hz ha hb
    smul_mem' := by
      intro c a ha
      change c • a ∈ B
      rcases third c with rfl | rfl | rfl
      · rw [neg_one_smul]
        exact flat_neg flat hf hz ha
      · rwa [zero_smul]
      · rwa [one_smul] }
  let : Fintype V := inferInstanceAs (Fintype ↥B)
  have ev : Fintype.card V = S.card := by
    change Fintype.card ↥B = _
    rw [Fintype.card_coe]
    exact card_image_of_injective S (add_right_injective _)
  have ne := card_image_of_injective A (add_right_injective (-x))
  refine transfer path flat rule (-x) (restrict_space path flat rule tiny (by omega) (by omega)
    V (ev.le.trans ns) ?_)
  exact fun _ h => image_subset_image asub h

include path flat rule small join slice four tiny in
theorem cycles (A : Finset G) (lo : 3 ≤ A.card) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) :=
  all_cycles path flat rule small join slice four (tiny_flat path flat rule tiny) A lo

end TernarySums

def H1 : Prop :=
  ∀ (V : Type) [AddCommGroup V] [DecidableEq V] [Module (ZMod 3) V] [Fintype V],
    Fintype.card V ≤ 27 →
    let F := fun A : Finset V => ∀ i ∈ A, ∀ j ∈ A, -(i+j) ∈ A
    ∀ A : Finset V, 6 ≤ A.card → A.card ≤ 12 →
    ∀ x ∈ A, ∀ z ∈ A, x ≠ z → ∀ t, t ≠ -x → t ≠ -z →
      (F A → t = x+z) → (t+x+z ∈ A ∨ ¬ F (insert (t+x+z) A)) →
      ∃ l : List V, l.Nodup ∧ l.toFinset = A ∧ l.head? = some x ∧ l.getLast? = some z ∧
        (l.zipWith (· + ·) l.tail).Nodup ∧ t ∉ l.zipWith (· + ·) l.tail

def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [DecidableEq G] [Module (ZMod 3) G] [Fintype G],
    let P := fun (A : Finset G) (x z t : G) =>
      ∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ l.head? = some x ∧ l.getLast? = some z ∧
        (l.zipWith (· + ·) l.tail).Nodup ∧ t ∉ l.zipWith (· + ·) l.tail
    let F := fun A : Finset G => ∀ i ∈ A, ∀ j ∈ A, -(i+j) ∈ A
    (∀ (A : Finset G), A.card ≤ 5 →
      (3 ≤ A.card → ∀ t, ∃ v w, v ≠ w ∧ P A v w t) ∧
      (A.card = 5 → ∃ x z, P A x z (x+z)) ∧
      (0 ∈ A →
        (∃ h, ∀ t, t ≠ h → ∃ y, P A 0 y t) ∧
        (A.card = 5 → ∃ y z, y ≠ z ∧ ∀ t, P A 0 y t ∧ P A 0 z t) ∧
        (F A → A.card = 3 → ∀ y ∈ A, y ≠ 0 → P A 0 y y) ∧
        (∀ s, ∃ (u : G) (W : Finset G), W.card ≤ 3 ∧ (∀ t, t ∉ W → P A 0 u t) ∧
          ((A.card = 1 ∨ ¬ F A) → (A.card = 2 → s ≠ 0) → P A 0 u (s+u))))) ∧
    (∀ M : Finset G, 4 ≤ M.card → M.card ≤ 5 → ∀ t,
      ∃ v w, v ≠ w ∧ P M v w t ∧ v ≠ 0 ∧ w ≠ 0 ∧ v+w ≠ 0) ∧
    (∀ B C : Finset G, 0 ∈ B → 0 ∈ C → C.card ≤ B.card → B.card ≤ 4 →
      ∀ v w : G, v ≠ w → (B.card = 4 ∨ (v ≠ 0 ∧ w ≠ 0 ∧ v+w ≠ 0)) →
        (∃ y u, P B 0 y (w+u) ∧ P C 0 u (v+y)) ∨
        (∃ y u, P B 0 y (v+u) ∧ P C 0 u (w+y)))

def H3 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G], Odd (Fintype.card G) → ¬ IsAddCyclic G →
    (¬ ∀ i : G, 3 • i = 0) →
    ∀ A : Finset G, 5 ≤ A.card →
    (∀ D : Finset G, 3 ≤ D.card → D.card < A.card →
      ∃ f : Fin D.card ≃ D, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))) →
    (∀ (Q : Type) [AddCommGroup Q] [Fintype Q] [DecidableEq Q],
      Fintype.card Q < Fintype.card G → Odd (Fintype.card Q) → ∀ π : G →+ Q, π ≠ 0 →
      3 ≤ (A.image π).card ∧
      (∀ a : Q, ∃ x ∈ A, ∃ y ∈ A, π x = π y ∧ π x ≠ a ∧ x ≠ y) ∧
      (∀ B : Finset G, 3 ≤ B.card → (∀ b ∈ B, π b = 0) →
        ∀ r : Q → G, (∀ a ∈ A.image π, π (r a) = a) →
          ¬ (∀ g, g ∈ A ↔ ∃ a ∈ A.image π, ∃ b ∈ B, g = r a + b))) →
    (∀ S : Finset (AddSubgroup G), (∀ H ∈ S, (Nat.card H).Prime) →
      4 * S.card ≤ A.card * (A.card - 1)) →
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

theorem ternary (h1 : H1) (h2 : H2) (G : Type) [AddCommGroup G]
    [Fintype G] [Module (ZMod 3) G] (A : Finset G) (n : 3 ≤ A.card) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
    classical
    let P := fun (A : Finset G) (x z t : G) =>
      ∃ l : List G, l.Nodup ∧ l.toFinset = A ∧ l.head? = some x ∧ l.getLast? = some z ∧
        (l.zipWith (· + ·) l.tail).Nodup ∧ t ∉ l.zipWith (· + ·) l.tail
    let F := fun A : Finset G => ∀ i ∈ A, ∀ j ∈ A, -(i+j) ∈ A
    let R := fun A : Finset G => ∀ x ∈ A, ∀ z ∈ A, x ≠ z → ∀ t, t ≠ -x → t ≠ -z →
      (F A → t = x+z) → (t+x+z ∈ A ∨ ¬ F (insert (t+x+z) A)) → P A x z t
    let J := fun B M C t => ∃ y v w u, P B 0 y (w+u) ∧ P M v w t ∧ P C 0 u (v+y)
    let L := fun (A : Finset G) (f : G →ₗ[ZMod 3] ZMod 3) (x : G) =>
      Finset.univ.filter (fun y => x+y ∈ A ∧ f y = 0)
    exact TernarySums.cycles (P := P) (F := F) (R := R) (J := J) (L := L)
      (fun _ _ _ _ => Iff.rfl) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (h2 G).1 (fun _ _ _ _ => Iff.rfl)
      (fun _ _ _ _ => by simp only [L,Finset.mem_filter,Finset.mem_univ,true_and])
      (h2 G).2 h1 A n

theorem main : H1 → H2 → H3 → OMA.R_mo_363834_R1_H2_R1.H2 := by
  intro h1 h2 h3 G _ _ odd nc A n sub proj count
  by_cases e : ∀ i : G, 3 • i = 0
  · let : Module (ZMod 3) G := AddCommGroup.zmodModule e
    exact ternary h1 h2 G A (by omega)
  exact h3 G odd nc e A n sub proj count

end OMA.R_mo_363834_R1_H2_R1_H2_R1
