import Mathlib

/-!
# When is a block factor of a Bernoulli scheme finitarily Markovian?

Source: https://mathoverflow.net/questions/16417 (Stephen Shea, 2010).
Memory convention: Morvai and Weiss, On estimating the memory for finitarily
Markovian processes, Definitions 1-3, https://arxiv.org/abs/0712.0105.
Credit: @Valdemar1703

We use the finite-alphabet Bernoulli scheme convention, as in the question's
two-state example and the author's subsequent work with Lazowski on finite
factors (Electronic Journal of Combinatorics 19(1), P1, 2012). The map is
arbitrary, may depend on all k+1 consecutive symbols, and need not recover the
input. The output alphabet can always be restricted to the finite image of
the map. Zero-probability symbols are allowed.

All probabilities below are stationary cylinder probabilities. A positive
word is a memory word if no earlier prefix changes the conditional law of the
next symbol. This is written without division. Impossible extensions have
both sides zero. Positive left extensions of a memory word are memory words,
so the probability that the memory length exceeds n is the total probability
of the length-n words that fail the test. Its convergence to zero is almost
sure finiteness of the random memory length, with no uniform bound required.

The proposed answer gives a test for a single witness w. The earlier and later
contexts in the test have bounded lengths. The length of w is unrestricted.
-/

open Filter Topology Matrix

namespace OMA.S_mo_16417

abbrev State (A : Type) (k : ℕ) := Fin k → A

/-- Drop the oldest input symbol and append the new symbol. -/
def push {A : Type} {k : ℕ} (s : State A k) (a : A) : State A k :=
  fun i => if h : i.val + 1 < k then s ⟨i.val + 1, h⟩ else a

/-- One step reads a fresh independent letter, emits the block label, and
shifts the input window. Entries with the same label and successor add. -/
noncomputable def kernel {A B : Type} [Fintype A] {k : ℕ} (p : A → ℝ)
    (label : State A k → A → B) (b : B) : Matrix (State A k) (State A k) ℝ := by
  classical
  exact Matrix.of fun s t => ∑ a : A, if label s a = b ∧ push s a = t then p a else 0

/-- First draw k independent letters without observing the outputs. This
overwrites the whole seed s. Then read the given word in chronological order. -/
noncomputable def prob {A B : Type} [Fintype A] [Fintype B] {k : ℕ}
    (p : A → ℝ) (label : State A k → A → B) (s : State A k) (w : List B) : ℝ := by
  classical
  let T := kernel p label
  let π := ((∑ b : B, T b) ^ k) s
  exact (π ᵥ* (w.map T).prod) ⬝ᵥ (fun _ => 1)

/-- Sum over all words of a prescribed length, with no ordering of B needed. -/
noncomputable def wordSum {B : Type} [Fintype B] : ℕ → (List B → ℝ) → ℝ
  | 0, f => f []
  | n+1, f => ∑ b : B, wordSum n (fun v => f (b :: v))

def Memory {B : Type} (P : List B → ℝ) (w : List B) : Prop :=
  0 < P w ∧ ∀ (u : List B) (b : B),
    P (u ++ w ++ [b]) * P w = P (u ++ w) * P (w ++ [b])

noncomputable def tailMass {B : Type} [Fintype B] (P : List B → ℝ) (n : ℕ) : ℝ := by
  classical
  exact wordSum n (fun w => if Memory P w then 0 else P w)

def FinitarilyMarkov {B : Type} [Fintype B] (P : List B → ℝ) : Prop :=
  Tendsto (tailMass P) atTop (𝓝 0)

/-- Given w, past and future cylinder probabilities factor for all tests
in a finite window on each side. -/
def ResetTest {B : Type} (P : List B → ℝ) (D : ℕ) (w : List B) : Prop :=
  0 < P w ∧ ∀ u v : List B, u.length ≤ D → v.length ≤ D →
    P (u ++ w ++ v) * P w = P (u ++ w) * P (w ++ v)

theorem main :
    ∀ (A B : Type) [Fintype A] [Fintype B] (k : ℕ) (p : A → ℝ),
      (∀ a, 0 ≤ p a) → (∑ a, p a) = 1 →
      ∀ (label : State A k → A → B) (s : State A k),
        FinitarilyMarkov (prob p label s) ↔
          ∃ w, ResetTest (prob p label s) (Fintype.card A ^ k) w := by
  sorry

end OMA.S_mo_16417
