import Mathlib

/-!
Definitions for the Six-Seven conjectures. Every statement takes the base `b` as a parameter;
the ladder poses each one in base 10 and in base 16.
-/

namespace SixSeven

/-- The n-th base-`b` digit of π after the point (position 1 is the first digit). -/
noncomputable def digit (b n : ℕ) : ℕ :=
  (⌊(b : ℝ) ^ n * Real.pi⌋₊) % b

/-- The original challenge's digit function, kept verbatim. Equal to `digit 16`. -/
noncomputable def hexDigit (n : ℕ) : ℕ :=
  (⌊(16 : ℝ) ^ n * Real.pi⌋₊) % 16

lemma hexDigit_eq (n : ℕ) : hexDigit n = digit 16 n := by
  simp [hexDigit, digit]

def sixStart (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (i + 1 + 2 ^ i)

def sevenStart (k : ℕ) : ℕ :=
  sixStart k + (k + 1)

/-- The original joke in base `b`: after a finite prefix, blocks of `k+1` sixes and `2^k` sevens. -/
def SixSevenTail (b : ℕ) : Prop :=
  ∃ N : ℕ, ∀ k j : ℕ,
    (j < k + 1 → digit b (N + sixStart k + j + 1) = 6) ∧
    (j < 2 ^ k → digit b (N + sevenStart k + j + 1) = 7)

/-- The original challenge statement, kept verbatim (base 16). -/
noncomputable def SixSevenConjecture : Prop :=
  ∃ N : ℕ, ∀ k j : ℕ,
    (j < k + 1 → hexDigit (N + sixStart k + j + 1) = 6) ∧
    (j < 2 ^ k → hexDigit (N + sevenStart k + j + 1) = 7)

/-- Ladder 1. After a prefix of length `N`, the digit at position `N + n` (n ≥ 1)
is `6` if `n ∈ E` and `7` otherwise. -/
def SparseTail (b : ℕ) (E : ℕ → Prop) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, 1 ≤ n →
    (E n → digit b (N + n) = 6) ∧ (¬ E n → digit b (N + n) = 7)

/-- The word `w` occurs in base `b` starting at digit position `n + 1`. -/
def OccursAt (b : ℕ) (w : List ℕ) (n : ℕ) : Prop :=
  ∀ i : ℕ, i < w.length → digit b (n + i + 1) = w.getD i 0

/-- Ladder 2, first rung: after a finite prefix, at most `k` distinct digits occur. -/
def FewDigits (b k : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.card ≤ k ∧ ∃ N : ℕ, ∀ n : ℕ, N < n → digit b n ∈ A

/-- Some digit occurs only finitely often. -/
def MissingDigit (b : ℕ) : Prop :=
  ∃ d < b, ∃ N : ℕ, ∀ n : ℕ, N < n → digit b n ≠ d

/-- Some finite word never occurs: π is not disjunctive in base `b`. -/
def NotDisjunctive (b : ℕ) : Prop :=
  ∃ w : List ℕ, (∀ d ∈ w, d < b) ∧ ∀ n : ℕ, ¬ OccursAt b w n

/-- Number of starting positions `m < n` at which `w` occurs. -/
noncomputable def wordCount (b : ℕ) (w : List ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun m => OccursAt b w m).card

/-- Some word of length `ℓ` does not have limiting frequency `b^(-ℓ)`. -/
def NotNormalOfOrder (b ℓ : ℕ) : Prop :=
  ∃ w : List ℕ, w.length = ℓ ∧ (∀ d ∈ w, d < b) ∧
    ¬ Filter.Tendsto (fun n : ℕ => (wordCount b w n : ℝ) / n) Filter.atTop
        (nhds ((b : ℝ) ^ (-(ℓ : ℤ))))

/-- π is not normal in base `b`. -/
def NotNormal (b : ℕ) : Prop :=
  ∃ ℓ : ℕ, 1 ≤ ℓ ∧ NotNormalOfOrder b ℓ

end SixSeven
