import Mathlib

/-!
Definitions for the Six-Seven conjecture and the goalpost ladder.
`hexDigit n` is the n-th hexadecimal digit of pi after the point (position 1 is the first digit).
-/

namespace SixSeven

noncomputable def hexDigit (n : ℕ) : ℕ :=
  (⌊(16 : ℝ) ^ n * Real.pi⌋₊) % 16

def sixStart (k : ℕ) : ℕ :=
  ∑ i ∈ Finset.range k, (i + 1 + 2 ^ i)

def sevenStart (k : ℕ) : ℕ :=
  sixStart k + (k + 1)

/-- The original conjecture: after a finite prefix, blocks 6^(k+1) 7^(2^k) for k = 0, 1, 2, ... -/
noncomputable def SixSevenTail : Prop :=
  ∃ N : ℕ, ∀ k j : ℕ,
    (j < k + 1 →
      hexDigit (N + sixStart k + j + 1) = 6) ∧
    (j < 2 ^ k →
      hexDigit (N + sevenStart k + j + 1) = 7)

noncomputable def SixSevenConjecture : Prop :=
  SixSevenTail

/-- Axis A of the ladder. After a prefix of length `N`, the digit at position `N + n` (n ≥ 1)
is `6` if `n` is an exception position and `7` otherwise. -/
def SparseTail (E : ℕ → Prop) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, 1 ≤ n →
    (E n → hexDigit (N + n) = 6) ∧ (¬ E n → hexDigit (N + n) = 7)

/-- Axis B of the ladder. After a finite prefix, only digits from `A` occur. -/
def OnlyDigits (A : Finset ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N < n → hexDigit n ∈ A

/-- The finite word `w` (a list of hex digits) occurs starting at digit position `n + 1`. -/
def OccursAt (w : List ℕ) (n : ℕ) : Prop :=
  ∀ i : ℕ, i < w.length → hexDigit (n + i + 1) = w.getD i 0

/-- At most `k` distinct digits occur after some finite prefix. -/
def FewDigits (k : ℕ) : Prop :=
  ∃ A : Finset ℕ, A.card ≤ k ∧ OnlyDigits A

/-- Some word of length `ℓ` occurs only finitely often. -/
def MissesWordEventually (ℓ : ℕ) : Prop :=
  ∃ w : List ℕ, w.length = ℓ ∧ (∀ d ∈ w, d < 16) ∧ ∃ N : ℕ, ∀ n : ℕ, N < n → ¬ OccursAt w n

/-- Some finite word never occurs (equivalently, π is not disjunctive in base 16). -/
def NotDisjunctive : Prop :=
  ∃ w : List ℕ, (∀ d ∈ w, d < 16) ∧ ∀ n : ℕ, ¬ OccursAt w n

/-- Number of starting positions `m < n` at which the word `w` occurs. -/
noncomputable def wordCount (w : List ℕ) (n : ℕ) : ℕ := by
  classical
  exact ((Finset.range n).filter fun m => OccursAt w m).card

/-- Failure of normality of order `ℓ`: some word of length `ℓ` does not have limiting
frequency `16^(-ℓ)`. -/
def NotNormalOfOrder (ℓ : ℕ) : Prop :=
  ∃ w : List ℕ, w.length = ℓ ∧ (∀ d ∈ w, d < 16) ∧
    ¬ Filter.Tendsto (fun n : ℕ => (wordCount w n : ℝ) / n) Filter.atTop
        (nhds ((16 : ℝ) ^ (-(ℓ : ℤ))))

/-- π is not normal in base 16: normality of some order fails. -/
def NotNormal : Prop :=
  ∃ ℓ : ℕ, 1 ≤ ℓ ∧ NotNormalOfOrder ℓ

end SixSeven
