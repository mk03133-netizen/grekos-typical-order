module

public import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Nat.Sqrt

public section

/-!
# Statements for independent comparison

The two deliberate holes here are the questions for Lean Comparator.
Solution.lean proves both independently of this file.
-/

open scoped Pointwise

/-- The finite-exception definition of Grekos's function on the naturals determines
a function with the following bounds and leading constant. Here k • A means all
sums of exactly k elements of A, with repetitions allowed. -/
theorem GrekosResult.asymptotic :
    ∃ S : ℕ → ℕ,
      (∀ k s, S k ≤ s ↔
        ∀ A : Set ℕ, (k • A : Set ℕ)ᶜ.Finite →
          {a | a ∈ A ∧ ¬ (s • (A \ {a}) : Set ℕ)ᶜ.Finite}.Finite) ∧
      (∀ k : ℕ, 9 ≤ k →
        2 * (k - k.sqrt) - (k - k.sqrt) / (k.sqrt + 1) ≤ S k ∧ S k ≤ 2*k) ∧
      Filter.Tendsto (fun k : ℕ => (S k : ℝ) / (k : ℝ)) Filter.atTop (nhds 2) := by
  sorry

/-- One basis of least order k has arbitrarily large individually removable
elements. Each such removal in the conclusion leaves a basis, and every
smaller order than the stated threshold fails for that deletion. -/
theorem GrekosResult.witness (k : ℕ) (hk : 9 ≤ k) :
    ∃ A : Set ℕ, (∀ n : ℕ, n ∈ k • A) ∧
      (∀ j < k, ¬ (j • A : Set ℕ)ᶜ.Finite) ∧
      ∀ L : ℕ, ∃ b > L, b ∈ A ∧ ((2*k) • (A \ {b}) : Set ℕ)ᶜ.Finite ∧
        ∀ j < 2*(k-k.sqrt) - (k-k.sqrt)/(k.sqrt+1),
          ¬ (j • (A \ {b}) : Set ℕ)ᶜ.Finite := by
  sorry
