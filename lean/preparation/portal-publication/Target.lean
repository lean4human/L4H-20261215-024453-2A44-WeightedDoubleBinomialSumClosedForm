import Mathlib

open scoped BigOperators
open Finset

/-- Binomial coefficients with zero outside the valid range of lower indices. -/
noncomputable def brentWeightedBinomial (N : ℕ) (k : ℤ) : ℚ :=
  if 0 ≤ k then (N.choose k.toNat : ℚ) else 0

/-- The centered double binomial sum in equation (30) of the journal version. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ,
    (∑ i ∈ Icc (-(n : ℤ)) (n : ℤ), ∑ j ∈ Icc (-(n : ℤ)) (n : ℤ),
      brentWeightedBinomial (2 * n) ((n : ℤ) + i) *
        brentWeightedBinomial (2 * n) ((n : ℤ) + j) *
        |(i : ℚ) * (j : ℚ) * ((i : ℚ) ^ 2 - (j : ℚ) ^ 2)|) =
    (2 * (n : ℚ) ^ 3 * ((n : ℚ) - 1) / (2 * (n : ℚ) - 1)) *
      (Nat.choose (2 * n) n : ℚ) ^ 2
