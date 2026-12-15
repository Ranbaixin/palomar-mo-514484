module

public import Mathlib

public section

theorem maximal_logarithmic_divisor_dispersion_asymptotic : Filter.Tendsto (fun x : ℝ => sSup (Set.image (fun n : ℕ => (Nat.divisors n).sum (fun d => (Real.log (d : ℝ) - Real.log (n : ℝ) / 2) ^ 2)) {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ x}) / (sSup (Set.image (fun n : ℕ => ((Nat.divisors n).card : ℝ)) {n : ℕ | 1 ≤ n ∧ (n : ℝ) ≤ x}) * Real.log x * Real.log (Real.log x))) Filter.atTop (nhds (1 / 4 : ℝ)) := by sorry
