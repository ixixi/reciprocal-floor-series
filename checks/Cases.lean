module

import ReciprocalFloorSeries

open ReciprocalFloorSeries Filter
open scoped ENNReal

example : growth (fun _ => 1) < exponent (series 2 (fun _ => 1)) := by
  simpa using integer_base_strict (b := 2) (by decide)

example : Irrational (series (3/2) (fun _ => 1)) :=
  irrational_series (by norm_num) Set.finite_range_const
    (Eventually.of_forall fun _ => one_ne_zero).frequently

example {A : ℝ} (hA : 1 < A) (a : ℕ → ℚ) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) (h : subsequenceGrowth a = ∞) :
    exponent (series A a) = ∞ :=
  exponent_top hA hf ha ((growth_eq_subsequence ha).trans h)

example : ¬ (∃ᶠ _ : ℕ in atTop, (0 : ℚ) ≠ 0) := by simp
