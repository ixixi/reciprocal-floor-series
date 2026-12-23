module

import FloorAdelic
import ReciprocalFloorSeries.IntegerBase

open FloorAdelic ReciprocalFloorSeries Filter

example : exponent (series (3/2) (fun _ => 1)) = 2 := by
  have ha : ∃ᶠ _ : ℕ in atTop, (1:ℚ) ≠ 0 :=
    (Eventually.of_forall fun _ => one_ne_zero).frequently
  have he := exponent_eq (x := 3/2) (by norm_num) (by norm_num) Set.finite_range_const ha
  rw [← growth_eq_subsequence ha,growth_ones] at he
  simpa using he

example : Window.Separation ((1001:ℝ) / 1000) := by
  simpa using separation_rat (x := 1001/1000) (by norm_num) (by norm_num)

example : ¬Window.Separation 2 := by
  intro h
  have ha : ∃ᶠ _ : ℕ in atTop, (1:ℚ) ≠ 0 :=
    (Eventually.of_forall fun _ => one_ne_zero).frequently
  have he := exponent_eq_of_separation (by norm_num : (1:ℝ) < 2) h Set.finite_range_const ha
  rw [← growth_eq_subsequence ha] at he
  exact (show growth (fun _ => 1) < exponent (series 2 (fun _ => 1)) by
    simpa using integer_base_strict (b := 2) (by norm_num)).ne he.symm

example : ∃ h : ℕ, |(8:ℝ)| = h ∧ Nonempty
    (Approx.Frame (Approx.num 3 (fun j => if j = 1 then 0 else -2))
      (Approx.den 3) (Approx.size 3) h) := by
  apply Approx.normal
  norm_num [Window.digits]

example (a : ℕ → ℚ) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    exponent (series (7/4) a) = subsequenceGrowth a := by
  simpa using exponent_eq (x := 7/4) (by norm_num) (by norm_num) hf ha
