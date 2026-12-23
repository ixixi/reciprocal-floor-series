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
/-- A missing middle digit does not prevent subtraction. -/
example : (8 : ℝ) ∈ Window.digits (fun i => if i = 1 then 0 else 1) 3 := by
  norm_num [Window.digits]

example : ¬Window.Separation 2 := by
  intro h
  have ha : ∃ᶠ _ : ℕ in atTop, (1 : ℚ) ≠ 0 :=
    (Eventually.of_forall fun _ => one_ne_zero).frequently
  have he := exponent_eq_of_separation (by norm_num : (1:ℝ) < 2) h Set.finite_range_const ha
  rw [← growth_eq_subsequence ha] at he
  exact (show growth (fun _ => 1) < exponent (series 2 (fun _ => 1)) by
    simpa using integer_base_strict (b := 2) (by decide)).ne he.symm

example (a : ℕ → Fin 2 → ℚ) (hf : (Set.range a).Finite)
    (ha : Family.Detects a) (hs : Family.Sparse a) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => (series (3/2) (fun n => a n i) : ℂ)) :=
  Family.independent_sparse (by norm_num : (1:ℝ) < 3/2) hf ha hs

example : ¬Family.Sparse (fun _ _ => 1 : ℕ → Fin 1 → ℚ) := by
  intro h
  obtain ⟨n,hn⟩ := (h 1).exists
  have hne : (fun _ : Fin 1 => (1 : ℚ)) ≠ 0 := by
    intro he
    simpa using congrFun he 0
  exact hne (hn hne 0 (by decide))
