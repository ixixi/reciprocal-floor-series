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

example : Family.PrefixEstimate ((1001:ℝ) / 1000) := by
  simpa using prefix_estimate_rat (x := 1001/1000) (by norm_num) (by norm_num)

-- Every row is nonzero in this example.
example : AlgebraicIndependent (algebraicClosure ℚ ℂ)
    (fun i : Fin 1 => (Family.sums (3/2) (fun _ _ => 1) i : ℂ)) := by
  have h : Family.Detects (fun _ (_ : Fin 1) => 1) := by
    intro d hd
    have hn : d 0 ≠ 0 := fun h0 => hd (funext fun i => by
      rw [Subsingleton.elim i 0]; exact h0)
    exact (Eventually.of_forall fun _ => by simpa using hn).frequently
  simpa using algebraic_independence (x := 3/2) (by norm_num) (by norm_num)
    Set.finite_range_const h

example {r : ℕ} (a : ℕ → Fin r → ℚ) (hf : (Set.range a).Finite) (hd : Family.Detects a) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => (Family.sums (7/4) a i : ℂ)) := by
  simpa using algebraic_independence (x := 7/4) (by norm_num) (by norm_num) hf hd

example : PowerSeparation ((3:ℝ)/2) := by
  simpa using power_separation_rat (x := 3/2) (by norm_num) (by norm_num)

example : exponent (series (3/2) (deletions Set.univ 2)) = 18 := by
  convert deletion_exponent (x := 3/2) (by norm_num) (by norm_num) Set.infinite_univ 2 using 1 <;>
    norm_num

example (i : Fin 2) : exponent (Family.sums (3/2) (residueRows 2) i) = 8 := by
  convert residue_exponent (x := 3/2) (by norm_num) (by norm_num) i using 1 <;> norm_num

example : exponent (∑ i, Family.sums (3/2) (residueRows 2) i) = 2 := by
  simpa using residue_sum_exponent (x := 3/2) (by norm_num) (by norm_num) (by decide : 0 < 2)

example : exponent (series (3/2) (template (1/4))) = 8 := by
  have hi (n : ℕ) : shift3^[n] (1/4) = 1/4 ∨ shift3^[n] (1/4) = 3/4 := by
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with h|h <;> rw [h] <;> norm_num [shift3,max_def,min_def]
  have hm (n : ℕ) : 1/4 ≤ shift3^[n] (1/4) := by
    rcases hi n with h|h
    · rw [h]
    · rw [h]; norm_num
  convert template_exponent (x := 3/2) (by norm_num) (by norm_num)
    (by norm_num : (0:ℝ) < 1/4) quarter_mem_cantorSet hm using 1 <;> norm_num
