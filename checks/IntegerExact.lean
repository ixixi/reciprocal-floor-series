module

import ReciprocalFloorSeries.IntegerExact

/-! Independent checks for the integer-base comparison. -/
open ReciprocalFloorSeries Filter
open scoped ENNReal

-- The first series of the introduction, written without a floor.
example : exponent (∑' n : ℕ, 1 / (3:ℝ) ^ (3^(n+1) : ℕ)) = 3 := by
  simpa using integer_base_ones_tsum (b := 3) (by decide)

-- The base need not be prime, even for a rational coefficient alphabet.
example : exponent (series 6 (fun _ ↦ -(2/3))) = 3 :=
  integer_base_full (b := 6) (by decide) Set.finite_range_const
    (Eventually.of_forall fun _ ↦ by norm_num)

-- Retain exactly the even indices.
private def evenLetters (n : ℕ) : ℚ := if n % 2 = 0 then 1 else 0

example : exponent (series 4 evenLetters) = 9 := by
  apply integer_base_isolated (b := 4) (by decide)
  · refine (Set.finite_singleton 0 |>.insert 1).subset ?_
    rintro _ ⟨n,rfl⟩
    unfold evenLetters; split <;> simp
  · refine Eventually.of_forall fun n ↦ ?_
    simp [evenLetters]
    omega
  · have ht : Tendsto (fun n : ℕ ↦ 2*n+1) atTop atTop :=
      tendsto_atTop_mono (f := id) (fun n ↦ by change n ≤ 2*n+1; omega) tendsto_id
    apply ht.frequently
    exact (Eventually.of_forall fun n ↦ by simp [evenLetters]).frequently

-- The support hypothesis remains explicit when gaps diverge.
example (a : ℕ → ℚ) (hf : (Set.range a).Finite) (ha : ∃ᶠ n in atTop, a n ≠ 0)
    (hg : Tendsto (retainedGap a) atTop atTop) : exponent (series 2 a) = ∞ :=
  integer_base_unbounded_gaps (b := 2) (by decide) hf ha
    fun k ↦ (hg.eventually (eventually_ge_atTop k)).frequently

#print exponent
#print weight
#print series
#print retained
#print retainedGap
#print integerGrowth

#check integer_base_exact
#print axioms integer_base_exact

#check integer_base_gap
#print axioms integer_base_gap

#check integer_base_unbounded_gaps
#print axioms integer_base_unbounded_gaps

#check integer_base_gap_one
#print axioms integer_base_gap_one

#check integer_base_gap_two
#print axioms integer_base_gap_two

#check integer_base_ones
#print axioms integer_base_ones

#check integer_base_full
#print axioms integer_base_full

#check integer_base_isolated
#print axioms integer_base_isolated

#check integer_base_sparse
#print axioms integer_base_sparse

#check integer_base_ones_tsum
#print axioms integer_base_ones_tsum
