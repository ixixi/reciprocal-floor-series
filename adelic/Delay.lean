module

public import ReciprocalFloorSeries.Family

/-! Why the polynomial test needs a look-ahead, even for a binary alphabet. -/

public section
open Filter MvPolynomial
open ReciprocalFloorSeries ReciprocalFloorSeries.Family ReciprocalFloorSeries.Bounds

namespace FloorAdelic

/-- The word of length n+1 consisting of n zeros followed by one. -/
def lastOne (n i : ℕ) (_ : Fin 1) : ℚ := if i = n then 1 else 0

theorem lastOne_mem (n i : ℕ) : lastOne n i ∈ ({0, 1} : Set (Fin 1 → ℚ)) := by
  by_cases h : i = n
  · exact Or.inr (show lastOne n i = 1 from funext fun _ => ite_eq_left h)
  · exact Or.inl (show lastOne n i = 0 from funext fun _ => ite_eq_right h)

/-- The value is positive, but for every C > 0 it eventually lies below
C divided by the next height. This works for every real base A > 1. -/
theorem delay_needed {A C : ℝ} (hA : 1 < A) (hC : 0 < C) :
    ∀ᶠ n in atTop,
      let v := aeval (partialSums A (lastOne n) (n+1)) ((X 0 : MvPolynomial (Fin 1) ℚ)^4)
      0 < v ∧ |v| < C / height A (n+1) := by
  filter_upwards [(height_tendsto hA).eventually (eventually_gt_atTop (16 / C))] with n hn
  have hv : aeval (partialSums A (lastOne n) (n+1)) ((X 0 : MvPolynomial (Fin 1) ℚ)^4) =
      weight A n ^ 4 := by
    rw [map_pow, aeval_X]
    congr 1
    unfold partialSums truncation
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr (Nat.lt_succ_self n))]
    · simp [lastOne]
    · intro i _ hi
      simp [lastOne, hi]
  have hp : 0 < height A n := zero_lt_one.trans_le (height_one hA n)
  have hw : 0 < weight A n := lt_of_lt_of_le (one_div_pos.mpr hp) (weights hA n).1
  have he : height A (n+1) = height A n ^ 3 := by
    unfold height
    rw [pow_succ (3 : ℕ) (n+1), pow_mul]
  have hlt : 16 < C * height A n := by
    rw [mul_comm]
    exact (div_lt_iff₀ hC).mp hn
  dsimp only
  rw [hv, abs_of_pos (pow_pos hw _), he]
  refine ⟨pow_pos hw _, lt_of_le_of_lt (pow_le_pow_left₀ hw.le (weights hA n).2 4) ?_⟩
  rw [div_pow, div_lt_div_iff₀ (pow_pos hp _) (pow_pos hp _)]
  calc
    (2 : ℝ)^4 * height A n ^ 3 = 16 * height A n ^ 3 := by norm_num
    _ < C * height A n * height A n ^ 3 := mul_lt_mul_of_pos_right hlt (pow_pos hp _)
    _ = C * height A n ^ 4 := by ring

end FloorAdelic

#print axioms FloorAdelic.lastOne_mem
#print axioms FloorAdelic.delay_needed
