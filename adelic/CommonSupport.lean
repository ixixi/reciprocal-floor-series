module

public import ReciprocalFloorSeries.IntegerIndependent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Two recurrent rows with identical digit supports in bases B ≥ 3. -/

public section
open Filter

namespace FloorAdelic

/-- The coefficient sequences are nonzero on the same indices, and their sums
are algebraically independent. The independence holds even for B = 2. -/
theorem common_support {B d : ℕ} (hB : 1 < B) (hd : 1 < d)
    {a : ℕ → Fin 2 → ℚ} (h : ∀ n, a n = ![1, 1] ∨ a n = ![1, 2])
    (h₁ : ∃ᶠ n in atTop, a n = ![1, 1]) (h₂ : ∃ᶠ n in atTop, a n = ![1, 2]) :
    (∀ n i, a n i ≠ 0) ∧
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => ((∑' n : ℕ, (a n i : ℝ) / (B:ℝ)^(d^(n+1)) : ℝ) : ℂ)) := by
  constructor
  · intro n i
    rcases h n with hn | hn <;> rw [hn] <;> fin_cases i <;> norm_num
  have hf : (Set.range a).Finite := by
    refine (Set.Finite.insert (![1, 1] : Fin 2 → ℚ)
      (Set.finite_singleton (![1, 2] : Fin 2 → ℚ))).subset ?_
    rintro _ ⟨n,rfl⟩
    exact h n
  apply (ReciprocalFloorSeries.Family.integer_independence_iff hB hd hf).mpr
  intro c hc
  by_cases hsum : c 0 + c 1 = 0
  · refine h₂.mono ?_
    intro n hn
    rw [hn, Fin.sum_univ_two]
    have hnz : c 0 + c 1 * 2 ≠ 0 := by
      intro he
      apply hc
      funext i
      fin_cases i
      · change c 0 = 0
        linarith
      · change c 1 = 0
        linarith
    simpa using hnz
  · refine h₁.mono ?_
    intro n hn
    rw [hn, Fin.sum_univ_two]
    simpa using hsum

end FloorAdelic

#print axioms FloorAdelic.common_support
