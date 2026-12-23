module

public import FloorAdelic.Prefix
public import ReciprocalFloorSeries.Sparse
public import ReciprocalFloorSeries.IntegerIndependent

/-! A linear combination that eventually annihilates the rows is a finite
rational sum. This direction also holds for irrational real bases. -/

@[expose] public section
noncomputable section

namespace FloorAdelic
open ReciprocalFloorSeries ReciprocalFloorSeries.Family
open MvPolynomial Filter Finset
open scoped Topology

variable {r : ℕ} {a : ℕ → Fin r → ℚ}

theorem rational_combination {x : ℝ} (hx : 1 < x) (hf : (Set.range a).Finite)
    {c : Fin r → ℚ} (hc : ∀ᶠ n in atTop, ∑ i, c i * a n i = 0) :
    ∃ q : ℚ, ∑ i, (c i : ℝ) * sums x a i = q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  let v (n : ℕ) := ∑ i, (c i : ℝ) * partialSums x a n i
  have hs (n : ℕ) (hn : N ≤ n) : v (n+1) = v n := by
    have he : ∑ i, (c i : ℝ) * a n i = 0 := by exact_mod_cast hN n hn
    simp only [v, partialSums, Bounds.truncation, sum_range_succ, mul_add,
      sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, he, zero_mul, add_zero]
  have hv : ∀ᶠ n in atTop, v n = v N := by
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hs n hn).trans ih
  have ht : Tendsto v atTop (𝓝 (∑ i, (c i : ℝ) * sums x a i)) :=
    tendsto_finsetSum _ fun i _ =>
      (tendsto_pi_nhds.mp (partial_tendsto hx hf) i).const_mul _
  have he := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (show (fun _ ↦ v N) =ᶠ[atTop] v from EventuallyEq.symm hv))
  refine ⟨∑ i, c i * ∑ j ∈ range N, a j i *
    (⌊x ^ (3 ^ (j+1) : ℕ)⌋₊ : ℚ)⁻¹, ?_⟩
  rw [he]
  simp [v,partialSums,Bounds.truncation,weight]

theorem detects_of_independent {x : ℝ} (hx : 1 < x) (hf : (Set.range a).Finite)
    (hi : AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i ↦ (sums x a i : ℂ))) :
    Detects a := by
  intro c hc
  by_contra h
  rw [not_frequently] at h
  obtain ⟨q,hq⟩ := rational_combination hx hf (c := c) (by simpa using h)
  let P : MvPolynomial (Fin r) ℚ := ∑ i, C (c i) * X i
  have hind : AlgebraicIndependent ℚ (fun i ↦ (sums x a i : ℂ)) :=
    hi.restrictScalars (FaithfulSMul.algebraMap_injective ℚ _)
  have he : P = C q := by
    apply hind
    simp [P]
    exact_mod_cast hq
  have hz := congrArg (eval (fun _ ↦ (0 : ℚ))) he
  simp [P] at hz
  apply hc
  funext i
  have ht := congrArg (eval (fun j ↦ if j = i then (1:ℚ) else 0)) he
  simpa [P,← hz] using ht

/-- The nonintegral case of the floor-series criterion. -/
theorem algebraic_independence_iff {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1)
    (hf : (Set.range a).Finite) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i ↦ (sums x a i : ℂ)) ↔ Detects a :=
  ⟨detects_of_independent (by exact_mod_cast hx) hf, algebraic_independence hx hb hf⟩

/-- Recurrent rows characterize algebraic independence for every rational base above one. -/
theorem rational_independence_iff {x : ℚ} (hx : 1 < x) (hf : (Set.range a).Finite) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i ↦ (sums x a i : ℂ)) ↔ Detects a := by
  by_cases hb : x.den = 1
  · have he : (x : ℝ) = (x.num.natAbs : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos
        (Int.cast_pos.mpr (Rat.num_pos.mpr (zero_lt_one.trans hx))), Rat.cast_def, hb,
        Nat.cast_one, div_one]
    have h : (1 : ℝ) < x.num.natAbs := by rw [← he]; exact_mod_cast hx
    rw [he]
    exact integer_floor_independence_iff (by exact_mod_cast h) hf
  · exact algebraic_independence_iff hx hb hf

/-- The sparse case of Theorem 1.2, including irrational and integral bases. -/
theorem sparse_independence_iff {x : ℝ} (hx : 1 < x) (hf : (Set.range a).Finite)
    (hs : Sparse a) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i ↦ (sums x a i : ℂ)) ↔ Detects a :=
  ⟨detects_of_independent hx hf, fun ha ↦ independent_sparse hx hf ha hs⟩

end FloorAdelic
