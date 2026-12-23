module

public import ReciprocalFloorSeries.IntegerGap

/-! Algebraic independence for integer bases and arbitrary integral lacunarity. -/

@[expose] public noncomputable section
namespace ReciprocalFloorSeries.Family
open MvPolynomial Finset Filter Lacunary
open scoped Topology

variable {B d r : ℕ} {a : ℕ → Fin r → ℚ}

/-- Integer-base lacunary series with rational vector coefficients. -/
def integerSums (B d : ℕ) (a : ℕ → Fin r → ℚ) (i : Fin r) : ℝ :=
  ∑' n : ℕ, (a n i : ℝ) / (B : ℝ)^(d^(n+1))

private def cutoff (B d : ℕ) (a : ℕ → Fin r → ℚ) (N : ℕ) (i : Fin r) : ℝ :=
  ∑ n ∈ range N, (a n i : ℝ) / (B : ℝ)^(d^(n+1))

private theorem cutoff_tendsto (hB : 1 < B) (hd : 1 < d) (hf : (Set.range a).Finite) :
    Tendsto (cutoff B d a) atTop (𝓝 (integerSums B d a)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h : (1 : ℝ) < B := by exact_mod_cast hB
  have hb := zero_lt_one.trans h
  obtain ⟨M,hM⟩ := (hf.image fun v : Fin r → ℚ => |(v i : ℝ)|).bddAbove
  have hs : Summable (fun n : ℕ => (a n i : ℝ) / (B : ℝ)^(d^(n+1))) := by
    apply Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h)).mul_left M)
    intro n
    have hc : |(a n i : ℝ)| ≤ M := hM ⟨a n, Set.mem_range_self n, rfl⟩
    rw [Real.norm_eq_abs, abs_div,abs_of_pos (by positivity : 0 < (B : ℝ)^(d^(n+1))),
      inv_pow, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hc (by positivity)).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hc) (by positivity)
        (pow_le_pow_right₀ h.le ((Nat.le_succ n).trans (Nat.lt_pow_self hd).le)))
  exact hs.hasSum.tendsto_sum_nat

private theorem cutoff_eval (B d : ℕ) (a : ℕ → Fin r → ℚ) (N : ℕ)
    (p : MvPolynomial (Fin r) ℚ) :
    (word d a N p).eval₂ (algebraMap ℚ ℝ) (B : ℝ)⁻¹ = aeval (cutoff B d a N) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp [Polynomial.eval₂_add,hp,hq]
  | mul_X p i ih =>
    rw [map_mul,map_mul,Polynomial.eval₂_mul,ih,aeval_X,
      show word d a N (X i) = block d a N i from aeval_X _ _,block,Polynomial.eval₂_finsetSum]
    simp [cutoff,Polynomial.eval₂_mul,Polynomial.eval₂_pow,inv_pow,div_eq_mul_inv]

theorem integer_independent (hB : 1 < B) (hd : 1 < d) (hf : (Set.range a).Finite)
    (ha : Detects a) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => (integerSums B d a i : ℂ)) := by
  have hi : AlgebraicIndependent ℚ (integerSums B d a) := by
    rw [algebraicIndependent_iff]
    intro p hp
    by_contra hne
    apply nonvanishing hB hd hf ha p hne
    simp_rw [cutoff_eval]
    rw [← hp]
    exact ((continuous_aeval p).tendsto _).comp (cutoff_tendsto hB hd hf)
  exact (hi.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) (FaithfulSMul.algebraMap_injective ℝ ℂ)
    ).extendScalars (algebraicClosure ℚ ℂ)

private theorem rational_combination (hB : 1 < B) (hd : 1 < d) (hf : (Set.range a).Finite)
    {c : Fin r → ℚ} (hc : ∀ᶠ n in atTop, ∑ i, c i * a n i = 0) :
    ∃ q : ℚ, ∑ i, (c i : ℝ) * integerSums B d a i = q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hc
  let v (n : ℕ) := ∑ i, (c i : ℝ) * cutoff B d a n i
  have hs (n : ℕ) (hn : N ≤ n) : v (n+1) = v n := by
    have he : ∑ i, (c i : ℝ) * a n i = 0 := by exact_mod_cast hN n hn
    simp only [v, cutoff, div_eq_mul_inv, sum_range_succ, mul_add,
      sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, he, zero_mul, add_zero]
  have hv : ∀ᶠ n in atTop, v n = v N := by
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih => exact (hs n hn).trans ih
  have ht : Tendsto v atTop (𝓝 (∑ i, (c i : ℝ) * integerSums B d a i)) :=
    tendsto_finsetSum _ fun i _ =>
      (tendsto_pi_nhds.mp (cutoff_tendsto hB hd hf) i).const_mul _
  have he := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (show (fun _ ↦ v N) =ᶠ[atTop] v from EventuallyEq.symm hv))
  refine ⟨∑ i, c i * ∑ j ∈ range N, a j i / (B : ℚ)^(d^(j+1)), ?_⟩
  rw [he]
  simp [v,cutoff]

/-- The recurrent-row criterion for any integer base and exponent ratio. -/
theorem integer_independence_iff (hB : 1 < B) (hd : 1 < d) (hf : (Set.range a).Finite) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => (integerSums B d a i : ℂ)) ↔
      Detects a := by
  refine ⟨fun hi c hc => ?_,integer_independent hB hd hf⟩
  by_contra h
  rw [not_frequently] at h
  obtain ⟨q,hq⟩ := rational_combination hB hd hf (c := c) (by simpa using h)
  let P : MvPolynomial (Fin r) ℚ := ∑ i, C (c i) * X i
  have hind : AlgebraicIndependent ℚ (fun i ↦ (integerSums B d a i : ℂ)) :=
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

theorem integerSums_eq_sums (B : ℕ) (a : ℕ → Fin r → ℚ) :
    integerSums B 3 a = sums (B : ℝ) a := by
  funext i
  unfold integerSums sums series
  refine tsum_congr fun n => ?_
  unfold weight
  rw [← Nat.cast_pow, Nat.floor_natCast, div_eq_mul_inv]

/-- The integer case of the floor-series criterion. -/
theorem integer_floor_independence_iff (hB : 1 < B) (hf : (Set.range a).Finite) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => (sums (B : ℝ) a i : ℂ)) ↔
      Detects a := by
  rw [← integerSums_eq_sums]
  exact integer_independence_iff hB (by decide : 1 < 3) hf

end ReciprocalFloorSeries.Family
