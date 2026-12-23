module

public import ReciprocalFloorSeries.Family

/-! If every polynomial relation at the limit holds at all sufficiently
long prefixes, then the limit has no nontrivial relation. The proof uses
repeated division by the parameter along each recurrent line. -/

@[expose] public section
noncomputable section
open Filter MvPolynomial Finset
open scoped Topology

namespace ReciprocalFloorSeries.Family

variable {r : ℕ} {A : ℝ} {a : ℕ → Fin r → ℚ}

def Stable (A : ℝ) (a : ℕ → Fin r → ℚ) : Prop :=
  ∀ P : MvPolynomial (Fin r) ℚ, aeval (sums A a) P = 0 →
    ∀ᶠ n in atTop, aeval (partialSums A a n) P = 0

theorem line_expansion (P : MvPolynomial (Fin r) ℚ) (v : Fin r → ℚ) :
    ∃ (N : ℕ) (c : ℕ → MvPolynomial (Fin r) ℚ), ∀ (x : Fin r → ℝ) (t : ℝ),
      aeval (fun i => x i + t * v i) P = ∑ j ∈ range N, aeval x (c j) * t^j := by
  have aux (p : MvPolynomial (Fin r) ℚ) :
      ∃ q : Polynomial (MvPolynomial (Fin r) ℚ), ∀ (x : Fin r → ℝ) (t : ℝ),
        aeval (fun i => x i + t * v i) p =
          q.eval₂ (aeval x).toRingHom t := by
    induction p using MvPolynomial.induction_on with
    | C d => exact ⟨Polynomial.C (C d), by simp⟩
    | add p q hp hq =>
      obtain ⟨f,hf⟩ := hp
      obtain ⟨g,hg⟩ := hq
      exact ⟨f+g, by simp [Polynomial.eval₂_add, hf, hg]⟩
    | mul_X p i hp =>
      obtain ⟨f,hf⟩ := hp
      refine ⟨f * (Polynomial.C (X i) + Polynomial.X * Polynomial.C (C (v i))), ?_⟩
      intro x t
      simp [Polynomial.eval₂_mul, Polynomial.eval₂_add, hf]
      exact Or.inl (mul_comm _ _)
  obtain ⟨q,hq⟩ := aux P
  exact ⟨q.natDegree+1,q.coeff,fun x t => (hq x t).trans (Polynomial.eval₂_eq_sum_range _ _)⟩

private theorem divide_line {x : Fin r → ℝ} {u : ℕ → Fin r → ℝ} {w : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 x)) (hw : Tendsto w atTop (𝓝 0)) (hne : ∀ n, w n ≠ 0)
    (h : ∀ P : MvPolynomial (Fin r) ℚ, aeval x P = 0 → ∀ᶠ n in atTop, aeval (u n) P = 0)
    (N : ℕ) (c : ℕ → MvPolynomial (Fin r) ℚ)
    (hz : ∃ᶠ n in atTop, ∑ j ∈ range N, aeval (u n) (c j) * w n ^ j = 0) (s : ℝ) :
    ∑ j ∈ range N, aeval x (c j) * s ^ j = 0 := by
  induction N generalizing c with
  | zero => simp
  | succ N ih =>
    have split_sum (y : Fin r → ℝ) (t : ℝ) :
        ∑ j ∈ range (N+1), aeval y (c j) * t ^ j =
          (∑ j ∈ range N, aeval y (c (j+1)) * t ^ j) * t + aeval y (c 0) := by
      rw [sum_range_succ', sum_mul]
      simp [pow_succ, mul_assoc]
    have ht : Tendsto (fun n => ∑ j ∈ range (N+1), aeval (u n) (c j) * w n ^ j)
        atTop (𝓝 (∑ j ∈ range (N+1), aeval x (c j) * (0:ℝ) ^ j)) :=
      tendsto_finsetSum _ fun i _ => (((continuous_aeval (c i)).tendsto _).comp hu).mul (hw.pow i)
    have hc : aeval x (c 0) = 0 := by
      simpa only [split_sum, mul_zero, zero_add] using
        tendsto_nhds_unique_of_frequently_eq ht tendsto_const_nhds hz
    rw [split_sum, hc, add_zero, ih (fun i => c (i+1)) ?_, zero_mul]
    refine (hz.and_eventually (h _ hc)).mono fun n hn => ?_
    have he := hn.1
    rw [split_sum, hn.2, add_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (hne n)

theorem independent_of_stable (hA : 1 < A) (hf : (Set.range a).Finite)
    (ha : Detects a) (hs : Stable A a) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => (sums A a i : ℂ)) := by
  have hi : AlgebraicIndependent ℚ (sums A a) := by
    apply independent_of_translates hf ha
    intro P hP v hv s
    obtain ⟨N,c,hc⟩ := line_expansion P v
    have hw : Tendsto (weight A) atTop (𝓝 0) := (Bounds.weight_summable hA).tendsto_atTop_zero
    have hn (n : ℕ) : weight A n ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Bounds.denom_pos hA n).ne')
    have he : translate (sums A a) v s = fun i => sums A a i + (s : ℝ) * v i := by
      funext i; simp [translate]
    rw [he, hc]
    apply divide_line (partial_tendsto hA hf) hw hn hs
    refine (hv.and_eventually ((tendsto_add_atTop_nat 1).eventually (hs P hP))).mono
      fun n h => ?_
    have hn' : partialSums A a (n+1) = fun i => partialSums A a n i + weight A n * v i := by
      funext i
      simp [partialSums, Bounds.truncation, sum_range_succ, h.1, mul_comm]
    rw [← hc, ← hn']
    exact h.2
  exact (hi.map' (f := IsScalarTower.toAlgHom ℚ ℝ ℂ) (FaithfulSMul.algebraMap_injective ℝ ℂ)
    ).extendScalars (algebraicClosure ℚ ℂ)

theorem independent_of_prefix (hA : 1 < A) (hp : PrefixEstimate A)
    (hf : (Set.range a).Finite) (ha : Detects a) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => (sums A a i : ℂ)) := by
  apply independent_of_stable hA hf ha
  intro P hP
  obtain ⟨B,_,hB⟩ := prefix_error hA hf P
  obtain ⟨L,hL⟩ := hp _ _ hf P B
  filter_upwards [hL] with n hn
  exact hn a (fun _ _ => Set.mem_range_self _) (by simpa [hP] using hB (n+L))

end ReciprocalFloorSeries.Family
