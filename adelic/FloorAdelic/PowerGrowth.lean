module

public import FloorAdelic.PowerWindows
public import FloorAdelic.GeneralFloors
public import FloorRigidity.MixedGrowth

/-! The single-polynomial growth law following Lemma 2.3. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.GeneralWeights

open FloorRigidity Filter MvPolynomial Real
open scoped Topology

/-- The polynomial is eventually nonzero and its logarithmic growth,
normalized by log x, is the X-degree after substitution. -/
theorem polynomial_growth {J : ℕ} [Powers J] (A : Base)
    (hd : Function.Injective (orders J)) (P : Poly J) (hne : P ≠ 0) :
    (∀ᶠ m in atTop, eval (sample J (A.X m)) P ≠ 0) ∧
    Tendsto (fun m ↦ log |(eval (sample J (A.X m)) P : ℝ)| / log (A.X m : ℝ))
      atTop (𝓝 ((substituteErrors J P).degreeOf none : ℝ)) := by
  refine ⟨powers_ne A hd (orders_pos J) _ hne, ?_⟩
  have h := Mixed.log_growth A hd (orders_pos J)
    (P := fun _ ↦ P) (fun _ ↦ hne) (D := P.totalDegree) (fun _ ↦ le_rfl)
    (fun _ ↦ tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have h₁ := (h.div_const (rate A)).add_const ((substituteErrors J P).degreeOf none : ℝ)
  rw [zero_div, zero_add] at h₁
  refine h₁.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
  have hr : rate A ≠ 0 := A.rate_pos.ne'
  have hm' := (Nat.cast_pos.mpr hm : (0:ℝ) < m).ne'
  have hx : log (A.X m : ℝ) = rate A * m := by
    simp [Base.X, rate, log_pow, mul_comm]
  change (log |(eval (sample J (A.X m)) P : ℝ)| -
    ((substituteErrors J P).degreeOf none : ℝ) * log (A.X m : ℝ)) / m / rate A +
    ((substituteErrors J P).degreeOf none : ℝ) = _
  rw [hx]
  field_simp
  ring

end FloorAdelic.GeneralWeights
