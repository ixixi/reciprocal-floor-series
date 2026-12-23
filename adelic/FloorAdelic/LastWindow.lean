module

public import FloorAdelic.Forward

/-! An upper bound gained by looking ahead must pay for every
independent coordinate. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Projection
open FloorRigidity FloorRigidity.Relation MvPolynomial Finset Filter Real
open scoped Classical

variable {A : Base} {J N s : ℕ} {T : Set ℕ} {c t : ℝ}
    {z : ℕ → Fin s → ℤ} {g : Fin s → Form J}
attribute [local instance] cubicWeights

theorem gain_bound (ht : T.Infinite) (hz : IndependentOn A J T z)
    (hb : Height A T z c)
    {i : Fin s} {d : ℤ} (hd : d ≠ 0)
    (he : Low none N (X none ^ N * C d - shift J 1 (g i)))
    (hs : ∀ᶠ m in atTop, m ∈ T →
      |(value A g z m : ℝ)| ≤ exp (((N:ℝ) + c - t) * rate A * m)) :
    t ≤ s * c := by
  let p : Form J := X none ^ N * C d
  have hn : (C d : Form J) ≠ 0 := by simpa using hd
  have hp : p ≠ 0 := mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) hn
  have hdeg : p.degreeOf none = N := by
    unfold p
    rw [degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hn,
      degreeOf_X_self_pow, degreeOf_C, add_zero]
  change Low none N (p - shift J 1 (g i)) at he
  have hgd : (shift J 1 (g i)).degreeOf none = N ∧ shift J 1 (g i) ≠ 0 := by
    rcases he with h|h
    · rw [← sub_eq_zero.mp h]
      exact ⟨hdeg,hp⟩
    · have h' : (-(p - shift J 1 (g i))).degreeOf none < p.degreeOf none := by
        rw [degreeOf_neg,hdeg]
        exact h
      have h'' := degreeOf_add_eq_of_degreeOf_lt h'
      rw [show p + -(p - shift J 1 (g i)) = shift J 1 (g i) by ring] at h''
      refine ⟨h''.trans hdeg,fun hz ↦ ?_⟩
      rw [hz,degreeOf_zero] at h''
      omega
  have hi : g i ≠ 0 := fun h ↦ hgd.2 (by rw [h,map_zero])
  obtain ⟨F,hF,hT⟩ := filter_on ht
  have hu : Budget A F z c := by
    intro δ hδ
    have hr : 0 < rate A := A.rate_pos
    filter_upwards [hT, (hb _ (div_pos hδ hr)).filter_mono hF] with m hm h i
    refine (h hm i).trans_eq ?_
    rw [show log (A.X m : ℝ) = (m:ℝ) * rate A by simp [rate,Base.X,log_pow]]
    field_simp
  have hw := independent_weight (G := g) hF hT hz hu
    (slope_of_exp (t := ((N:ℝ) + c - t) * rate A)
      ((hT.and (hs.filter_mono hF)).mono fun _ h ↦ h.2 h.1)) hi
  rw [← Relation.shift_one,hgd.1] at hw
  have h := le_of_mul_le_mul_right hw (show 0 < rate A from A.rate_pos)
  linarith

end FloorAdelic.Projection
