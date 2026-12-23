module

public import FloorAdelic.SharpCut
public import FloorAdelic.SharpOrder

/-! Sufficient lookahead for polynomial tests on finite alphabets. -/

@[expose] public section
noncomputable section

namespace FloorAdelic
open Projection Approx MvPolynomial Finset FloorRigidity FloorRigidity.Relation Filter Real
open ReciprocalFloorSeries ReciprocalFloorSeries.Bounds ReciprocalFloorSeries.Family
open scoped Classical
attribute [local instance] cubicWeights

namespace Homogeneous

theorem sharp_translation (r D : ℕ) {B M : ℕ} (hB : 0 < B) (hk : B ≤ M) :
    TranslationBound r D B M (3^(B-1) * (if r = 1 then D else D + D/3)) := by
  intro Q hQ c hD
  by_cases hn : ∃ x : Fin M → ℚ, (∀ i, B ≤ i.val → x i = 0) ∧
      evalZ x (bind₁ (letterForms M c) Q) ≠ 0
  · by_cases hr : r = 1
    · subst r
      rw [ite_eq_left rfl]
      have he : letterForms M c = fun _ : Fin 1 ↦ ∑ i : Fin M, C (c i 0) * X i := by
        funext i
        rw [Subsingleton.elim i 0]
        rfl
      obtain ⟨F,hF,h⟩ := sharp_order_scalar hB hk (a := fun i : Fin M ↦ c i 0)
        hQ (by rw [he]) hn
      exact ⟨F,hF,fun _ ↦ h⟩
    rw [ite_eq_right hr]
    obtain ⟨F,hF,h⟩ := sharp_order hB hk hD hn
    exact ⟨F,hF,fun _ ↦ h⟩
  obtain ⟨F,hF⟩ := exists_clearsForm hD
  exact ⟨F,hF,fun h ↦ (hn h).elim⟩

end Homogeneous

open Homogeneous

/-- The threshold for the prefix index may depend on the polynomial, alphabet
and prefactor. The lookahead depends only on the dimension and degree. -/
theorem sharp_prefix_estimate {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1)
    {r D L : ℕ} (hL : (if r = 1 then D else D + D/3) < 3^(L+1))
    {S : Set (Fin r → ℚ)} (hS : S.Finite) {P : MvPolynomial (Fin r) ℚ}
    (hD : P.totalDegree ≤ D) (K : ℝ) :
    ∀ᶠ n in atTop, ∀ a : ℕ → Fin r → ℚ, (∀ j < n+L, a j ∈ S) →
      |aeval (partialSums (x:ℝ) a (n+L)) P| ≤ K / height x (n+L) →
      aeval (partialSums (x:ℝ) a n) P = 0 := by
  obtain ⟨A,hA⟩ := base_of_rat hx hb
  rw [← hA]
  obtain ⟨d,hd',hd⟩ := encoding hS
  obtain ⟨h,w,hh,hw⟩ := reads_at_degree hd' hD
  obtain ⟨M,hm⟩ := bound_letters A hS d
  let t := Fintype.card (Word r D)
  let e : Fin t ≃ Word r D := (Fintype.equivFin _).symm
  obtain ⟨B,hB,hgap⟩ := past_length hL ((t:ℝ) * ↑(M*D : ℕ))
  exact sharp_prefix_bound A hS P K (e := e) hd hw hh hm
    (sharp_translation r D hB (Nat.le_add_right B L)) hgap

end FloorAdelic
