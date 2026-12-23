module

public import FloorAdelic.SharpTranslation
public import FloorAdelic.SharpOrderDefs

/-! Apply the graph bound to a polynomial row that survives after
zeroing the final segment of the window. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Projection MvPolynomial Finset FloorRigidity FloorRigidity.Relation Filter Real
open scoped Classical
attribute [local instance] cubicWeights

variable {r D t s B M R : ℕ} {e : Fin t ≃ Word r D} {A : Base}
  {T : Set ℕ} {c : ℕ → Fin r → ℤ} {v : ℕ → ℕ → Option (Fin r) → ℤ}
  {z : ℕ → Fin s → ℤ} {b K : ℝ}

theorem denom_original (A : Base) (m : ℕ) (i : Fin M) :
    original M (A.X m) (some i.castSucc) = (denom A i m : ℚ) := by
  change (⌊A.X m ^ (3^i.val:ℕ)⌋ : ℚ) = _
  simp only [denom,move,Base.X,pow_mul]

theorem clears_at_end (hc : Chain A T M c v) {m : ℕ} (hm : m ∈ T)
    {H : Fin s → MvPolynomial (Fin M) ℤ} {F : Fin s → Form M}
    (hF : ∀ j, ClearsForm D (H j) (F j)) :
    value A F z m =
      segmentDenom A M m ^ D * weighted H (z m) (segmentPoint A M M m) := by
  have hne (i : Fin M) : original M (A.X m) (some i.castSucc) ≠ 0 := by
    rw [denom_original]
    exact_mod_cast (hc i i.isLt m hm).1
  have hp : (∏ i : Fin M, original M (A.X m) (some i.castSucc) ^ D) =
      segmentDenom A M m ^ D := by
    simp only [denom_original,prod_pow]
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ (denom A i m : ℚ))]
    rfl
  have hx : (fun i : Fin M ↦ (original M (A.X m) (some i.castSucc))⁻¹) =
      segmentPoint A M M m := by
    funext i
    rw [denom_original,segmentPoint,ite_eq_left i.isLt]
  simp only [value,weighted,fun j ↦ hF j _ hne,hp,hx,mul_sum]
  exact sum_congr rfl fun j _ ↦ mul_left_comm _ _ _

/-- A loss R in degree and a bounded prefactor cost at most R+1
in the gain estimate. The extra unit is absorbed by the choice of B. -/
theorem sharp_gain (ht : T.Infinite) (hz : IndependentOn A M T z)
    (hb : Height A T z b) {g : Fin s → Form M} {j : Fin s}
    (hj : g j ≠ 0) (hd : cost D M ≤ (shift M 1 (g j)).degreeOf none + R)
    (hs : ∀ m ∈ T, |(value A g z m : ℝ)| ≤
      K * exp (((cost D M:ℝ) + b - 3^M) * rate A * m)) :
    (3:ℝ)^M - R - 1 ≤ s * b := by
  have hx : Tendsto (fun m : ℕ ↦ exp (rate A * m)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop A.rate_pos)
  have hbound : ∀ᶠ m in atTop, m ∈ T → |(value A g z m : ℝ)| ≤
      exp ((((cost D M:ℝ) + b - 3^M + 1) * rate A) * m) := by
    filter_upwards [hx.eventually (eventually_ge_atTop K)] with m h hmem
    apply (hs m hmem).trans
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    exact le_of_eq (by ring)
  obtain ⟨F,hF,hT⟩ := filter_on ht
  have hu : Budget A F z b := by
    intro δ hδ
    have hr : 0 < rate A := A.rate_pos
    filter_upwards [hT, (hb _ (div_pos hδ hr)).filter_mono hF] with m hm h i
    refine (h hm i).trans_eq ?_
    rw [show log (A.X m : ℝ) = (m:ℝ) * rate A by simp [rate,Base.X,log_pow]]
    field_simp
  have hw := independent_weight (G := g) hF hT hz hu
    (slope_of_exp (t := ((cost D M:ℝ) + b - 3^M + 1) * rate A)
      ((hT.and (hbound.filter_mono hF)).mono fun _ h ↦ h.2 h.1)) hj
  rw [← Relation.shift_one] at hw
  have h := le_of_mul_le_mul_right hw (show 0 < rate A from A.rate_pos)
  have hd' : (cost D M:ℝ) ≤ ((shift M 1 (g j)).degreeOf none:ℝ) + R := by
    exact_mod_cast hd
  linarith

/-- A uniform degree-loss bound for every translated coordinate in a window. -/
def TranslationBound (r D B M R : ℕ) : Prop :=
  ∀ Q : MvPolynomial (Fin r) ℤ, Q.totalDegree ≤ D →
    ∀ c : ℕ → Fin r → ℤ, (bind₁ (letterForms M c) Q).totalDegree ≤ D →
    ∃ F : Form M, ClearsForm D (bind₁ (letterForms M c) Q) F ∧
      ((∃ x : Fin M → ℚ, (∀ i, B ≤ i.val → x i = 0) ∧
          evalZ x (bind₁ (letterForms M c) Q) ≠ 0) →
        F ≠ 0 ∧ cost D M ≤ (shift M 1 F).degreeOf none + R)

theorem sharp_window (hc : Chain A T M c v) (hk : B ≤ M)
    (ho : TranslationBound r D B M R) (ht : T.Infinite)
    (hz : IndependentOn A M T z) (hf : Fixed T (stage e v 0) z)
    (hb : Height A T z b) (a : Fin t → ℤ)
    (hn : ∀ m ∈ T, ∑ i, a i * stage e v B m i ≠ 0)
    (hs : ∀ m ∈ T, |((∑ i, a i * stage e v M m i : ℤ) : ℝ)| ≤
      K * exp (((cost D M:ℝ) + b - 3^M) * rate A * m)) :
    (3:ℝ)^M - R - 1 ≤ s * b := by
  obtain ⟨d,W,hd,hw⟩ := hf
  let Q := translateRow e a W (X : Fin r → MvPolynomial (Fin r) ℤ)
  let H := translateRow e a W (letterForms M c)
  have hQ (j) : (Q j).totalDegree ≤ D := translate_degree e a W (fun _ ↦ by simp) j
  have hH (j) : bind₁ (letterForms M c) (Q j) = H j := by
    let φ := bind₁ (letterForms M c)
    have hx : φ.toRingHom ∘ (X : Fin r → MvPolynomial (Fin r) ℤ) = letterForms M c := by
      funext i
      simp [φ]
    exact (map_translateRow φ.toRingHom e a W X j).trans (by rw [hx])
  have hF (j) : ∃ F : Form M, ClearsForm D (H j) F ∧
      ((∃ x : Fin M → ℚ, (∀ i, B ≤ i.val → x i = 0) ∧ evalZ x (H j) ≠ 0) →
        F ≠ 0 ∧ cost D M ≤ (shift M 1 F).degreeOf none + R) := by
    rw [← hH j]
    exact ho (Q j) (hQ j) c (by rw [hH]; exact translate_degree e a W (letter_degree M c) j)
  choose F hclears hdegree using hF
  obtain ⟨m,hm⟩ := ht.nonempty
  obtain ⟨j,hj⟩ : ∃ j, evalZ (segmentPoint A M B m) (H j) ≠ 0 := by
    by_contra! h
    have hn' : (d : ℚ) * ((∑ i, a i * stage e v B m i : ℤ) : ℚ) ≠ 0 := by
      exact_mod_cast mul_ne_zero hd (hn m hm)
    apply hn'
    rw [← row_at_cut (e := e) (z := z) hc hk hm a (hw m hm)]
    change _ * weighted H _ _ = _
    simp [weighted,h]
  obtain ⟨hj',hd'⟩ := hdegree j ⟨segmentPoint A M B m,fun i hi ↦ ite_eq_right (not_lt.mpr hi),hj⟩
  refine sharp_gain ht hz hb hj' hd' (K := |(d:ℝ)| * K) ?_
  intro n hmem
  have hv := (clears_at_end (z := z) hc hmem hclears).trans
    (row_at_cut (e := e) (z := z) hc le_rfl hmem a (hw n hmem))
  rw [hv,Rat.cast_mul,Rat.cast_intCast,Rat.cast_intCast,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (hs n hmem) (abs_nonneg _)

end FloorAdelic.Homogeneous
