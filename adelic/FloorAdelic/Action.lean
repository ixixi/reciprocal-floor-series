module

public import FloorAdelic.Leading

/-! Lifting one translation to ordered monomials. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Projection MvPolynomial Finset FloorRigidity
open scoped Classical
attribute [local instance] cubicWeights

variable {σ : Type} {K : Type} [CommRing K] {r D t s J k : ℕ}
    {e : Fin t ≃ Word r D}

def act (e : Fin t ≃ Word r D) (p : K) (c : Fin r → ℤ) (W : Fin t → Fin s → K)
    (a : Fin t) (i : Fin s) := ∑ b, step e p c a b * W b i

theorem map_step (φ : K →+* ℚ) (p : K) (c : Fin r → ℤ) (a b : Fin t) :
    φ (step e p c a b) = step e (φ p) c a b := by
  unfold step tensor
  rw [map_prod]
  apply prod_congr rfl
  intro i _
  have he (j : Option (Fin r)) : φ (entry.pointInt c j) = entry.pointInt c j := by
    cases j <;> simp [entry.pointInt]
  simp only [entry,map_add,apply_ite φ,map_zero,he]

theorem clear_step {i : σ} {p : MvPolynomial σ ℤ} (hp : pderiv i p = 0)
    (c : Fin r → ℤ) (a b : Fin t) : pderiv i (step e p c a b) = 0 := by
  have hi (z : ℤ) : pderiv i (z : MvPolynomial σ ℤ) = 0 := by
    rw [show (z : MvPolynomial σ ℤ) = C z by simp,pderiv_C]
  have h (a b : Option (Fin r)) : pderiv i (entry p c a b) = 0 := by
    cases a <;> cases b <;> simp [entry,entry.pointInt,hi,hp,apply_ite]
  unfold step tensor
  generalize (univ : Finset (Fin D)) = u
  induction u using Finset.induction_on with
  | empty => simp
  | insert k u hk ih => rw [prod_insert hk,pderiv_mul,h,ih,zero_mul,mul_zero,zero_add]

theorem clear_act {i : σ} {p : MvPolynomial σ ℤ} (hp : pderiv i p = 0)
    (c : Fin r → ℤ) {W : Fin t → Fin s → MvPolynomial σ ℤ}
    (hw : ∀ a j, pderiv i (W a j) = 0) (a j) :
    pderiv i (act e p c W a j) = 0 := by
  simp only [act,map_sum,pderiv_mul,clear_step hp,hw,zero_mul,mul_zero,zero_add,sum_const_zero]

theorem top_act {i : σ} {d n : ℕ} {p : MvPolynomial σ ℤ}
    (hp : TopTerm i d p 1) (hd : 0 < d) (c : Fin r → ℤ)
    {W V : Fin t → Fin s → MvPolynomial σ ℤ}
    (hw : ∀ a j, TopTerm i n (W a j) (V a j)) (a j) :
    TopTerm i (D*d+n) (act e p c W a j) (V a j) := by
  have h := TopTerm.sum univ _ _ fun b _ ↦ (top_step e hp hd c a b).mul (hw b j)
  simpa [act,ite_mul] using h

theorem leading_act (e : Fin t ≃ Word r D) (i : σ) (c : Fin r → ℤ)
    {W : Fin t → Fin s → MvPolynomial σ ℤ} (hw : ∀ a j, pderiv i (W a j) = 0) :
    LeadingStep i D W (act e (X i) c W) := by
  intro a j
  have h (a j) := unused_iff.mp (hw a j)
  simp only [mem_vars_iff_degreeOf_ne_zero,not_not] at h
  have he := top_act (e := e) (TopTerm.power i 1) zero_lt_one c
    (fun a j ↦ TopTerm.self (h a j)) a j
  simpa only [pow_one,mul_one,add_zero] using he.low

def state (e : Fin t ≃ Word r D) (v : Option (Fin r) → ℤ) (a : Fin t) :=
  ∏ i, v (e a i)

theorem step_state (e : Fin t ≃ Word r D) (y : ℤ) (c : Fin r → ℤ)
    (v : Option (Fin r) → ℤ) (a : Fin t) :
    ∑ b, (state e v b : ℚ) * step e (y:ℚ) c a b =
      (state e (fun i ↦ y * v i + entry.pointInt c i * v none) a : ℚ) := by
  have h := tensor_apply (entry (y:ℚ) c) (fun i ↦ (v i:ℚ)) (e a)
  rw [← Equiv.sum_comp e] at h
  simp only [entry_apply] at h
  have hc (j : Option (Fin r)) : ((entry.pointInt c j : ℤ) : ℚ) = entry.pointInt c j := by
    cases j <;> simp [entry.pointInt]
  simp only [state,Int.cast_prod,Int.cast_add,Int.cast_mul,hc]
  rw [← h]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

theorem value_act (A : Base) (e : Fin t ≃ Word r D) (m : ℕ) (p : Form J) (c : Fin r → ℤ)
    (W : Fin t → Fin s → Form J) (z : ℕ → Fin s → ℤ) (a) :
    value A (act e p c W a) z m =
      ∑ b, value A (W b) z m * step e (atPower A p m) c a b := by
  simp only [act,value,weighted,atPower,map_sum,map_mul,map_step,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

def Y (J k : ℕ) : Form J :=
  if hk : k < J+1 then X (some ⟨k,hk⟩) else 0

theorem Y_eq (i : Fin (J+1)) : Y J i.val = X (some i) := by simp [Y,i.isLt]

theorem Y_value (A : Base) (m k : ℕ) (hk : k < J+1) :
    atPower A (Y J k) m = (⌊A.X (move k m)⌋ : ℚ) := by
  rw [Y,dite_eq_left hk,atPower,evalZ_X]
  change (⌊A.X m ^ (3^k:ℕ)⌋ : ℚ) = _
  simp only [move,Base.X,pow_mul]

end FloorAdelic.Homogeneous
