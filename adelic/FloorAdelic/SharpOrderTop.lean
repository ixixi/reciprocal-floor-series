module

public import FloorAdelic.SharpOrderDefs

/-! Leading terms for a degree-bounded algebra of reciprocal variables.
Each product uses one common denominator for every degree spent. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous.Order
open Projection MvPolynomial Finset FloorRigidity FloorRigidity.Relation
open scoped Classical
attribute [local instance] cubicWeights

variable {M D D' w w' : ℕ} {H H' : MvPolynomial (Fin M) ℤ} {a a' : Form M}

/-- The cleared numerator has leading coefficient a at degree cost D M - w.
We allow a = 0 for upper degree estimates. -/
def AtOrder (D w : ℕ) (H : MvPolynomial (Fin M) ℤ) (a : Form M) : Prop :=
  ∃ (F : Form M) (n : ℕ), ClearsForm D H F ∧ n + w = cost D M ∧
    TopTerm none n (shift M 1 F) a

theorem cost_eq (D M : ℕ) : cost D M = D * ∑ i : Fin M, 3^i.val := by
  rw [cost, ← Fin.sum_univ_eq_sum_range, mul_sum]

theorem AtOrder.mul (h : AtOrder D w H a) (h' : AtOrder D' w' H' a') :
    AtOrder (D + D') (w + w') (H * H') (a * a') := by
  obtain ⟨F,n,hF,hn,ht⟩ := h
  obtain ⟨G,m,hG,hm,hu⟩ := h'
  refine ⟨F * G, n + m, ?_, ?_, by rw [map_mul]; exact ht.mul hu⟩
  · intro x hx
    rw [map_mul,hF x hx,hG x hx,map_mul]
    simp only [pow_add,prod_mul_distrib]
    ring
  · rw [add_add_add_comm, hn, hm, cost_eq, cost_eq, cost_eq, add_mul]

theorem AtOrder.one : AtOrder 0 0 (1 : MvPolynomial (Fin M) ℤ) 1 := by
  refine ⟨1, 0, fun _ _ ↦ by simp, by simp [cost], ?_⟩
  rw [map_one]
  exact TopTerm.self (by simp)

theorem AtOrder.pow (h : AtOrder D w H a) (k : ℕ) :
    AtOrder (k * D) (k * w) (H ^ k) (a ^ k) := by
  induction k with
  | zero => simpa using (AtOrder.one (M := M))
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, pow_succ, pow_succ]
    exact ih.mul h

theorem AtOrder.prod {ι : Type} (s : Finset ι) (d u : ι → ℕ)
    (P : ι → MvPolynomial (Fin M) ℤ) (b : ι → Form M)
    (h : ∀ i ∈ s, AtOrder (d i) (u i) (P i) (b i)) :
    AtOrder (∑ i ∈ s, d i) (∑ i ∈ s, u i) (∏ i ∈ s, P i) (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (AtOrder.one (M := M))
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, prod_insert hi, prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih fun j hj ↦ h j (mem_insert_of_mem hj))

def Yf (i : Fin M) : Form M := X (some i.castSucc)

theorem shift_Yf (i : Fin M) :
    shift M 1 (Yf i) = Yf i + X none ^ (3^i.val) := by
  rw [Yf, Relation.shift_X]
  change _ + C 1 * (X none : Form M) ^ (3^i.val) = _
  rw [map_one,one_mul]

theorem top_Yf (i : Fin M) : TopTerm none (3^i.val) (shift M 1 (Yf i)) 1 := by
  have hl : Low none (3^i.val) (Yf i) :=
    Or.inr (by rw [Yf, degreeOf_X_of_ne (by simp)]; positivity)
  rw [shift_Yf, add_comm (Yf i)]
  simpa only [add_zero] using (TopTerm.power none (3^i.val)).add (TopTerm.small hl)

theorem top_Yprod (s : Finset (Fin M)) :
    TopTerm none (∑ i ∈ s, 3^i.val) (shift M 1 (∏ i ∈ s, Yf i)) 1 := by
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, prod_empty, map_one]
    exact TopTerm.self (by simp)
  | insert i s hi ih =>
    rw [sum_insert hi, prod_insert hi, map_mul]
    simpa only [one_mul] using (top_Yf i).mul ih

theorem AtOrder.pad (h : AtOrder D w H a) (hle : D ≤ D') : AtOrder D' w H a := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hle
  have ho : AtOrder 1 0 (1 : MvPolynomial (Fin M) ℤ) 1 := by
    refine ⟨∏ i, Yf i, ∑ i : Fin M, 3^i.val, ?_, by rw [cost_eq, one_mul, add_zero], top_Yprod univ⟩
    intro x _
    simp [Yf]
  simpa using h.mul (ho.pow k)

theorem atOrder_X (i : Fin M) : AtOrder 1 (3^i.val) (X i) 1 := by
  refine ⟨∏ j ∈ univ.erase i, Yf j, ∑ j ∈ univ.erase i, 3^j.val, ?_, ?_, top_Yprod _⟩
  · intro x hx
    simp only [map_prod,Yf,evalZ_X,pow_one]
    rw [← prod_erase_mul _ _ (mem_univ i), mul_assoc, mul_inv_cancel₀ (hx i), mul_one]
  · rw [cost_eq, one_mul, sum_erase_add _ _ (mem_univ i)]

/-- Cubic carry. Its highest term after substitution records the error in
the earlier floor, even if later variables are also present. -/
theorem top_carry (i j : Fin M) (hj : j.val = i.val + 1) :
    TopTerm none (2 * 3^i.val) (shift M 1 (Yf j - Yf i ^ 3)) (C (-3) * Yf i) := by
  have hi : (Yf i).degreeOf none = 0 := degreeOf_X_of_ne (by simp)
  have hj' : (Yf j).degreeOf none = 0 := degreeOf_X_of_ne (by simp)
  have ht : (C (-3) * Yf i).degreeOf none = 0 :=
    Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by rw [degreeOf_C, hi]))
  refine ⟨ht, Or.inr ?_⟩
  rw [map_sub,map_pow,shift_Yf,shift_Yf,hj,pow_succ,mul_comm 2 _,pow_mul,pow_mul]
  have hC : (C (-3) : Form M) = -3 := by simp
  rw [hC, show (X none ^ (3^i.val) : Form M) ^ 2 * (-3 * Yf i) -
      (Yf j + (X none ^ (3^i.val)) ^ 3 - (Yf i + X none ^ (3^i.val)) ^ 3) =
      Yf i ^ 3 - Yf j + C 3 * Yf i ^ 2 * X none ^ (3^i.val) by
        rw [show (C 3 : Form M) = 3 by simp]; ring]
  have hi' (n : ℕ) : (Yf i ^ n).degreeOf none ≤ 0 :=
    (degreeOf_pow_le _ _ _).trans (by simp [hi])
  have hp : 0 < 3^i.val := by positivity
  apply (degreeOf_add_le _ _ _).trans_lt
  apply max_lt
  · exact (degreeOf_sub_le _ _ _).trans_lt (by rw [hj']; have := hi' 3; omega)
  · have h₁ := (degreeOf_mul_le none (C 3) (Yf i ^ 2)).trans
      (Nat.add_le_add le_rfl (hi' 2))
    rw [degreeOf_C] at h₁
    exact (degreeOf_mul_le _ _ _).trans_lt (by rw [degreeOf_X_self_pow]; omega)

theorem atOrder_carry (i j : Fin M) (hj : j.val = i.val + 1) :
    AtOrder 3 (4 * 3^i.val) (X i ^ 3 - X j) (C (-3) * Yf i) := by
  have hjn : j ≠ i := by intro h; subst j; omega
  have hm : j ∈ (univ : Finset (Fin M)).erase i := mem_erase.mpr ⟨hjn, mem_univ _⟩
  let s := (univ.erase i).erase j
  let P := ∏ k ∈ s, Yf k
  have hP := top_Yprod s
  have hY := top_Yf j
  let d := ∑ k ∈ s, 3^k.val
  refine ⟨P ^ 3 * Yf j ^ 2 * (Yf j - Yf i ^ 3),
    d + d + d + (3^j.val + 3^j.val) + 2 * 3^i.val, ?_, ?_, ?_⟩
  · intro x hx
    simp only [map_sub,map_pow,map_mul,P,Yf,evalZ_X,map_prod]
    rw [← prod_erase_mul _ _ (mem_univ i), ← prod_erase_mul _ _ hm,
      prod_pow]
    dsimp only [s]
    have hi := hx i
    have hj := hx j
    field_simp
  · rw [cost_eq, ← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ hm]
    have h3 : 3 ^ j.val = 3 ^ i.val * 3 := by rw [hj,pow_succ]
    dsimp only [d,s]
    omega
  · rw [map_mul,map_mul,map_pow,map_pow]
    rw [pow_succ _ 2,pow_two,pow_two]
    simpa only [P,one_mul] using
      ((hP.mul hP |>.mul hP).mul (hY.mul hY)).mul (top_carry i j hj)

end FloorAdelic.Homogeneous.Order
