module

public import FloorAdelic.Degree
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! A polynomial short in both X coordinates cannot use widely separated
floor variables once its lower floor variables have been removed. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Projection
open FloorRigidity FloorRigidity.Relation MvPolynomial Finset
open scoped Classical

variable {J R : ℕ}
attribute [local instance] cubicWeights

theorem derivative_le {σ : Type} (p : MvPolynomial σ ℤ) (i j : σ) :
    (pderiv i p).degreeOf j ≤ p.degreeOf j := by
  rw [degreeOf_eq_sup]
  apply Finset.sup_le
  intro m hm
  have h : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff, coeff_pderiv] at hm
    exact mem_support_iff.mpr (left_ne_zero_of_mul hm)
  exact le_trans (by simp) (monomial_le_degreeOf j h)

theorem derivative_lt {σ : Type} {p : MvPolynomial σ ℤ} {i : σ}
    (hp : pderiv i p ≠ 0) :
    (pderiv i p).degreeOf i < p.degreeOf i := by
  have he (m) (hm : m ∈ (pderiv i p).support) : m i < p.degreeOf i := by
    rw [mem_support_iff, coeff_pderiv] at hm
    simpa using monomial_le_degreeOf i (mem_support_iff.mpr (left_ne_zero_of_mul hm))
  obtain ⟨m,hm⟩ := support_nonempty.mpr hp
  rw [degreeOf_eq_sup, Finset.sup_lt_iff (Nat.zero_le _ |>.trans_lt (he m hm))]
  exact he

theorem unused_iff {σ : Type} {p : MvPolynomial σ ℤ} {i : σ} :
    pderiv i p = 0 ↔ i ∉ p.vars := by
  refine ⟨fun h hi ↦ ?_, pderiv_eq_zero_of_notMem_vars⟩
  obtain ⟨m,hm,he⟩ := (mem_vars_iff_mem_support i).mp hi
  have hle : Finsupp.single i 1 ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp he))
  have hc := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
  simp only [h, AddMonoidAlgebra.coeff_zero, tsub_add_cancel_of_le hle] at hc
  exact (mul_ne_zero (mem_support_iff.mp hm) (by positivity)) hc.symm

theorem derivative_shift (i : Fin (J+1)) (p : Form J) (k : ℤ) :
    pderiv (some i) (shift J k p) = shift J k (pderiv (some i) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [shift_C, pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, pderiv_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
    cases j with
    | none => simp only [Relation.shift_X, point, pderiv_X_of_ne (by simp : none ≠ some i), map_zero]
    | some j =>
      simp only [Relation.shift_X, point, map_add, pderiv_C_mul, pderiv_pow,
        pderiv_X_of_ne (by simp : none ≠ some i), mul_zero, add_zero]
      by_cases hij : j = i
      · simp [hij]
      · simp only [pderiv_X_of_ne (by simpa using hij : some j ≠ some i), map_zero]

theorem fixed {p : Form J} (h : ∀ j, pderiv (some j) p = 0) (k : ℤ) :
    shift J k p = p := by
  refine hom_congr_vars (f₂ := RingHom.id _) (RingHom.ext_int _ _) ?_ rfl
  rintro (_|j) hj _
  · rw [Relation.shift_X]; rfl
  exact (unused_iff.mp (h j) hj).elim

def mass (p : Form J) := ∑ i : Fin (J+1), p.degreeOf (some i)

theorem mass_lt {p : Form J} {i : Fin (J+1)} (h : pderiv (some i) p ≠ 0) :
    mass (pderiv (some i) p) < mass p :=
  sum_lt_sum (fun _ _ ↦ derivative_le p _ _) ⟨i,mem_univ _,derivative_lt h⟩

theorem shift_delta {p : Form J}
    (h : ∀ i j, pderiv (some j) (pderiv (some i) p) = 0) :
    shift J 1 p - p =
      ∑ i : Fin (J+1), X none ^ (3^i.val) * pderiv (some i) p := by
  let q := ∑ i : Fin (J+1), X (some i) * pderiv (some i) p
  have hq (j) : pderiv (some j) (p-q) = 0 := by
    rw [map_sub, sub_eq_zero, show q = _ from rfl, map_sum]
    simp only [pderiv_mul, h, mul_zero, add_zero, pderiv_X, Pi.single_apply,
      Option.some.injEq, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  have he := fixed hq 1
  rw [map_sub] at he
  rw [show shift J 1 p - p = shift J 1 q - q by linear_combination he]
  unfold q
  rw [map_sum, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [map_mul, fixed (h i), Relation.shift_X]
  simp only [point, map_one, one_mul, add_mul, add_sub_cancel_left]
  rfl


theorem separated {g : Fin (J+1) → Form J}
    (hlo : ∀ i : Fin (J+1), i.val < R → g i = 0)
    (hd : ∀ i, (g i).degreeOf none < 3^R)
    (hs : (∑ i : Fin (J+1), X none ^ (3^i.val) * g i).degreeOf none < 3^R) :
    ∀ i, g i = 0 := by
  intro j
  by_contra hj
  obtain ⟨i,hi,hmax⟩ := exists_max_image (univ.filter (fun i ↦ g i ≠ 0)) Fin.val
    ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  have hi' := (mem_filter.mp hi).2
  have hr : R ≤ i.val := le_of_not_gt fun h ↦ hi' (hlo i h)
  have hp : 3^R ≤ (3:ℕ)^i.val := Nat.pow_le_pow_right (by decide) hr
  let f (k : Fin (J+1)) : Form J := X none ^ (3^k.val) * g k
  have hf : 3^i.val ≤ (f i).degreeOf none := by
    unfold f
    rw [degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) hi', degreeOf_X_self_pow]
    omega
  have hl : (∑ k ∈ univ.erase i, f k).degreeOf none < (f i).degreeOf none := by
    apply lt_of_le_of_lt (degreeOf_sum_le _ _ _)
    apply (Finset.sup_lt_iff (lt_of_lt_of_le (by positivity) hf)).mpr
    intro k hk
    by_cases h : g k = 0
    · simp only [f, h, mul_zero, degreeOf_zero]
      exact lt_of_lt_of_le (by positivity) hf
    have hki : k.val < i.val := lt_of_le_of_ne
      (hmax k (mem_filter.mpr ⟨mem_univ _,h⟩)) (fun e ↦ (mem_erase.mp hk).1 (Fin.ext e))
    have hkR : R ≤ k.val := le_of_not_gt fun hl ↦ h (hlo k hl)
    have hle := Nat.pow_le_pow_right (n := 3) (by decide) hkR
    have hk' := Nat.pow_le_pow_right (n := 3) (i := k.val+1) (by decide) hki
    rw [pow_succ] at hk'
    unfold f
    rw [degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) h, degreeOf_X_self_pow]
    unfold f at hf
    have := hd k
    omega
  change (∑ i, f i).degreeOf none < _ at hs
  rw [← add_sum_erase _ _ (mem_univ i), degreeOf_add_eq_of_degreeOf_lt hl] at hs
  exact hs.not_ge (hp.trans hf)

/-- Low X-degree before and after the substitution rules out every
remaining floor, provided their weights start at 3^R. -/
theorem short {p : Form J}
    (hd : p.degreeOf none < 3^R) (hs : (shift J 1 p).degreeOf none < 3^R)
    (hlo : ∀ i : Fin (J+1), i.val < R → pderiv (some i) p = 0) :
    ∀ i : Fin (J+1), pderiv (some i) p = 0 := by
  induction p using (measure mass).wf.induction with
  | h p ih =>
    have hq (i j : Fin (J+1)) : pderiv (some j) (pderiv (some i) p) = 0 := by
      by_cases hi : pderiv (some i) p = 0
      · rw [hi, map_zero]
      apply ih _ (mass_lt hi) ((derivative_le _ _ _).trans_lt hd) _ _ j
      · rw [← derivative_shift]
        exact (derivative_le _ _ _).trans_lt hs
      · intro k hk
        apply unused_iff.mpr
        rw [mem_vars_iff_degreeOf_ne_zero, not_not]
        have he := unused_iff.mp (hlo k hk)
        rw [mem_vars_iff_degreeOf_ne_zero, not_not] at he
        exact Nat.eq_zero_of_le_zero ((derivative_le _ _ _).trans_eq he)
    apply separated hlo (fun i ↦ (derivative_le _ _ _).trans_lt hd)
    rw [← shift_delta hq]
    exact (degreeOf_sub_le _ _ _).trans_lt (max_lt hs hd)

end FloorAdelic.Projection
