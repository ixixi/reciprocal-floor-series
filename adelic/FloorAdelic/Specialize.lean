module

public import FloorAdelic.Digits
public import FloorAdelic.Pair
public import FloorAdelic.Ternary

/-! From the recursive formal approximants to the real block in the
definition of separation. Coefficient variables stand for floor minus
power. The pole in the lowest variable is its negative. -/

@[expose] public section
noncomputable section
namespace FloorAdelic

open Polynomial FloorRigidity FloorRigidity.Relation ReciprocalFloorSeries
open ReciprocalFloorSeries.Bounds ReciprocalFloorSeries.Window

def base (A : Base) : ℝ := (A.a : ℝ) / A.b

theorem base_gt (A : Base) : 1 < base A :=
  (one_lt_div (by exact_mod_cast A.b_pos : (0 : ℝ) < A.b)).mpr (by exact_mod_cast A.larger)

theorem power_real (A : Base) (n : ℕ) :
    (A.X (3^(n+1)) : ℝ) = height (base A) n := by simp [Base.X,base,height]

theorem power_floor (A : Base) (n : ℕ) :
    ((⌊A.X (3^(n+1))⌋ : ℤ) : ℝ) = (⌊height (base A) n⌋₊ : ℝ) := by
  let x := A.X (3^(n+1))
  have hx : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr (A.X_pos _).le
  have he : ⌊(x:ℝ)⌋₊ = ⌊x⌋.toNat := by
    rw [Nat.floor_eq_iff (by exact_mod_cast (A.X_pos (3^(n+1))).le : (0:ℝ) ≤ x)]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hx]
    exact ⟨by exact_mod_cast Int.floor_le x, by exact_mod_cast Int.lt_floor_add_one x⟩
  rw [← power_real, he, ← Int.cast_natCast, Int.toNat_of_nonneg hx]

theorem power_real_at (A : Base) (n : ℕ) :
    (A.X n : ℝ) = base A ^ n := by simp [Base.X,base]

theorem power_floor_at (A : Base) (n : ℕ) :
    ((⌊A.X n⌋ : ℤ) : ℝ) = (⌊base A ^ n⌋₊ : ℝ) := by
  let x := A.X n
  have hx : (0 : ℤ) ≤ ⌊x⌋ := Int.floor_nonneg.mpr (A.X_pos _).le
  have he : ⌊(x:ℝ)⌋₊ = ⌊x⌋.toNat := by
    rw [Nat.floor_eq_iff (by exact_mod_cast (A.X_pos n).le : (0:ℝ) ≤ x)]
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hx]
    exact ⟨by exact_mod_cast Int.floor_le x, by exact_mod_cast Int.lt_floor_add_one x⟩
  rw [← power_real_at, he, ← Int.cast_natCast, Int.toNat_of_nonneg hx]

namespace Approx

variable {J L : ℕ}

def pointAt (L : ℕ) (x : ℚ) (j : Fin L) :=
  (⌊x ^ (3 ^ j.val : ℕ)⌋ : ℚ) - x ^ (3 ^ j.val : ℕ)

def spec (L : ℕ) (x : ℚ) : (Coeff L)[X] →+* ℚ :=
  eval₂RingHom (evalZ (pointAt L x)) x

@[simp] theorem spec_C (x : ℚ) (z : Coeff L) : spec L x (C z) = evalZ (pointAt L x) z :=
  eval₂_C _ _

@[simp] theorem spec_X (L : ℕ) (x : ℚ) : spec L x X = x := eval₂_X _ _

theorem eval_up (x : ℚ) (z : Coeff L) :
    evalZ (pointAt (L+1) x) (up L z) = evalZ (pointAt L (x^3)) z := by
  have e : (evalZ (pointAt (L+1) x)).comp (up L) = evalZ (pointAt L (x^3)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      exact DFunLike.congr_fun (RingHom.ext_int (((evalZ (pointAt (L+1) x)).comp (up L)).comp MvPolynomial.C) ((evalZ (pointAt L (x^3))).comp MvPolynomial.C)) a
    intro j
    rw [RingHom.comp_apply,up_X,evalZ_X,evalZ_X]
    simp only [pointAt,Fin.val_succ,pow_succ (3:ℕ) j.val,← pow_mul,mul_comm (3:ℕ)]
  exact DFunLike.congr_fun e z

theorem spec_cube (x : ℚ) (p : (Coeff L)[X]) :
    spec (L+1) x (cube (up L) p) = spec L (x^3) p := by
  have e : (spec (L+1) x).comp (cube (up L)) = spec L (x^3) := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [eval_up]
    · simp
  exact DFunLike.congr_fun e p

theorem spec_pole (L : ℕ) (x : ℚ) :
    spec (L+1) x (pole (extn L).u) = (⌊x⌋ : ℚ) := by
  change spec (L+1) x (X - C (-MvPolynomial.X 0)) = _
  simp [pointAt]

attribute [local instance] cubicWeights

def form (J : ℕ) : (Coeff (J+1))[X] →+* Form J :=
  (shift J (-1)).comp (MvPolynomial.optionEquivLeft ℤ (Fin (J+1))).symm.toRingHom

theorem form_inj (J : ℕ) : Function.Injective (form J) :=
  (shift_injective _).comp (MvPolynomial.optionEquivLeft ℤ (Fin (J+1))).symm.injective

theorem form_degree (p : (Coeff (J+1))[X]) :
    (inErrorCoordinates J (form J p)).degreeOf none = p.natDegree := by
  rw [← shift_one,form,RingHom.comp_apply,shift_cancel,
    ← MvPolynomial.natDegree_optionEquivLeft]
  simp

theorem form_spec (x : ℚ) (p : (Coeff (J+1))[X]) :
    evalZ (original J x) (form J p) = spec (J+1) x p := by
  have h : (evalZ (original J x)).comp (form J) = spec (J+1) x := by
    apply Polynomial.ringHom_ext'
    · rw [spec,eval₂RingHom_comp_C]
      apply MvPolynomial.ringHom_ext
      · intro a
        exact DFunLike.congr_fun (RingHom.ext_int ((((evalZ (original J x)).comp (form J)).comp C).comp MvPolynomial.C) ((evalZ (pointAt (J+1) x)).comp MvPolynomial.C)) a
      intro i
      change evalZ (original J x) (shift J (-1) ((MvPolynomial.optionEquivLeft ℤ (Fin (J+1))).symm (C (MvPolynomial.X i)))) = _
      rw [MvPolynomial.optionEquivLeft_symm_C_X,shift_X]
      simp only [point, map_add,map_mul,map_pow,evalZ_X]
      have hc (z : ℤ) : evalZ (original J x) (MvPolynomial.C z) = (z:ℚ) := MvPolynomial.eval₂Hom_C _ _ _
      rw [hc]
      simp [pointAt,sub_eq_add_neg]
      rfl
    · simp [form,point,original]
  exact DFunLike.congr_fun h p

/-- Evaluate an arbitrary block at x, including x = A^m for every m. -/
def powerBlock (x : ℝ) (L : ℕ) (a : ℕ → ℚ) :=
  ∑ j ∈ Finset.range L, (a j : ℝ) * (⌊x ^ (3^j : ℕ)⌋₊ : ℝ)⁻¹

theorem powerBlock_height (x : ℝ) (n L : ℕ) (a : ℕ → ℚ) :
    powerBlock (height x n) L a = block x n L a := by
  unfold powerBlock block
  apply Finset.sum_congr rfl
  intro i _
  rw [← height_add]
  rfl

theorem num_spec (A : Base) (a : ℕ → ℤ) (L n : ℕ) :
    (spec L (A.X n) (num L a) : ℝ) =
      (spec L (A.X n) (den L) : ℝ) *
      powerBlock (base A ^ n) L (fun j ↦ (a j : ℚ)) := by
  induction L generalizing a n with
  | zero => simp [num,powerBlock]
  | succ L ih =>
    have hc : A.X n ^ 3 = A.X (n*3) := by
      rw [Base.X,← pow_mul]; rfl
    rw [num,den,top,bot,map_add,map_mul,map_mul,map_mul,spec_pole,
      spec_cube,spec_cube,hc,spec_C,map_intCast]
    push_cast
    rw [ih]
    have hblock : powerBlock (base A ^ n) (L+1) (fun j ↦ (a j : ℚ)) =
        powerBlock (base A ^ (n*3)) L (fun j ↦ (a (j+1) : ℚ)) +
        a 0 * (⌊base A ^ n⌋₊ : ℝ)⁻¹ := by
      rw [powerBlock,Finset.sum_range_succ',powerBlock, pow_mul]
      simp only [Rat.cast_intCast, pow_zero, pow_one]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [pow_succ' (3 : ℕ) j, pow_mul]
    rw [hblock,power_floor_at]
    have hne : (⌊base A ^ n⌋₊ : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.floor_pos.mpr (one_le_pow₀ (base_gt A).le (n := n))).ne'
    field_simp

end Approx
end FloorAdelic
