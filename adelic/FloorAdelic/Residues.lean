module

public import FloorAdelic.Peel

/-! Separate the X-residue classes after projection. The later equations
only use X through X^(3^R), so the coefficients in degrees below 3^R
give ordinary integral relations. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Projection
open FloorRigidity FloorRigidity.Relation MvPolynomial Finset
open scoped Classical

variable {J R : ℕ} {ι κ : Type} [Fintype ι]
attribute [local instance] cubicWeights

def Multiple (R : ℕ) (p : Form J) := ∀ a ∈ p.support, 3^R ∣ a none

theorem Multiple.add {p q : Form J} (hp : Multiple R p) (hq : Multiple R q) :
    Multiple R (p+q) := by
  intro a ha
  rcases mem_union.mp (support_add ha) with h|h
  · exact hp a h
  · exact hq a h

theorem Multiple.mul {p q : Form J} (hp : Multiple R p) (hq : Multiple R q) :
    Multiple R (p*q) := by
  intro a ha
  by_contra h
  apply mem_support_iff.mp ha
  rw [coeff_mul]
  apply sum_eq_zero
  rintro ⟨b,c⟩ hbc
  have he : b + c = a := mem_antidiagonal.mp hbc
  change p.coeff b * q.coeff c = 0
  by_contra hn
  apply h
  rw [← he, Finsupp.add_apply]
  exact dvd_add (hp _ (mem_support_iff.mpr (left_ne_zero_of_mul hn)))
    (hq _ (mem_support_iff.mpr (right_ne_zero_of_mul hn)))

theorem pure_term {p : Form J} (h : ∀ j, pderiv (some j) p = 0)
    {a} (ha : a ∈ p.support) : a = Finsupp.single none (a none) := by
  ext i
  cases i with
  | none => simp
  | some j =>
    have hn := unused_iff.mp (h j)
    rw [mem_vars_iff_degreeOf_ne_zero, not_not] at hn
    simpa using Nat.eq_zero_of_le_zero ((monomial_le_degreeOf (some j) ha).trans_eq hn)

theorem extract_coeff {p q : Form J} (hp : Multiple R p)
    (hq : ∀ j, pderiv (some j) q = 0) (hd : q.degreeOf none < 3^R)
    {a : Option (Fin (J+1)) →₀ ℕ} (ha : 3^R ∣ a none) {n} (hn : n < 3^R) :
    (p * q).coeff (a + Finsupp.single none n) =
      p.coeff a * q.coeff (Finsupp.single none n) := by
  rw [coeff_mul, sum_eq_single_of_mem (a,Finsupp.single none n) (mem_antidiagonal.mpr rfl)]
  rintro ⟨b,c⟩ hbc hne
  have he : b + c = a + Finsupp.single none n := mem_antidiagonal.mp hbc
  change p.coeff b * q.coeff c = 0
  by_contra hz
  have hb := hp b (mem_support_iff.mpr (left_ne_zero_of_mul hz))
  have hc := mem_support_iff.mpr (right_ne_zero_of_mul hz)
  have he' := congrArg (fun d ↦ d none % 3^R) he
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd ha, Nat.mod_eq_zero_of_dvd hb, zero_add,
    Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt ((monomial_le_degreeOf none hc).trans_lt hd)] at he'
  have hec := (pure_term hq hc).trans (congrArg (Finsupp.single none) he')
  rw [hec] at he
  exact hne (Prod.ext (add_right_cancel he) hec)

theorem constant_row {W : ι → κ → Form J} {g : ι → Form J}
    (hw : ∀ a j, Multiple R (W a j))
    (hg : Short R g) (hn : g ≠ 0) (hc : ∀ i, Clear (some i) g)
    (he : ∀ j, ∑ a, W a j * g a = 0) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ∀ j, ∑ a, W a j * C (z a) = 0 := by
  obtain ⟨k,hk⟩ : ∃ k, g k ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  obtain ⟨b,hb⟩ := support_nonempty.mpr hk
  have hn' := (monomial_le_degreeOf none hb).trans_lt (hg k).1
  have hbe := pure_term (fun i ↦ hc i k) hb
  refine ⟨fun a ↦ (g a).coeff b,fun h ↦ mem_support_iff.mp hb (congrFun h k),?_⟩
  intro j
  ext m
  have mulC (p : Form J) (z : ℤ) : (p * C z).coeff m = p.coeff m * z := by
    rw [mul_comm, coeff_C_mul, mul_comm]
  simp only [coeff_sum, mulC, AddMonoidAlgebra.coeff_zero]
  by_cases hm : 3^R ∣ m none
  · have hz := congrArg (fun p : Form J ↦ p.coeff (m + Finsupp.single none (b none))) (he j)
    simp only [coeff_sum, AddMonoidAlgebra.coeff_zero] at hz
    refine Eq.trans (sum_congr rfl fun a _ ↦ ?_) hz
    rw [extract_coeff (hw a j) (fun i ↦ hc i a) (hg a).1 hm hn', ← hbe]
  · apply sum_eq_zero
    intro a _
    have hz : (W a j).coeff m = 0 :=
      Classical.byContradiction fun h ↦ hm (hw a j _ (mem_support_iff.mpr h))
    rw [hz, zero_mul]

theorem descend {W : ℕ → ι → κ → Form J} (h : Steps R W)
    (hw : ∀ a j, Multiple R (W R a j))
    {g : ι → Form J} (hg : Short R g) (hn : g ≠ 0)
    (he : ∀ j, ∑ a, W 0 a j * g a = 0) :
    ∃ z : ι → ℤ, z ≠ 0 ∧ ∀ j, ∑ a, W R a j * C (z a) = 0 := by
  obtain ⟨_,hf,hz,hc,he'⟩ := project h hg hn he
  exact constant_row hw hf hz hc he'

end FloorAdelic.Projection
