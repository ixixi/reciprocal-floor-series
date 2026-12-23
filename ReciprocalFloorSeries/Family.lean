module

public import ReciprocalFloorSeries.Lower
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Algebraic independence from an estimate on polynomial evaluations at
finite prefixes. The coefficient rows may include zeros. -/

@[expose] public section
noncomputable section

open Filter MvPolynomial
open scoped Topology

namespace ReciprocalFloorSeries.Family
open Bounds

variable {r : ℕ} {A : ℝ} {a : ℕ → Fin r → ℚ}

def sums (A : ℝ) (a : ℕ → Fin r → ℚ) (i : Fin r) := series A (fun n => a n i)
def partialSums (A : ℝ) (a : ℕ → Fin r → ℚ) (n : ℕ) (i : Fin r) :=
  truncation A (fun k => a k i) n

/-- Require nonzero rational linear forms to detect infinitely many rows. -/
def Detects (a : ℕ → Fin r → ℚ) : Prop :=
  ∀ c : Fin r → ℚ, c ≠ 0 → ∃ᶠ n in atTop, ∑ i, c i * a n i ≠ 0

def translate (x : Fin r → ℝ) (v : Fin r → ℚ) (s : ℚ) : Fin r → ℝ := fun i =>
  x i + ↑(s * v i)
private theorem translate_eq (x : Fin r → ℝ) (v : Fin r → ℚ) (s : ℚ) :
    translate x v s = fun i => x i + ↑(s * v i) := rfl

/-- A finite-prefix implication. Look ahead L stages before testing for
smallness. The conclusion concerns the prefix before those L stages. -/
def PrefixEstimate (A : ℝ) : Prop :=
  ∀ (r : ℕ) (S : Set (Fin r → ℚ)), S.Finite →
  ∀ (P : MvPolynomial (Fin r) ℚ) (C : ℝ), ∃ L : ℕ, ∀ᶠ n in atTop,
    ∀ a : ℕ → Fin r → ℚ, (∀ j < n+L, a j ∈ S) →
    |aeval (partialSums A a (n+L)) P| ≤ C / height A (n+L) →
    aeval (partialSums A a n) P = 0

theorem recurrent_span (hf : (Set.range a).Finite) (ha : Detects a) :
    Submodule.span ℚ {v | ∃ᶠ n in atTop, a n = v} = ⊤ := by
  classical
  by_contra h
  obtain ⟨f,hf',hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let c (i : Fin r) := f (fun j => if i = j then 1 else 0)
  have he (v : Fin r → ℚ) : f v = ∑ i, c i * v i := by
    rw [LinearMap.pi_apply_eq_sum_univ]
    simp [smul_eq_mul, c, mul_comm]
  have hc : c ≠ 0 := fun hh => hf' (LinearMap.ext fun v => by simp [he, hh])
  have hn : ∀ᶠ n in atTop, ∀ v ∈ Set.range a, a n = v → f v = 0 := by
    rw [hf.eventually_all]
    intro v _
    by_cases hv : ∃ᶠ n in atTop, a n = v
    · exact Eventually.of_forall fun _ _ => hker (Submodule.subset_span hv)
    · exact (not_frequently.mp hv).mono fun _ hne hv' => (hne hv').elim
  obtain ⟨n,hne,hn'⟩ := ((ha c hc).and_eventually hn).exists
  exact hne ((he _).symm.trans (hn' _ (Set.mem_range_self n) rfl))

theorem continuous_aeval (P : MvPolynomial (Fin r) ℚ) :
    Continuous fun x : Fin r → ℝ => aeval x P := by
  simpa only [eval_map, aeval_def] using continuous_eval (P.map (algebraMap ℚ ℝ))

/-- Closure of the ideal of relations under translation in the recurrent
directions makes its zero set contain every rational translate. -/
theorem independent_of_translates {x : Fin r → ℝ}
    (hf : (Set.range a).Finite) (ha : Detects a)
    (ht : ∀ P : MvPolynomial (Fin r) ℚ, aeval x P = 0 →
      ∀ v, (∃ᶠ n in atTop, a n = v) → ∀ s, aeval (translate x v s) P = 0) :
    AlgebraicIndependent ℚ x := by
  have all (v : Fin r → ℚ) : ∀ (P : MvPolynomial (Fin r) ℚ), aeval x P = 0 →
      ∀ s, aeval (translate x v s) P = 0 := by
    have hv : v ∈ Submodule.span ℚ {w | ∃ᶠ n in atTop, a n = w} := by
      rw [recurrent_span hf ha]; trivial
    induction hv using Submodule.span_induction with
    | mem w hw => exact fun P hP => ht P hP w hw
    | zero => intro P hP s; simpa [translate_eq] using hP
    | add v w _ _ ihv ihw =>
      intro P hP s
      let Q := bind₁ (fun i => X i + MvPolynomial.C (s*w i)) P
      have he (z : Fin r → ℝ) : aeval z Q = aeval (translate z w s) P := by
        simp [Q, aeval_bind₁, translate_eq]
      have hh := ihv Q (by rw [he]; exact ihw P hP s) s
      rw [he] at hh
      have hid : translate (translate x v s) w s = translate x (v+w) s := by
        funext i
        simp [translate_eq, mul_add, add_assoc]
      rwa [hid] at hh
    | smul c v _ ih =>
      intro P hP s
      simpa [translate_eq, mul_assoc] using ih P hP (s*c)
  rw [algebraicIndependent_iff]
  intro P hP
  have hd : DenseRange (fun v : Fin r → ℚ => fun i => (v i : ℝ)) :=
    DenseRange.piMap (f := fun _ : Fin r => fun q : ℚ => (q : ℝ)) fun _ => Rat.denseRange_cast
  have he : (fun z : Fin r → ℝ => aeval (x + z) P) = fun _ => 0 := by
    refine hd.equalizer ((continuous_aeval P).comp (continuous_const.add continuous_id)) continuous_const ?_
    funext v
    simpa [translate_eq, Function.comp_def, Pi.add_def] using all v P hP 1
  apply map_injective (algebraMap ℚ ℝ) (FaithfulSMul.algebraMap_injective ℚ ℝ)
  rw [map_zero]
  apply MvPolynomial.funext
  intro y
  simpa [eval_map, aeval_def] using congrFun he (y - x)

theorem prefix_error (hA : 1 < A) (hf : (Set.range a).Finite)
    (P : MvPolynomial (Fin r) ℚ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      |aeval (partialSums A a n) P - aeval (sums A a) P| ≤ B / height A n := by
  have coord (i : Fin r) : ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      |partialSums A a n i - sums A a i| ≤ B / height A n := by
    obtain ⟨M,hM⟩ := (hf.image fun v : Fin r → ℚ => |(v i : ℝ)|).bddAbove
    have hc (j : ℕ) : |(a j i : ℝ)| ≤ |M|+1 :=
      (hM (Set.mem_image_of_mem (fun v : Fin r → ℚ => |(v i : ℝ)|) (Set.mem_range_self j))).trans
        ((le_abs_self M).trans (by linarith))
    have := sub_pos.mpr (inv_lt_one_of_one_lt₀ hA)
    refine ⟨2 * (|M|+1) * (1 - A⁻¹)⁻¹, by positivity, fun n => ?_⟩
    rw [abs_sub_comm]
    exact error_bound (a := fun j => a j i) hA (by positivity) hc n
  induction P using MvPolynomial.induction_on with
  | C c => exact ⟨0, le_rfl, by simp⟩
  | add P Q hP hQ =>
    obtain ⟨B,hB,hb⟩ := hP
    obtain ⟨D,hD,hd⟩ := hQ
    refine ⟨B+D,by positivity,fun n => ?_⟩
    rw [map_add, map_add, add_sub_add_comm, add_div]
    exact (abs_add_le _ _).trans (add_le_add (hb n) (hd n))
  | mul_X P i hP =>
    obtain ⟨B,hB,hb⟩ := hP
    obtain ⟨D,hD,hd⟩ := coord i
    let z := aeval (sums A a) P
    refine ⟨B * (D + |sums A a i|) + |z| * D, by positivity, fun n => ?_⟩
    have hi : |partialSums A a n i| ≤ D + |sums A a i| :=
      sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans ((hd n).trans
        (div_le_self hD (height_one hA n))))
    rw [map_mul, map_mul, aeval_X, aeval_X]
    let w := aeval (partialSums A a n) P
    change |w * _ - z * _| ≤ _
    rw [show w * partialSums A a n i - z * sums A a i =
      (w-z) * partialSums A a n i + z * (partialSums A a n i - sums A a i) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, add_div, mul_div_right_comm B, mul_div_assoc |z|]
    exact add_le_add (mul_le_mul (hb n) hi (abs_nonneg _) (by
      have := height_one hA n; exact div_nonneg hB (by linarith)))
      (mul_le_mul_of_nonneg_left (hd n) (abs_nonneg _))

theorem partial_tendsto (hA : 1 < A) (hf : (Set.range a).Finite) :
    Tendsto (partialSums A a) atTop (𝓝 (sums A a)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  obtain ⟨D,hD,hd⟩ := prefix_error hA hf (X i)
  simp only [aeval_X] at hd
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
    (tendsto_const_nhds.div_atTop (height_tendsto hA) (a := D))
  rw [Real.norm_eq_abs]
  exact hd n

end ReciprocalFloorSeries.Family
