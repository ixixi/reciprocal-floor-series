module

public import FloorAdelic.Prefix
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-! Homogeneous coordinates at the prescribed degree, and the row of
polynomials obtained by translating an arbitrary window of letters. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Projection MvPolynomial Finset FloorRigidity Filter Real
open ReciprocalFloorSeries ReciprocalFloorSeries.Family
open scoped Classical
attribute [local instance] cubicWeights

variable {r D t s M B k : ℕ} {e : Fin t ≃ Word r D} {A : Base}
  {T : Set ℕ} {c : ℕ → Fin r → ℤ} {v : ℕ → ℕ → Option (Fin r) → ℤ}
  {z : ℕ → Fin s → ℤ}

/-- Padding by the coordinate 1 permits every degree at least the total degree. -/
theorem express_at_degree (P : MvPolynomial (Fin r) ℚ) {d : ℚ} (hd : d ≠ 0)
    (hD : P.totalDegree ≤ D) : Express d P D := by
  induction P using MvPolynomial.induction_on'' generalizing D with
  | C c =>
    refine ⟨fun i ↦ if i = fun _ ↦ none then c else 0,fun x ↦ ?_⟩
    rw [sum_eq_single_of_mem (fun _ ↦ none) (mem_univ _)]
    · simp [point]
    exact fun b _ hb ↦ by simp [hb]
  | monomial_add a b f ha hb hf hm =>
    have ha' : a ∉ f.support := ha
    have hdis : Disjoint (monomial a b).support f.support := by
      rw [support_monomial]
      simp [hb,ha']
    have hsub (p q : MvPolynomial (Fin r) ℚ) (h : Disjoint p.support q.support) :
        p.totalDegree ≤ (p+q).totalDegree := by
      apply totalDegree_le_of_support_subset
      exact (Finset.sdiff_eq_self_of_disjoint h) ▸ support_sdiff_support_subset_support_add p q
    obtain ⟨w,hw⟩ := hm ((hsub _ _ hdis).trans hD)
    rw [add_comm] at hD
    obtain ⟨u,hu⟩ := hf ((hsub _ _ hdis.symm).trans hD)
    exact ⟨fun i ↦ w i + u i,fun x ↦ by simp only [map_add,hw,hu,Rat.cast_add,add_mul,
      sum_add_distrib]⟩
  | mul_X p j hp =>
    by_cases hz : p = 0
    · exact ⟨fun _ ↦ 0,by simp [hz]⟩
    rw [totalDegree_mul_of_isDomain hz (X_ne_zero _),totalDegree_X] at hD
    cases D with
    | zero => omega
    | succ D =>
      obtain ⟨w,hw⟩ := hp (Nat.le_of_succ_le_succ hD)
      refine ⟨fun i ↦ if i 0 = some j then w (fun k ↦ i k.succ)/d else 0,fun x ↦ ?_⟩
      rw [map_mul,aeval_X,hw,← Equiv.sum_comp (Fin.consEquiv
        (fun _ : Fin (D+1) ↦ Option (Fin r))), Fintype.sum_prod_type,
        sum_eq_single_of_mem (some j) (mem_univ _), sum_mul]
      · refine sum_congr rfl fun i _ ↦ ?_
        simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,ite_true,
          Fin.prod_univ_succ, point,Rat.cast_div]
        have : (d : ℝ) ≠ 0 := by exact_mod_cast hd
        field_simp
      intro k _ hk
      simp [Fin.consEquiv,hk]

theorem reads_at_degree {P : MvPolynomial (Fin r) ℚ} {d : ℚ} (hd : d ≠ 0)
    (hD : P.totalDegree ≤ D) :
    ∃ (h : ℚ) (w : Word r D → ℤ), h ≠ 0 ∧ Reads d h w P := by
  obtain ⟨w,hw⟩ := express_at_degree P hd hD
  obtain ⟨h,hn,he⟩ := clear_denominators (a := w) (Set.finite_range _)
  choose a ha using he
  refine ⟨h,a,hn,fun x ↦ ?_⟩
  rw [hw,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc,← Rat.cast_mul,ha,Rat.cast_intCast]

section Translation

variable {K : Type} [CommRing K]

def offset (x : Fin r → K) : Option (Fin r) → K
  | none => 0
  | some i => x i

def translateEntry (x : Fin r → K) (i j : Option (Fin r)) :=
  (if i = j then (1 : K) else 0) + if j = none then offset x i else 0

/-- Translate all the ordered monomials, then read them in the fixed basis. -/
def translateRow (e : Fin t ≃ Word r D) (a : Fin t → ℤ) (W : Fin t → Fin s → ℤ)
    (x : Fin r → K) (j : Fin s) : K :=
  ∑ i, a i * ∑ b, tensor D (translateEntry x) (e i) (e b) * (W b j : K)

theorem map_translateRow {R : Type} [CommRing R] (φ : K →+* R) (e : Fin t ≃ Word r D)
    (a : Fin t → ℤ) (W : Fin t → Fin s → ℤ) (x : Fin r → K) (j : Fin s) :
    φ (translateRow e a W x j) = translateRow e a W (φ ∘ x) j := by
  have ho (i) : φ (offset x i) = offset (φ ∘ x) i := by cases i <;> simp [offset]
  simp only [translateRow,tensor,translateEntry,map_sum,map_mul,map_intCast,map_prod,
    map_add,apply_ite φ,map_zero,map_one,ho]

theorem translate_apply (x : Fin r → K) (v : Option (Fin r) → K) (i) :
    ∑ j, translateEntry x i j * v j = v i + offset x i * v none := by
  simp [translateEntry,add_mul,sum_add_distrib,ite_mul]

end Translation

theorem translate_degree {σ : Type} (e : Fin t ≃ Word r D) (a : Fin t → ℤ)
    (W : Fin t → Fin s → ℤ) {x : Fin r → MvPolynomial σ ℤ}
    (hx : ∀ i, (x i).totalDegree ≤ 1) (j : Fin s) :
    (translateRow e a W x j).totalDegree ≤ D := by
  have hz (n : ℤ) : (n : MvPolynomial σ ℤ).totalDegree = 0 := by
    rw [show (n : MvPolynomial σ ℤ) = C n by simp,totalDegree_C]
  have he (i j : Option (Fin r)) : (translateEntry x i j).totalDegree ≤ 1 := by
    apply (totalDegree_add _ _).trans
    apply max_le
    · split <;> simp
    · split
      · cases i with
        | none => simp [offset]
        | some i => exact hx i
      · simp
  apply totalDegree_finsetSum_le
  intro i _
  refine (totalDegree_mul _ _).trans ?_
  rw [hz,zero_add]
  apply totalDegree_finsetSum_le
  intro b _
  refine (totalDegree_mul _ _).trans ?_
  rw [hz,add_zero]
  apply (totalDegree_finsetProd _ _).trans
  exact (sum_le_sum (fun _ _ ↦ he _ _)).trans (by simp)

/-- The linear combinations of the letter reciprocals. -/
def letterForms (M : ℕ) (c : ℕ → Fin r → ℤ) (j : Fin r) : MvPolynomial (Fin M) ℤ :=
  ∑ i : Fin M, C (c i j) * X i

theorem letter_degree (M : ℕ) (c : ℕ → Fin r → ℤ) (j : Fin r) :
    (letterForms M c j).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro i _
  exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])

/-- Group the translated row according to the coordinates at the initial cut. -/
theorem translate_weighted (e : Fin t ≃ Word r D) (a : Fin t → ℤ) (W : Fin t → Fin s → ℤ)
    (x : Fin r → ℚ) (z : Fin s → ℤ) :
    ∑ j, (z j : ℚ) * translateRow e a W x j =
      ∑ i, (a i : ℚ) * ∑ b, tensor D (translateEntry x) (e i) (e b) *
        ∑ j, (z j : ℚ) * W b j := by
  simp only [translateRow,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun b _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem translate_state (e : Fin t ≃ Word r D) (x : Fin r → ℚ) (v w : Option (Fin r) → ℤ)
    {q : ℚ} (hw : ∀ i, (w i : ℚ) = q * ((v i : ℚ) + offset x i * v none)) (a : Fin t) :
    q^D * (∑ b, tensor D (translateEntry x) (e a) (e b) * (state e v b : ℚ)) =
      (state e w a : ℚ) := by
  have h := tensor_apply (translateEntry x) (fun i ↦ (v i : ℚ)) (e a)
  rw [← Equiv.sum_comp e] at h
  simp only [translate_apply] at h
  simp only [state,Int.cast_prod,hw,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin]
  rw [h]

def segmentDenom (A : Base) (k m : ℕ) : ℚ := ∏ i ∈ range k, (denom A i m : ℚ)

def segmentShift (A : Base) (c : ℕ → Fin r → ℤ) (k m : ℕ) (j : Fin r) : ℚ :=
  ∑ i ∈ range k, c i j * (denom A i m : ℚ)⁻¹

def segmentPoint (A : Base) (M k m : ℕ) (i : Fin M) : ℚ :=
  if i.val < k then (denom A i m : ℚ)⁻¹ else 0

theorem letterForms_eval (A : Base) (c : ℕ → Fin r → ℤ) (hk : k ≤ M) (m : ℕ) :
    evalZ (segmentPoint A M k m) ∘ letterForms M c = segmentShift A c k m := by
  funext j
  have hs : (range M).filter (fun i ↦ i < k) = range k := by
    ext
    simp only [mem_filter,mem_range]
    omega
  simp only [Function.comp_apply,letterForms,evalZ,map_sum,map_mul,
    eval₂Hom_C,eval₂Hom_X',Int.coe_castRingHom,segmentPoint,mul_ite,mul_zero]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ if i < k then
    (c i j : ℚ) * (denom A i m : ℚ)⁻¹ else 0),← sum_filter,hs]
  rfl

theorem chain_shift (hc : Chain A T M c v) (hk : k ≤ M) {m : ℕ} (hm : m ∈ T) (i) :
    (v k m i : ℚ) = segmentDenom A k m *
      ((v 0 m i : ℚ) + offset (segmentShift A c k m) i * v 0 m none) := by
  induction k generalizing i with
  | zero => cases i <;> simp [segmentDenom,segmentShift,offset]
  | succ k ih =>
    have hn : (denom A k m : ℚ) ≠ 0 := by exact_mod_cast (hc k hk m hm).1
    have ih' := ih (Nat.le_of_succ_le hk)
    rw [(hc k hk m hm).2,Int.cast_add,Int.cast_mul,Int.cast_mul,ih' i,ih' none]
    cases i <;>
      simp [segmentDenom,segmentShift,prod_range_succ,sum_range_succ,offset,entry.pointInt] <;>
      field_simp
    ring

/-- One translated row serves both the intermediate and the final cuts. -/
theorem row_at_cut (hc : Chain A T M c v) (hk : k ≤ M) {m : ℕ} (hm : m ∈ T)
    (a : Fin t → ℤ) {d : ℤ} {W : Fin t → Fin s → ℤ}
    (hw : ∀ b, d * stage e v 0 m b = ∑ j, z m j * W b j) :
    segmentDenom A k m ^ D *
      weighted (translateRow e a W (letterForms M c)) (z m) (segmentPoint A M k m) =
      d * ((∑ i, a i * stage e v k m i : ℤ) : ℚ) := by
  have hw' (b) : (d : ℚ) * state e (v 0 m) b = ∑ j, (z m j : ℚ) * W b j := by
    exact_mod_cast hw b
  simp only [weighted,map_translateRow,letterForms_eval A c hk,translate_weighted,← hw',
    Int.cast_sum,Int.cast_mul,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  have h := translate_state e (segmentShift A c k m) (v 0 m) (v k m) (chain_shift hc hk hm) i
  unfold stage
  rw [← h]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ ↦ by ring

end FloorAdelic.Homogeneous
