module

public import FloorAdelic.SharpOrderBasis
public import Mathlib.Algebra.MvPolynomial.Monad

/-! Finite order bounds for reciprocal polynomials. Equal weights cannot
cancel in the reduced expansion, since distinct carries give distinct
monomials in the independent floor errors. With one linear form it suffices
to compare its ordinary powers. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Projection MvPolynomial Finset FloorRigidity FloorRigidity.Relation
open scoped Classical
attribute [local instance] cubicWeights

variable {M D B : ℕ} {H : MvPolynomial (Fin M) ℤ}

namespace Order

theorem leading_exact {p a : Form M} {n : ℕ}
    (h : TopTerm none n p a) (ha : a ≠ 0) : p ≠ 0 ∧ p.degreeOf none = n := by
  have hn := mul_ne_zero (pow_ne_zero n (X_ne_zero (R := ℤ) (none : Option (Fin (M+1))))) ha
  have hd : (X none ^ n * a).degreeOf none = n := by
    rw [degreeOf_mul_eq (pow_ne_zero _ (X_ne_zero _)) ha, degreeOf_X_self_pow,h.const,add_zero]
  rcases h.low with he | hl
  · rw [← sub_eq_zero.mp he]
    exact ⟨hn,hd⟩
  have h' : (-(X none ^ n * a - p)).degreeOf none < (X none ^ n * a).degreeOf none := by
    rw [degreeOf_neg,hd]
    exact hl
  have he := degreeOf_add_eq_of_degreeOf_lt h'
  rw [show X none ^ n * a + -(X none ^ n * a - p) = p by ring, hd] at he
  refine ⟨fun hz ↦ ?_, he⟩
  rw [hz,degreeOf_zero] at he
  omega

theorem expand_span {ι : Type} {P : ι → MvPolynomial (Fin M) ℤ}
    (hs : H ∈ Submodule.span ℤ (Set.range P)) :
    ∃ c : ι →₀ ℤ, H = ∑ i ∈ c.support, C (c i) * P i := by
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hs
  refine ⟨c, ?_⟩
  simpa [Finsupp.sum,zsmul_eq_mul] using hc.symm

theorem clears_sum {ι : Type} (P : ι → MvPolynomial (Fin M) ℤ)
    (F : ι → Form M) (hF : ∀ i, ClearsForm D (P i) (F i)) (c : ι →₀ ℤ) :
    ClearsForm D (∑ i ∈ c.support, C (c i) * P i)
      (∑ i ∈ c.support, C (c i) * F i) := by
  intro x hx
  simp only [map_sum,map_mul,hF _ x hx, mul_sum]
  exact sum_congr rfl fun i _ ↦ by
    simp only [evalZ,eval₂Hom_C]
    ring

/-- Pick a smallest-weight summand. All summands of greater weight vanish
in the leading coefficient, and only the chosen summand has its monomial. -/
theorem sharp_of_span {ι : Type} {T : ℕ}
    (P : ι → MvPolynomial (Fin M) ℤ) (w : ι → ℕ)
    (e : ι → Option (Fin (M+1)) →₀ ℕ) (v : ι → ℤ)
    (hs : H ∈ Submodule.span ℤ (Set.range P))
    (ht : ∀ i, AtOrder D (w i) (P i) (monomial (e i) (v i)))
    (hu : ∀ i j, w i = w j → e i = e j → i = j)
    (hb : ∀ i (x : Fin M → ℚ), (∀ j, B ≤ j.val → x j = 0) → evalZ x (P i) ≠ 0 →
      w i ≤ T ∧ ∀ j, w j ≤ w i → v j ≠ 0)
    (hn : ∃ x : Fin M → ℚ, (∀ i, B ≤ i.val → x i = 0) ∧ evalZ x H ≠ 0) :
    ∃ F : Form M, ClearsForm D H F ∧ F ≠ 0 ∧
      cost D M ≤ (shift M 1 F).degreeOf none + T := by
  obtain ⟨c,rfl⟩ := expand_span hs
  obtain ⟨x,hx,hn⟩ := hn
  obtain ⟨k,hk,hnk⟩ : ∃ k ∈ c.support, evalZ x (P k) ≠ 0 := by
    by_contra! h
    apply hn
    rw [map_sum]
    exact sum_eq_zero fun k hk ↦ by rw [map_mul,h k hk,mul_zero]
  obtain ⟨i,hi,hmin⟩ := exists_min_image c.support w ⟨k,hk⟩
  obtain ⟨hT,hv⟩ := hb k x hx hnk
  have hvi := hv i (hmin k hk)
  choose F n hF hn ht using ht
  let G := ∑ j ∈ c.support, C (c j) * F j
  let A (j : ι) : Form M :=
    if w j = w i then monomial (e j) (c j * v j) else 0
  have htop : TopTerm none (n i) (shift M 1 G) (∑ j ∈ c.support, A j) := by
    simp only [G,map_sum,map_mul,Relation.shift_C]
    apply TopTerm.sum
    intro j hj
    have h := (TopTerm.self (degreeOf_C (R := ℤ) (c j)
      (none : Option (Fin (M+1))))).mul (ht j)
    rw [zero_add,C_mul_monomial] at h
    unfold A
    split
    · rename_i he
      rwa [show n i = n j by have := hn i; have := hn j; omega]
    · exact TopTerm.small (Or.inr (h.degree.trans_lt
        (by have := hn i; have := hn j; have := hmin j hj; omega)))
  have hne : (∑ j ∈ c.support, A j) ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : Form M ↦ p.coeff (e i)) hz
    rw [coeff_sum, sum_eq_single_of_mem i hi] at hc
    · simp only [A,ite_true,coeff_monomial] at hc
      exact mul_ne_zero (Finsupp.mem_support_iff.mp hi) hvi hc
    intro j _ hj
    by_cases he : w j = w i
    · have hne : e j ≠ e i := fun h ↦ hj (hu j i he h)
      simp [A,he,coeff_monomial,hne]
    simp [A,he]
  obtain ⟨hg,hd⟩ := leading_exact htop hne
  refine ⟨G,clears_sum P F hF c, fun h ↦ hg (by rw [h,map_zero]),?_⟩
  rw [hd,← hn i]
  exact Nat.add_le_add_left ((hmin k hk).trans hT) _

end Order

open FloorAdelic.Homogeneous.Order

theorem exists_clearsForm (hD : H.totalDegree ≤ D) : ∃ F, ClearsForm D H F := by
  obtain ⟨c,rfl⟩ := expand_span (span_polynomial hD)
  choose F n hF _ _ using fun i : Index M D ↦ i.top
  exact ⟨_,clears_sum _ F hF c⟩

/-- The optimal uniform multivariable order bound. -/
theorem sharp_order (_hB : 0 < B) (_hBM : B ≤ M) (hD : H.totalDegree ≤ D)
    (hn : ∃ x : Fin M → ℚ, (∀ i, B ≤ i.val → x i = 0) ∧ evalZ x H ≠ 0) :
    ∃ F : Form M, ClearsForm D H F ∧ F ≠ 0 ∧
      cost D M ≤ (shift M 1 F).degreeOf none + 3^(B-1) * (D + D/3) := by
  refine sharp_of_span Index.poly Index.weight Index.exps Index.lead (span_polynomial hD)
    Index.top Index.unique ?_ hn
  intro i x hx hnx
  refine ⟨i.weight_bound x hx hnx,fun j _ ↦ ?_⟩
  exact prod_ne_zero_iff.mpr fun _ _ ↦ pow_ne_zero _ (by norm_num)

namespace Order

theorem linear_order (a : Fin M → ℤ) (i : Fin M) (hi : ∀ j, a j ≠ 0 → i ≤ j) :
    AtOrder 1 (3^i.val) (∑ j, C (a j) * X j) (C (a i)) := by
  choose F n hF hn ht using fun j : Fin M ↦ atOrder_X j
  refine ⟨∑ j, C (a j) * F j,n i,?_,hn i,?_⟩
  · intro x hx
    simp only [map_sum,map_mul,hF _ x hx,mul_sum]
    exact sum_congr rfl fun j _ ↦ by
      simp only [evalZ,eval₂Hom_C]
      ring
  rw [map_sum,← show (∑ j, if j = i then (C (a j) : Form M) else 0) = C (a i) by simp]
  apply TopTerm.sum
  intro j _
  rw [map_mul,Relation.shift_C]
  have h := (TopTerm.self (degreeOf_C (R := ℤ) (a j)
    (none : Option (Fin (M+1))))).mul (ht j)
  rw [zero_add,mul_one] at h
  split
  · rename_i he
    subst j
    exact h
  · rename_i hne
    by_cases hz : a j = 0
    · rw [hz,map_zero,zero_mul]
      exact TopTerm.zero _ _
    have hlt : i.val < j.val := Fin.lt_def.mp (lt_of_le_of_ne (hi _ hz) (Ne.symm hne))
    have hp : 3^i.val < (3:ℕ)^j.val := Nat.pow_lt_pow_right (by decide) hlt
    exact TopTerm.small (Or.inr (h.degree.trans_lt
      (by have := hn i; have := hn j; omega)))

theorem span_scalar (P : MvPolynomial (Fin M) ℤ) {Q : MvPolynomial (Fin 1) ℤ}
    (hD : Q.totalDegree ≤ D) :
    bind₁ (fun _ : Fin 1 ↦ P) Q ∈
      Submodule.span ℤ (Set.range (fun k : Fin (D+1) ↦ P ^ k.val)) := by
  rw [Q.as_sum,map_sum]
  apply Submodule.sum_mem
  intro b hb
  have hd := (le_totalDegree hb).trans hD
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl),Fin.sum_univ_one] at hd
  have h : P ^ b 0 ∈ Submodule.span ℤ (Set.range (fun k : Fin (D+1) ↦ P ^ k.val)) :=
    Submodule.subset_span ⟨⟨b 0,Nat.lt_succ_of_le hd⟩,rfl⟩
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp),Fin.prod_univ_one,
    map_mul,map_pow,bind₁_X_right,bind₁_C_right]
  simpa [zsmul_eq_mul] using Submodule.smul_mem _ (Q.coeff b) h

end Order

/-- Powers of one homogeneous linear form have distinct orders. -/
theorem sharp_order_scalar (hB : 0 < B) (hBM : B ≤ M)
    {Q : MvPolynomial (Fin 1) ℤ} {a : Fin M → ℤ} (hD : Q.totalDegree ≤ D)
    (he : H = bind₁ (fun _ : Fin 1 ↦ ∑ i, C (a i) * X i) Q)
    (hn : ∃ x : Fin M → ℚ, (∀ i, B ≤ i.val → x i = 0) ∧ evalZ x H ≠ 0) :
    ∃ F : Form M, ClearsForm D H F ∧ F ≠ 0 ∧
      cost D M ≤ (shift M 1 F).degreeOf none + 3^(B-1) * D := by
  let P : MvPolynomial (Fin M) ℤ := ∑ i, C (a i) * X i
  obtain ⟨i,hi,hi'⟩ : ∃ i, (∀ j : Fin M, a j ≠ 0 → i ≤ j) ∧
      (∀ j, a j ≠ 0 → a i ≠ 0) := by
    by_cases h : ∃ j, a j ≠ 0
    · obtain ⟨j,hj⟩ := h
      let s := univ.filter fun j ↦ a j ≠ 0
      have hs : s.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
      exact ⟨s.min' hs,fun k hk ↦ min'_le s k (mem_filter.mpr ⟨mem_univ _,hk⟩),
        fun _ _ ↦ (mem_filter.mp (min'_mem s hs)).2⟩
    exact ⟨⟨0,hB.trans_le hBM⟩,fun j hj ↦ (h ⟨j,hj⟩).elim,fun j hj ↦ (h ⟨j,hj⟩).elim⟩
  subst H
  refine sharp_of_span (fun k : Fin (D+1) ↦ P ^ k.val) (fun k ↦ k.val * 3^i.val)
    (fun _ ↦ 0) (fun k ↦ a i ^ k.val) (span_scalar P hD) ?_ ?_ ?_ hn
  · intro k
    have h := (linear_order a i hi).pow k.val
    rw [mul_one,← C_pow] at h
    exact h.pad (Nat.le_of_lt_succ k.isLt)
  · intro k l h _
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (3:ℕ)^i.val) h)
  · intro k x hx hnx
    by_cases hk : k.val = 0
    · simp only [hk,zero_mul,Nat.zero_le,true_and]
      intro j hj
      have hjz : j.val = 0 := (Nat.eq_zero_of_le_zero hj |> Nat.mul_eq_zero.mp).resolve_right
        (by positivity)
      rw [hjz,pow_zero]
      exact one_ne_zero
    have hP : evalZ x P ≠ 0 := fun he ↦ hnx (by rw [map_pow,he,zero_pow hk])
    obtain ⟨j,hj,hxj⟩ : ∃ j, a j ≠ 0 ∧ x j ≠ 0 := by
      by_contra! h
      apply hP
      rw [show P = _ from rfl,map_sum]
      apply sum_eq_zero
      intro j _
      by_cases hj : a j = 0
      · simp [hj]
      rw [map_mul,evalZ_X,h j hj,mul_zero]
    have hij : i.val ≤ j.val := hi j hj
    have hjB : j.val < B := lt_of_not_ge (fun h ↦ hxj (hx j h))
    refine ⟨?_,fun l _ ↦ pow_ne_zero _ ?_⟩
    · rw [mul_comm]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega))
        (Nat.le_of_lt_succ k.isLt)
    · exact hi' j hj

end FloorAdelic.Homogeneous
