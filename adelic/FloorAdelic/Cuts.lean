module

public import FloorAdelic.Rank

/-! Identifying the later power with a power of the earlier one, and
separating equations whose variables belong to disjoint intervals. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Projection
open FloorRigidity FloorRigidity.Relation MvPolynomial Finset Filter
open scoped Classical

variable {A : Base} {J R s t r : ℕ} {T S : Set ℕ}
attribute [local instance] cubicWeights

def later (R : ℕ) (i : Fin (J+1)) : Fin (J+R+1) := ⟨R+i.val,by omega⟩

def liftWindow (J R : ℕ) : Form J →+* Form (J+R) :=
  evalZ (point (X none ^ (3^R)) (fun i ↦ X (some (later R i))))

theorem eval_lift (A : Base) (R m : ℕ) (p : Form J) :
    atPower A (liftWindow J R p) m = atPower A p (m * 3^R) := by
  unfold atPower liftWindow
  rw [map_evalZ]
  congr 2
  funext i
  cases i with
  | none =>
    simp only [point, map_pow, evalZ_X,original,Base.X,pow_mul]
  | some i =>
    simp only [point,evalZ_X,original,floors,Base.X,pow_mul]
    change (⌊(((_ : ℚ)^m) ^ (3^(R+i.val) : ℕ))⌋ : ℚ) =
      (⌊(((_ : ℚ)^m) ^ (3^R : ℕ)) ^ (3^i.val : ℕ)⌋ : ℚ)
    rw [pow_add,pow_mul]

theorem lift_ne (A : Base) {p : Form J} (hp : p ≠ 0) (R : ℕ) :
    liftWindow J R p ≠ 0 := by
  have ht : Tendsto (fun m : ℕ ↦ m * 3^R) atTop atTop :=
    tendsto_atTop_mono (fun m ↦ Nat.le_mul_of_pos_right m (by positivity)) tendsto_id
  obtain ⟨m,hm⟩ := (ht.eventually (atPower_ne A hp)).exists
  intro h
  apply hm
  rw [← eval_lift, h, atPower,map_zero]

theorem multiple_lift (p : Form J) (R : ℕ) : Multiple R (liftWindow J R p) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    intro a ha
    have he : liftWindow J R (C z) = C z :=
      DFunLike.congr_fun (RingHom.ext_int ((liftWindow J R).comp C) C) z
    rw [he,support_C] at ha
    split at ha
    · simp at ha
    simp only [mem_singleton] at ha
    simp [ha]
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp =>
    rw [map_mul]
    apply hp.mul
    intro a ha
    rw [liftWindow,evalZ_X] at ha
    cases i with
    | none =>
      simp only [point,support_X_pow,mem_singleton] at ha
      simp [ha]
    | some i =>
      simp only [point,support_X,mem_singleton] at ha
      simp [ha]

def past (R : ℕ) (i : Option (Fin (J+1))) : Prop :=
  ∃ k : Fin (J+1), i = some k ∧ k.val < R

theorem lift_clear (p : Form J) (R : ℕ) (i : Option (Fin (J+R+1))) (hi : past R i) :
    pderiv i (liftWindow J R p) = 0 := by
  obtain ⟨k,rfl,hk⟩ := hi
  induction p using MvPolynomial.induction_on with
  | C z =>
    have he : liftWindow J R (C z) = C z :=
      DFunLike.congr_fun (RingHom.ext_int ((liftWindow J R).comp C) C) z
    rw [he,pderiv_C]
  | add p q hp hq => rw [map_add,map_add,hp,hq,add_zero]
  | mul_X p j hp =>
    rw [map_mul,pderiv_mul,hp,zero_mul,zero_add]
    apply mul_eq_zero_of_right
    rw [liftWindow,evalZ_X]
    cases j with
    | none => simp [point]
    | some j =>
      apply pderiv_X_of_ne
      simp [Fin.ext_iff,later]
      omega

/-- If variables split into two disjoint groups, a relation using the
second group on a matrix using the first has an integral specialization
that is still nonzero. -/
theorem disjoint_row {σ : Type} [Fintype σ] {U : σ → Prop}
    {W : Fin s → Fin r → MvPolynomial σ ℤ} {g : Fin s → MvPolynomial σ ℤ}
    (hw : ∀ i, ¬U i → ∀ a j, pderiv i (W a j) = 0)
    (hc : ∀ i, U i → Clear i g) (hn : g ≠ 0) (he : ∀ j, ∑ a, W a j * g a = 0) :
    ∃ z : Fin s → ℤ, z ≠ 0 ∧ ∀ j, ∑ a, W a j * C (z a) = 0 := by
  have h (l : Finset σ) : ∃ f : Fin s → MvPolynomial σ ℤ, f ≠ 0 ∧
      (∀ i, U i ∨ i ∈ l → Clear i f) ∧ ∀ j, ∑ a, W a j * f a = 0 := by
    induction l using Finset.induction_on with
    | empty => exact ⟨g,hn,fun i h ↦ hc i (by simpa using h),he⟩
    | insert i l _ ih =>
      obtain ⟨f,hf,hl,hq⟩ := ih
      by_cases hi : U i
      · refine ⟨f,hf,fun k hk ↦ hl k ?_,hq⟩
        simp only [mem_insert] at hk
        rcases hk with h | rfl | h
        · exact Or.inl h
        · exact Or.inl hi
        · exact Or.inr h
      let Good (v : Fin s → MvPolynomial σ ℤ) := ∀ k, U k ∨ k ∈ l → Clear k v
      have hs : LeadingStep i 0 W W := fun a j ↦ Or.inl (by simp)
      obtain ⟨v,hv,hz,hd,he'⟩ := peel (hw i hi) hs (Good := Good)
        (fun _ h k hk ↦ (h k hk).diff i) hl hf hq
      refine ⟨v,hz,fun k hk ↦ ?_,he'⟩
      simp only [mem_insert] at hk
      rcases hk with h | rfl | h
      · exact hv _ (.inl h)
      · exact hd
      · exact hv _ (.inr h)
  obtain ⟨f,hf,hl,he⟩ := h univ
  let z (a) := eval (fun _ ↦ (0:ℤ)) (f a)
  have hz (a) : C (z a) = f a := by
    apply hom_congr_vars (f₁ := C.comp (eval (fun _ ↦ (0:ℤ)))) (f₂ := RingHom.id _)
      (RingHom.ext_int _ _) _ rfl
    exact fun i hi _ ↦ (unused_iff.mp (hl i (.inr (mem_univ _)) a) hi).elim
  refine ⟨z,fun h ↦ hf (funext fun a ↦ ?_),fun j ↦ ?_⟩
  · rw [← hz,h,Pi.zero_apply,map_zero]; rfl
  · simp only [hz,he]

end FloorAdelic.Projection
