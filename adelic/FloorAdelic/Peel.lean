module

public import FloorAdelic.Projection

/-! Project a relation through a translation by a vector divided by a
floor. Only the leading term of the cleared translation is needed. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Projection
open FloorRigidity FloorRigidity.Relation MvPolynomial Finset
open scoped Classical

variable {σ ι κ : Type} {J R D : ℕ} {i : σ} {p q : MvPolynomial σ ℤ}
attribute [local instance] cubicWeights

/-- Strict degree bound, including the empty support when the bound is zero. -/
def Low (i : σ) (D : ℕ) (p : MvPolynomial σ ℤ) := p = 0 ∨ p.degreeOf i < D

theorem Low.zero (i : σ) (D : ℕ) : Low i D 0 := Or.inl rfl

theorem Low.add (hp : Low i D p) (hq : Low i D q) : Low i D (p+q) := by
  rcases hp with rfl|hp
  · simpa using hq
  rcases hq with rfl|hq
  · rw [add_zero]; exact Or.inr hp
  exact Or.inr ((degreeOf_add_le _ _ _).trans_lt (max_lt hp hq))

theorem Low.sum (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (h : ∀ a ∈ s, Low i D (f a)) : Low i D (∑ a ∈ s, f a) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact Low.zero _ _
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih (fun b hb ↦ h b (mem_insert_of_mem hb)))

theorem Low.mul {k : ℕ} (hp : Low i D p) (hq : q.degreeOf i ≤ k) :
    Low i (D+k) (p*q) := by
  rcases hp with rfl|hp
  · exact Or.inl (zero_mul _)
  exact Or.inr ((degreeOf_mul_le _ _ _).trans_lt (Nat.add_lt_add_of_lt_of_le hp hq))

theorem Low.cancel {k : ℕ} (h : Low i (D+k) (X i ^ D * p)) : Low i k p := by
  by_cases hp : p = 0
  · exact Or.inl hp
  have hn := pow_ne_zero D (X_ne_zero (R := ℤ) i)
  have he := h.resolve_left (mul_ne_zero hn hp)
  rw [degreeOf_mul_eq hn hp, degreeOf_X_self_pow] at he
  exact Or.inr (by omega)

theorem Low.diff (h : Low i (D+1) p) : Low i D (pderiv i p) := by
  by_cases hd : pderiv i p = 0
  · exact Or.inl hd
  have := h.resolve_left fun hp ↦ hd (by rw [hp,map_zero])
  exact Or.inr (by have := derivative_lt hd; omega)

theorem Low.eq (h : Low i 0 p) : p = 0 := h.resolve_right (Nat.not_lt_zero _)

theorem diff_degree (hp : 0 < p.degreeOf i) :
    p.degreeOf i ≤ (pderiv i p).degreeOf i + 1 := by
  rw [degreeOf_eq_sup] at hp ⊢
  obtain ⟨m,hm,hg⟩ := (Finset.le_sup_iff hp).mp le_rfl
  have hle : Finsupp.single i 1 ≤ m := Finsupp.single_le_iff.mpr (hp.trans_le hg)
  have hc : m - Finsupp.single i 1 ∈ (pderiv i p).support := by
    rw [mem_support_iff, coeff_pderiv, tsub_add_cancel_of_le hle]
    exact mul_ne_zero (mem_support_iff.mp hm) (by positivity)
  have he := monomial_le_degreeOf i hc
  simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at he
  exact hg.trans (by omega)

variable [Fintype ι]
def Clear (i : σ) (g : ι → MvPolynomial σ ℤ) := ∀ a, pderiv i (g a) = 0

def Short (R : ℕ) (g : ι → Form J) := ∀ a, (g a).degreeOf none < 3^R ∧
    (shift J 1 (g a)).degreeOf none < 3^R

omit [Fintype ι] in
theorem Clear.diff {j : σ} {g : ι → MvPolynomial σ ℤ}
    (h : Clear j g) (i : σ) : Clear j (fun a ↦ pderiv i (g a)) := by
  intro a
  have he := unused_iff.mp (h a)
  rw [mem_vars_iff_degreeOf_ne_zero, not_not] at he
  rw [unused_iff, mem_vars_iff_degreeOf_ne_zero, not_not]
  exact Nat.eq_zero_of_le_zero ((derivative_le _ _ _).trans_eq he)

omit [Fintype ι] in
theorem Short.diff {g : ι → Form J} (h : Short R g) (i : Fin (J+1)) :
    Short R (fun a ↦ pderiv (some i) (g a)) := by
  intro a
  rw [← derivative_shift]
  exact ⟨(derivative_le _ _ _).trans_lt (h a).1, (derivative_le _ _ _).trans_lt (h a).2⟩


/-- Project a nonzero row onto the top coefficient in one variable.
The same choice of derivatives works for all output columns. -/
theorem top_row {g : ι → MvPolynomial σ ℤ} {W : ι → κ → MvPolynomial σ ℤ}
    (hW : ∀ a j, pderiv i (W a j) = 0)
    {Good : (ι → MvPolynomial σ ℤ) → Prop}
    (step : ∀ f, Good f → Good (fun a ↦ pderiv i (f a)))
    (hg : Good g) (hn : g ≠ 0)
    (hd : ∀ a, (g a).degreeOf i ≤ D) (he : ∃ a, (g a).degreeOf i = D)
    (hl : ∀ j, Low i D (∑ a, W a j * g a)) :
    ∃ f, Good f ∧ f ≠ 0 ∧ Clear i f ∧ ∀ j, ∑ a, W a j * f a = 0 := by
  induction D generalizing g with
  | zero =>
    refine ⟨g,hg,hn,fun a ↦ ?_,fun j ↦ (hl j).eq⟩
    rw [unused_iff, mem_vars_iff_degreeOf_ne_zero, not_not]
    exact Nat.eq_zero_of_le_zero (hd a)
  | succ D ih =>
    obtain ⟨a,ha⟩ := he
    let f := fun b ↦ pderiv i (g b)
    have hn' : f a ≠ 0 := by
      intro hz
      have ht := unused_iff.mp hz
      rw [mem_vars_iff_degreeOf_ne_zero, not_not, ha] at ht
      omega
    have hb (b) : (f b).degreeOf i ≤ D := by
      by_cases hb : f b = 0
      · simp [hb]
      exact Nat.le_of_lt_succ ((derivative_lt hb).trans_le (hd b))
    have hm := diff_degree (show 0 < (g a).degreeOf i by omega)
    change _ ≤ (f a).degreeOf i + 1 at hm
    refine ih (step g hg) (fun h ↦ hn' (congrFun h a)) hb
      ⟨a, le_antisymm (hb a) (by change D ≤ (f a).degreeOf i; omega)⟩ ?_
    intro j
    simpa only [map_sum, pderiv_mul, hW, zero_mul, zero_add] using (hl j).diff

/-- The error relative to multiplication by Y^D has degree strictly
less than D. No condition on the other variables is required. -/
def LeadingStep (i : σ) (D : ℕ) (W V : ι → κ → MvPolynomial σ ℤ) :=
  ∀ a j, Low i D (X i ^ D * W a j - V a j)

theorem peel {g : ι → MvPolynomial σ ℤ} {W V : ι → κ → MvPolynomial σ ℤ}
    (hW : ∀ a j, pderiv i (W a j) = 0) (hv : LeadingStep i D W V)
    {Good : (ι → MvPolynomial σ ℤ) → Prop}
    (step : ∀ f, Good f → Good (fun a ↦ pderiv i (f a)))
    (hg : Good g) (hn : g ≠ 0) (he : ∀ j, ∑ a, V a j * g a = 0) :
    ∃ f, Good f ∧ f ≠ 0 ∧ Clear i f ∧ ∀ j, ∑ a, W a j * f a = 0 := by
  have ht : Nonempty ι := by
    by_contra! ht
    exact hn (funext fun a ↦ isEmptyElim a)
  obtain ⟨k,_,hk⟩ := exists_max_image univ (fun a ↦ (g a).degreeOf i) univ_nonempty
  refine top_row hW step hg hn (fun a ↦ hk a (mem_univ _)) ⟨k,rfl⟩ ?_
  intro j
  apply Low.cancel (D := D)
  have h := Low.sum univ (fun a ↦ (X i ^ D * W a j - V a j) * g a)
    (fun a _ ↦ (hv a j).mul (hk a (mem_univ _)))
  simpa only [sub_mul, mul_assoc, sum_sub_distrib, he, sub_zero, mul_sum] using h

/-- Each backward step introduces just one new floor. -/
def Steps (R : ℕ) (W : ℕ → ι → κ → Form J) :=
  ∀ k, k < R → ∃ (i : Fin (J+1)) (d : ℕ), i.val = k ∧
    (∀ a j, pderiv (some i) (W (k+1) a j) = 0) ∧
    LeadingStep (some i) d (W (k+1)) (W k)

/-- Remove all earlier floors. The two bounds survive even when
different row entries attain the maxima at different places. -/
theorem project {W : ℕ → ι → κ → Form J} (h : Steps R W)
    {g : ι → Form J} (hg : Short R g) (hn : g ≠ 0)
    (he : ∀ j, ∑ a, W 0 a j * g a = 0) :
    ∃ f : ι → Form J, Short R f ∧ f ≠ 0 ∧
      (∀ i, Clear (some i) f) ∧ ∀ j, ∑ a, W R a j * f a = 0 := by
  suffices hall : ∀ k ≤ R, ∃ f, Short R f ∧ f ≠ 0 ∧
      (∀ i : Fin (J+1), i.val < k → Clear (some i) f) ∧
      ∀ j, ∑ a, W k a j * f a = 0 by
    obtain ⟨f,hf,hz,hl,he⟩ := hall R le_rfl
    exact ⟨f,hf,hz,fun i a ↦ short (hf a).1 (hf a).2 (fun k hk ↦ hl k hk a) i,he⟩
  intro k
  induction k with
  | zero => exact fun _ ↦ ⟨g,hg,hn,fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,he⟩
  | succ k ih =>
    intro hk
    obtain ⟨f,hf,hz,hl,he⟩ := ih (Nat.le_of_succ_le hk)
    obtain ⟨i,d,hi,hw,hv⟩ := h k hk
    let Good (v : ι → Form J) := Short R v ∧
      ∀ l : Fin (J+1), l.val < k → Clear (some l) v
    obtain ⟨f',⟨ha,hb⟩,hc,hd,he'⟩ := peel hw hv (Good := Good)
      (fun _ hv ↦ ⟨hv.1.diff i,fun l h ↦ (hv.2 l h).diff _⟩) ⟨hf,hl⟩ hz he
    refine ⟨f',ha,hc,?_,he'⟩
    intro l h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with h'|h'
    · exact hb _ h'
    rw [show l = i from Fin.ext (h'.trans hi.symm)]
    exact hd

end FloorAdelic.Projection
