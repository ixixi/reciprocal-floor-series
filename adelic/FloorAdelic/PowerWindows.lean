module

public import FloorAdelic.Graph

/-! Weighted windows for Lemmas 2.1 and 2.3. The order, substitution
and basis arguments adapt FloorRigidity/RelationsOrder.lean, RelationsShift.lean,
RelationsGerms.lean and RelationsBasis.lean from rational-power-floor-rigidity
a147eebc0af28253edcc41e120dff2aa98cf0581 to rational coefficients and any number
of powers. No distinguished floor or modulus is needed. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.GeneralWeights

open FloorRigidity FloorRigidity.Adelic FloorRigidity.Filtration
open FloorRigidity.Relation (Place chart localX controlled_X sum_localX)
open Filter Finset MvPolynomial Real
open scoped Classical

/-- Only positivity is needed in the window calculations. -/
class Powers (J : ℕ) where
  value : Fin J → ℕ
  pos : ∀ i, 0 < value i

def orders (J : ℕ) [Powers J] : Fin J → ℕ := Powers.value

theorem orders_pos (J : ℕ) [Powers J] : ∀ i, 0 < orders J i := Powers.pos

abbrev Poly (J : ℕ) := MvPolynomial (Option (Fin J)) ℚ

section
variable {J s : ℕ} [Powers J]

def floorAtPower (x : ℚ) (j : Fin J) : ℤ := ⌊x ^ orders J j⌋

def sample (J : ℕ) [Powers J] (x : ℚ) : Option (Fin J) → ℚ :=
  point x (fun j ↦ floorAtPower x j)

def combine (G : Fin s → Poly J) (u : Fin s → ℤ) (z : Option (Fin J) → ℚ) : ℚ :=
  ∑ i, (u i : ℚ) * eval z (G i)

def substituteErrors (J : ℕ) [Powers J] : Poly J →+* Poly J :=
  eval₂Hom C (point (X none : Poly J) (fun j ↦ X (some j) + X none ^ orders J j))

def relationDegree (G : Fin s → Poly J) : ℕ :=
  univ.sup fun i ↦ (G i).support.sup fun ν ↦ monomialWeight (orders J) ν

/-- The first condition allows finitely many exceptional indices. -/
def PrincipalOn (A : Base) (T : Set ℕ) (u : ℕ → Fin s → ℤ)
    (G : Fin s → Poly J) : Prop :=
  (∀ᶠ m in atTop, m ∈ T → combine G (u m) (sample J (A.X m)) = 0) ∧
  ∀ H : Fin s → Poly J,
    {m ∈ T | combine H (u m) (sample J (A.X m)) = 0}.Infinite →
    ∃ Q : Poly J, ∀ i, H i = Q * G i

def Nonvanishing (A : Base) (J : ℕ) [Powers J] (T : Set ℕ)
    (u : ℕ → Fin s → ℤ) : Prop :=
  ∀ H : Fin s → Poly J, H ≠ 0 →
    {m ∈ T | combine H (u m) (sample J (A.X m)) = 0}.Finite

end

section
open Finset MvPolynomial
open scoped Pointwise

abbrev Vars (J : ℕ) := Option (Fin J)
abbrev Exp (J : ℕ) := Vars J →₀ ℕ
abbrev Key (J : ℕ) := ℝ ×ₗ Lex (Fin (J + 1) → ℤ)

variable {J s M D : ℕ} [Powers J] {p q : Poly J} {a b : Exp J}

def key (w : Exp J → ℝ) (a : Exp J) : Key J :=
  toLex (w a, toLex (fun i ↦ (a (_root_.finSuccEquiv J i) : ℤ)))

omit [Powers J] in
theorem key_injective (w : Exp J → ℝ) : Function.Injective (key w) := by
  intro a b h
  have he := toLex.injective (congrArg Prod.snd (toLex.injective h))
  ext j
  obtain ⟨i, rfl⟩ := (_root_.finSuccEquiv J).surjective j
  exact Int.ofNat_injective (congrFun he i)

omit [Powers J] in
theorem key_add {w : Exp J → ℝ} (h : ∀ a b, w (a + b) = w a + w b) (a b : Exp J) :
    key w (a + b) = key w a + key w b := by
  unfold key
  rw [← toLex_add]
  apply toLex.injective
  refine Prod.ext (h a b) ?_
  change toLex _ = toLex _ + toLex _
  rw [← toLex_add]
  apply congrArg toLex
  funext i
  simp

def Leads (w : Exp J → ℝ) (p : Poly J) (a : Exp J) : Prop :=
  a ∈ p.support ∧ ∀ b ∈ p.support, key w b ≤ key w a

variable {w : Exp J → ℝ}

omit [Powers J] in
theorem exists_leads (w : Exp J → ℝ) (hp : p ≠ 0) : ∃ a, Leads w p a := by
  obtain ⟨a, ha, h⟩ := p.support.exists_max_image (key w) (support_nonempty.mpr hp)
  exact ⟨a, ha, h⟩

omit [Powers J] in
theorem Leads.max (h : Leads w p a) (hb : b ∈ p.support) : w b ≤ w a :=
  Prod.Lex.monotone_fst _ _ (h.2 b hb)

omit [Powers J] in
theorem Leads.strict (h : Leads w p a) (hb : b ∈ p.support) (hne : b ≠ a) :
    key w b < key w a :=
  lt_of_le_of_ne (h.2 b hb) ((key_injective w).ne hne)

omit [Powers J] in
theorem Leads.add_mem (hw : ∀ a b, w (a + b) = w a + w b)
    (ha : Leads w p a) (hb : Leads w q b) : a + b ∈ (p * q).support := by
  rw [mem_support_iff, coeff_mul, sum_eq_single_of_mem (a, b) (mem_antidiagonal.mpr rfl)]
  · exact mul_ne_zero (mem_support_iff.mp ha.1) (mem_support_iff.mp hb.1)
  rintro ⟨i, j⟩ hij hne
  have he : i + j = a + b := mem_antidiagonal.mp hij
  change p.coeff i * q.coeff j = 0
  by_contra hn
  have hi := mem_support_iff.mpr (left_ne_zero_of_mul hn)
  have hj := mem_support_iff.mpr (right_ne_zero_of_mul hn)
  have hia : i ≠ a := by
    rintro rfl
    exact hne (Prod.ext rfl (add_left_cancel he))
  have ht := add_lt_add_of_lt_of_le (ha.strict hi hia) (hb.2 _ hj)
  rw [← key_add hw, ← key_add hw, he] at ht
  exact lt_irrefl _ ht

def wt (a : Exp J) : ℕ := monomialWeight (orders J) a

theorem wt_add (a b : Exp J) : wt (a + b) = wt a + wt b := by
  simp only [wt, monomialWeight, Finsupp.add_apply, mul_add, sum_add_distrib]
  omega

def window (J M : ℕ) [Powers J] : Finset (Exp J) :=
  (monomialWindow (orders J) M).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem window_card (J M : ℕ) [Powers J] : (window J M).card = monomialCount (orders J) M :=
  card_map _

theorem mem_window : a ∈ window J M ↔ wt a ≤ M := by
  have hw : ∀ j, 0 < orders J j := orders_pos J
  simp only [window, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.symm_apply_eq,
    exists_eq_right, mem_monomialWindow hw]
  rfl

def Fits (p : Poly J) (M : ℕ) : Prop := ∀ a ∈ p.support, wt a ≤ M

theorem fits_relationDegree (G : Fin s → Poly J) (i : Fin s) :
    Fits (G i) (relationDegree G) := by
  intro a ha
  exact le_trans (le_sup (f := fun ν : Exp J ↦ wt ν) ha)
    (le_sup (f := fun j ↦ (G j).support.sup wt) (mem_univ i))

/-- Any polynomial multiplier of a nonzero generator fitting the large
window lies in the smaller window. -/
theorem multiplier_fits {G : Fin s → Poly J} (hG : ∃ i, G i ≠ 0)
    (h : ∀ i, Fits (q * G i) M) : Fits q (M - relationDegree G) := by
  by_cases hq : q = 0
  · simp [Fits, hq]
  let w : Exp J → ℝ := fun a ↦ wt a
  have hw : ∀ a b, w (a + b) = w a + w b := by simp [w, wt_add]
  obtain ⟨a, ha⟩ := exists_leads w hq
  have hbound (i : Fin s) (hi : G i ≠ 0) :
      wt a + ((G i).support.sup wt) ≤ M := by
    obtain ⟨b, hb⟩ := exists_leads w hi
    have hle := h i (a + b) (Leads.add_mem hw ha hb)
    rw [wt_add] at hle
    apply le_trans _ hle
    exact Nat.add_le_add_left (Finset.sup_le_iff.mpr fun _ hm ↦ Nat.cast_le.mp (hb.max hm)) _
  obtain ⟨i, hi⟩ := hG
  have hle : wt a ≤ M := (Nat.le_add_right ..).trans (hbound i hi)
  have hd : relationDegree G ≤ M - wt a := by
    apply Finset.sup_le_iff.mpr
    intro j _
    by_cases hj : G j = 0
    · simp [hj]
    exact Nat.le_sub_of_add_le' (hbound j hj)
  intro b hb
  have hba : wt b ≤ wt a := Nat.cast_le.mp (ha.max hb)
  omega

end

section
open Finset MvPolynomial
open scoped Pointwise

variable {J M N : ℕ} [Powers J] {p q : Poly J}

def shift (J : ℕ) [Powers J] (k : ℤ) : Poly J →+* Poly J :=
  eval₂Hom C (point (X none) (fun j ↦ X (some j) + C (k : ℚ) * X none ^ orders J j))

@[simp] theorem shift_X (k : ℤ) (i : Vars J) :
    shift J k (X i) =
      point (X none) (fun j ↦ X (some j) + C (k : ℚ) * X none ^ orders J j) i :=
  eval₂Hom_X' _ _ _

@[simp] theorem shift_C (k : ℤ) (z : ℚ) : shift J k (C z) = C z :=
  eval₂Hom_C _ _ _

@[simp] theorem shift_zero (p : Poly J) : shift J 0 p = p := by
  have he : shift J 0 = RingHom.id _ := by
    apply ringHom_ext (shift_C _)
    rintro (_ | i) <;> simp [point]
  rw [he, RingHom.id_apply]

@[simp] theorem shift_one (p : Poly J) : shift J 1 p = substituteErrors J p := by
  simp [shift, substituteErrors]

theorem shift_add (p : Poly J) (k l : ℤ) :
    shift J k (shift J l p) = shift J (k + l) p := by
  have he : (shift J k).comp (shift J l) = shift J (k + l) := by
    apply ringHom_ext
    · intro z; simp
    rintro (_ | i) <;> simp [point]
    ring
  exact DFunLike.congr_fun he p

@[simp] theorem shift_cancel (p : Poly J) (k : ℤ) : shift J k (shift J (-k) p) = p := by
  rw [shift_add, add_neg_cancel, shift_zero]

theorem shift_injective (k : ℤ) : Function.Injective (shift J k) := by
  intro p q h
  have h' := congrArg (shift J (-k)) h
  simpa only [shift_add, neg_add_cancel, shift_zero] using h'

theorem Fits.mono (h : Fits p M) (hm : M ≤ N) : Fits p N :=
  fun a ha ↦ (h a ha).trans hm

theorem Fits.add (h : Fits p M) (g : Fits q M) : Fits (p + q) M := by
  intro a ha
  exact (mem_union.mp (support_add ha)).elim (h a) (g a)

theorem Fits.mul (h : Fits p M) (g : Fits q N) : Fits (p * q) (M + N) := by
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul _ _ ha)
  rw [wt_add]
  exact Nat.add_le_add (h _ hb) (g _ hc)

theorem fits_monomial (a : Exp J) (z : ℚ) : Fits (monomial a z) (wt a) := by
  intro b hb
  exact (congrArg wt (mem_singleton.mp (support_monomial_subset hb))).le

theorem fits_C (z : ℚ) : Fits (C z : Poly J) 0 := by
  simpa only [wt, monomialWeight, C_apply, Finsupp.zero_apply, mul_zero, sum_const_zero,
    zero_add] using (fits_monomial (J := J) 0 z)

theorem fits_one : Fits (1 : Poly J) 0 := by simpa using (fits_C (J := J) 1)

theorem Fits.pow (h : Fits p M) (n : ℕ) : Fits (p ^ n) (M * n) := by
  induction n with
  | zero => simpa using (fits_one (J := J))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

theorem fits_prod {ι : Type*} (s : Finset ι) (f : ι → Poly J) (d : ι → ℕ)
    (hf : ∀ i, Fits (f i) (d i)) : Fits (∏ i ∈ s, f i) (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (fits_one (J := J))
  | @insert i s hi ih =>
    rw [prod_insert hi, sum_insert hi]
    exact (hf i).mul ih

theorem fits_sum {ι : Type*} (s : Finset ι) (f : ι → Poly J)
    (hf : ∀ i ∈ s, Fits (f i) M) : Fits (∑ i ∈ s, f i) M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Fits]
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))

def varWeight (J : ℕ) [Powers J] : Vars J → ℕ := point 1 (orders J)

theorem fits_X (i : Vars J) : Fits (X i : Poly J) (varWeight J i) := by
  have h := fits_monomial (Finsupp.single i 1) 1
  have he : wt (J := J) (Finsupp.single i 1) = varWeight J i := by
    cases i <;> simp [wt, monomialWeight, varWeight, point, Finsupp.single_apply]
  rw [he] at h
  exact h

theorem fits_shift_X (k : ℤ) (i : Vars J) : Fits (shift J k (X i)) (varWeight J i) := by
  rw [shift_X]
  cases i with
  | none => exact fits_X none
  | some j =>
    apply (fits_X (some j)).add
    simpa [varWeight, point] using (fits_C k).mul
      ((fits_X (J := J) none).pow (orders J j))

theorem fits_shift_monomial (k : ℤ) (z : ℚ) (a : Exp J) :
    Fits (shift J k (monomial a z)) (wt a) := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp), map_mul, shift_C, map_prod]
  have h := fits_prod univ (fun i ↦ shift J k (X i ^ a i)) (fun i ↦ varWeight J i * a i)
    (fun i ↦ by rw [map_pow]; exact (fits_shift_X k i).pow (a i))
  simpa only [zero_add, Fintype.sum_option, varWeight, point, one_mul, wt, monomialWeight]
    using (fits_C z).mul h

theorem Fits.shifted (h : Fits p M) (k : ℤ) : Fits (shift J k p) M := by
  rw [p.as_sum, map_sum]
  exact fits_sum _ _ fun i hi ↦ (fits_shift_monomial k _ i).mono (h _ hi)

theorem as_window_sum (hp : Fits p M) :
    p = ∑ a ∈ window J M, monomial a (p.coeff a) := by
  refine p.as_sum.trans (sum_subset (fun a ha ↦ mem_window.mpr (hp a ha)) ?_)
  intro a _ h
  rw [notMem_support_iff.mp h, monomial_zero]

end

section
open Finset Filter MvPolynomial Submodule Adelic
open scoped nonZeroDivisors

abbrev Label (J s : ℕ) := Fin s × Exp J

def rows (J s M : ℕ) [Powers J] : Finset (Label J s) := univ ×ˢ window J M

variable {A : Base} {J M s : ℕ} [Powers J] {F : Ultrafilter ℕ} {u : ℕ → Fin s → ℤ} {k : ℤ}
    {B : Finset (Label J s)} {T : Set ℕ}

theorem mem_rows {x : Label J s} : x ∈ rows J s M ↔ wt x.2 ≤ M := by
  simp [rows, mem_window]

def col (A : Base) (u : ℕ → Fin s → ℤ) (k : ℤ) (x : Label J s) (m : ℕ) : ℚ :=
  (u m x.1 : ℚ) * eval (sample J (A.X m)) (shift J (-k) (monomial x.2 1))

/-- Outside the finite window the list is extended by zero to allow a
common label type for all cutoffs. -/
def data (A : Base) (J M : ℕ) [Powers J] (u : ℕ → Fin s → ℤ) (k : ℤ) (x : Label J s) : ℕ → ℚ :=
  if x ∈ rows J s M then col A u k x else 0

theorem data_eq {x : Label J s} (hx : x ∈ rows J s M) :
    data A J M u k x = col A u k x := ite_eq_left hx

theorem columns_data_eq {x : Label J s} (hx : x ∈ rows J s M) :
    columns F (data A J M u k) x = columns F (col A u k) x := by
  simp only [Adelic.columns, data_eq hx]

theorem columns_data_zero {x : Label J s} (hx : x ∉ rows J s M) :
    columns F (data A J M u k) x = 0 := by
  unfold Adelic.columns
  rw [data, ite_eq_right hx]
  rfl

def row (F : Ultrafilter ℕ) (A : Base) (u : ℕ → Fin s → ℤ) (k : ℤ) (i : Fin s)
    (P : Poly J) : Germ F.toFilter ℚ :=
  Germ.coeRingHom F.toFilter (fun m ↦ (u m i : ℚ) *
    eval (sample J (A.X m)) (shift J (-k) P))

theorem row_eq (F : Ultrafilter ℕ) (A : Base) (u : ℕ → Fin s → ℤ) (k : ℤ) (i : Fin s)
    {P : Poly J} (h : Fits P M) :
    row F A u k i P =
      ∑ a ∈ window J M, P.coeff a • columns F (data A J M u k) (i, a) := by
  have he (a : Exp J) (ha : a ∈ window J M) :
      P.coeff a • columns F (data A J M u k) (i, a) =
      Germ.coeRingHom F.toFilter (P.coeff a • col A u k (i, a)) := by
    rw [columns_data_eq (show (i,a) ∈ rows J s M from mem_product.mpr ⟨mem_univ i, ha⟩)]
    rfl
  rw [sum_congr rfl he, ← map_sum, row]
  apply congrArg (Germ.coeRingHom _)
  funext m
  rw [Finset.sum_apply]
  conv_lhs => rw [as_window_sum h]
  rw [map_sum, map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hp : (monomial a (P.coeff a) : Poly J) = C (P.coeff a) * monomial a 1 := by
    rw [C_mul_monomial, mul_one]
  rw [hp, map_mul, shift_C, map_mul]
  simp only [Pi.smul_apply, smul_eq_mul, col]
  have hc : eval (sample J (A.X m)) (C (P.coeff a)) = (P.coeff a : ℚ) :=
    eval_C _
  rw [hc]
  ring

theorem rows_eq (F : Ultrafilter ℕ) (A : Base) (u : ℕ → Fin s → ℤ) (k : ℤ)
    {P : Fin s → Poly J} (h : ∀ i, Fits (P i) M) :
    (∑ x ∈ rows J s M, (P x.1).coeff x.2 • columns F (data A J M u k) x) =
      Germ.coeRingHom F.toFilter (fun m ↦ combine (fun i ↦ shift J (-k) (P i))
        (u m) (sample J (A.X m))) := by
  rw [rows, Finset.sum_product]
  simp_rw [← row_eq F A u k _ (h _)]
  unfold row
  rw [← map_sum]
  apply congrArg (Germ.coeRingHom _)
  funext m
  rw [Finset.sum_apply]
  rfl

theorem span_data_le (F : Ultrafilter ℕ) (A : Base) (J M : ℕ) [Powers J] (u : ℕ → Fin s → ℤ)
    (k l : ℤ) :
    span ℚ (Set.range (columns F (data A J M u k))) ≤
      span ℚ (Set.range (columns F (data A J M u l))) := by
  apply span_le.mpr
  rintro _ ⟨⟨i, a⟩, rfl⟩
  by_cases hx : (i, a) ∈ rows J s M
  · rw [columns_data_eq hx]
    let P := shift J l (shift J (-k) (monomial a 1))
    have hp : Fits P M :=
      (((fits_monomial a 1).mono (mem_rows.mp hx)).shifted (-k)).shifted l
    have he : columns F (col A u k) (i,a) = row F A u l i P := by
      unfold row P
      simp only [shift_add, neg_add_cancel_left]
      rfl
    rw [he, row_eq F A u l i hp]
    apply Submodule.sum_mem
    intro b _
    exact Submodule.smul_mem _ _ (subset_span (Set.mem_range_self _))
  · rw [columns_data_zero hx]
    exact zero_mem _

theorem span_data_eq (F : Ultrafilter ℕ) (A : Base) (J M : ℕ) [Powers J] (u : ℕ → Fin s → ℤ)
    (k l : ℤ) :
    span ℚ (Set.range (columns F (data A J M u k))) =
      span ℚ (Set.range (columns F (data A J M u l))) :=
  le_antisymm (span_data_le F A J M u k l) (span_data_le F A J M u l k)

def ofCoeffs (M : ℕ) (c : Label J s → ℚ) (i : Fin s) : Poly J :=
  ∑ a ∈ window J M, monomial a (c (i, a))

theorem coeff_ofCoeffs (c : Label J s → ℚ) {x : Label J s} (hx : x ∈ rows J s M) :
    (ofCoeffs M c x.1).coeff x.2 = c x := by
  simp [ofCoeffs, coeff_monomial, (mem_product.mp hx).2]

theorem fits_ofCoeffs (M : ℕ) (c : Label J s → ℚ) (i : Fin s) : Fits (ofCoeffs M c i) M :=
  fits_sum _ _ fun a ha ↦ (fits_monomial a _).mono (mem_window.mp ha)

/-- The only linear relations on the retained labels come from polynomial
relations with zero coefficients on the deleted labels. -/
theorem independent_of_zeros (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hB : B ⊆ rows J s M)
    (hzero : ∀ P : Fin s → Poly J, (∀ i, Fits (P i) M) →
      (∀ x ∈ rows J s M, x ∉ B → (P x.1).coeff x.2 = 0) →
      {m ∈ T | combine (fun i ↦ shift J (-k) (P i)) (u m) (sample J (A.X m)) = 0}.Infinite →
      ∀ i, P i = 0) :
    LinearIndepOn ℚ (columns F (data A J M u k)) (B : Set _) := by
  rw [linearIndepOn_finset_iff]
  intro c hc x hx
  let d (y : Label J s) := if y ∈ B then c y else 0
  let P := ofCoeffs M d
  have hP := fits_ofCoeffs M d
  have hsum := rows_eq F A u k hP
  have hr : (∑ y ∈ rows J s M, (P y.1).coeff y.2 • columns F (data A J M u k) y) = 0 := by
    rw [← hc]
    refine (sum_subset hB ?_).symm.trans (sum_congr rfl ?_)
    · intro y hy hn
      rw [show (P y.1).coeff y.2 = d y from coeff_ofCoeffs d hy, show d y = 0 from ite_eq_right hn,
        zero_smul]
    · intro y hy
      rw [show (P y.1).coeff y.2 = d y from coeff_ofCoeffs d (hB hy), show d y = c y from ite_eq_left hy]
  have hev : ∀ᶠ m in F.toFilter,
      combine (fun i ↦ shift J (-k) (P i)) (u m) (sample J (A.X m)) = 0 :=
    Germ.coe_eq.mp (hsum.symm.trans hr)
  have hz := hzero P hP (fun y hy hn ↦ (coeff_ofCoeffs d hy).trans (ite_eq_right hn))
    (Nat.frequently_atTop_iff_infinite.mp ((hT.and hev).frequently.filter_mono hF))
  rw [← show d x = c x from ite_eq_left hx, ← coeff_ofCoeffs d (hB hx)]
  change (P x.1).coeff x.2 = 0
  simp [hz]

end

section
open Finset Filter MvPolynomial Submodule Adelic Filtration
open scoped Pointwise Classical

variable {A : Base} {J M s D : ℕ} [Powers J] {F : Ultrafilter ℕ} {u : ℕ → Fin s → ℤ} {k : ℤ}
    {G : Fin s → Poly J} {T : Set ℕ} {a : Exp J} {i : Fin s} {w : Exp J → ℝ}

def pivot (i : Fin s) (a : Exp J) : Exp J ↪ Label J s :=
  ⟨fun b ↦ (i, b + a), fun _ _ h ↦ add_right_cancel (congrArg Prod.snd h)⟩

def deleted (M D : ℕ) (i : Fin s) (a : Exp J) : Finset (Label J s) :=
  (window J (M - D)).map (pivot i a)

def kept (M D : ℕ) (i : Fin s) (a : Exp J) : Finset (Label J s) :=
  rows J s M \ deleted M D i a

theorem deleted_subset (hD : D ≤ M) (ha : wt a ≤ D) :
    deleted M D i a ⊆ rows J s M := by
  intro x hx
  obtain ⟨b, hb, rfl⟩ := mem_map.mp hx
  apply mem_rows.mpr
  change wt (b + a) ≤ M
  rw [wt_add]
  have := mem_window.mp hb
  omega

theorem independent_kept (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hrel : PrincipalOn A T u G) (hD : relationDegree G ≤ M)
    (hw : ∀ a b, w (a + b) = w a + w b) (ha : Leads w (shift J k (G i)) a) :
    LinearIndepOn ℚ (columns F (data A J M u k))
      (kept M (relationDegree G) i a : Set _) := by
  apply independent_of_zeros hF hT sdiff_subset
  intro P hP hzero hz
  obtain ⟨Q, hQ⟩ := hrel.2 _ hz
  have he (j : Fin s) : P j = shift J k Q * shift J k (G j) := by
    rw [← map_mul, ← hQ j, shift_cancel]
  suffices h : shift J k Q = 0 by simp [he, h]
  by_contra hn
  have hgn : ∃ j, G j ≠ 0 :=
    ⟨i, fun hh ↦ (support_nonempty.mp ⟨a, ha.1⟩) (by rw [hh, map_zero])⟩
  have hq : Fits Q (M - relationDegree G) := by
    apply multiplier_fits hgn
    intro j
    rw [← hQ j]
    exact (hP j).shifted _
  obtain ⟨b, hb⟩ := exists_leads w hn
  have hdel : (i,b + a) ∈ deleted M (relationDegree G) i a :=
    mem_map.mpr ⟨b, mem_window.mpr (hq.shifted k _ hb.1), rfl⟩
  have hmem : (i,b + a) ∈ rows J s M :=
    deleted_subset hD ((fits_relationDegree G i).shifted k _ ha.1) hdel
  have hno : (P i).coeff (b + a) = 0 := hzero _ hmem (fun hk ↦ (mem_sdiff.mp hk).2 hdel)
  rw [he] at hno
  exact mem_support_iff.mp (Leads.add_mem hw hb ha) hno

theorem shifted_relation_zero (hF : F.toFilter ≤ atTop)
    (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hrel : PrincipalOn A T u G) (hD : relationDegree G ≤ M)
    (k : ℤ) {b : Exp J} (hb : b ∈ window J (M - relationDegree G)) :
    (∑ x ∈ rows J s M, ((monomial b 1 * shift J k (G x.1))).coeff x.2 •
      columns F (data A J M u k) x) = 0 := by
  let P := fun j ↦ monomial b 1 * shift J k (G j)
  have hp (j) : Fits (P j) M := by
    apply ((fits_monomial b 1).mul ((fits_relationDegree G j).shifted k)).mono
    have := mem_window.mp hb
    omega
  rw [rows_eq F A u k hp]
  apply Germ.coe_eq.mpr
  filter_upwards [hT, hrel.1.filter_mono hF] with m hm he
  change combine _ (u m) (sample J (A.X m)) = 0
  let z := sample J (A.X m)
  trans eval z (shift J (-k) (monomial b 1)) * combine G (u m) z
  · simp only [P, combine, map_mul, shift_add, neg_add_cancel, shift_zero, Finset.mul_sum]
    exact sum_congr rfl fun i _ ↦ by unfold z; ring
  · rw [he hm, mul_zero]

private theorem mem_of_pivot_relation {ι V : Type*} [AddCommGroup V] [Module ℚ V]
    {U : Submodule ℚ V} {c : ι → ℚ} {z : ι → V} {t : Finset ι} {x : ι}
    (hx : x ∈ t) (hcx : c x ≠ 0) (hz : ∑ i ∈ t, c i • z i = 0)
    (hm : ∀ y ∈ t, y ≠ x → c y ≠ 0 → z y ∈ U) : z x ∈ U := by
  rw [← add_sum_erase _ _ hx, add_eq_zero_iff_eq_neg] at hz
  rw [← U.smul_mem_iff hcx, hz]
  apply U.neg_mem
  apply U.sum_mem
  intro y hy
  obtain ⟨hne, hyt⟩ := mem_erase.mp hy
  by_cases h : c y = 0
  · rw [h, zero_smul]; exact U.zero_mem
  exact U.smul_mem _ (hm y hyt hne h)

omit [Powers J] in
private theorem smaller_multiplier {p : Poly J} {a b c : Exp J}
    (hw : ∀ a b, w (a + b) = w a + w b) (ha : Leads w p a)
    (hne : c + a ≠ b + a) (hc : (monomial b 1 * p).coeff (c + a) ≠ 0) :
    key w c < key w b := by
  have hm := support_mul _ _ (mem_support_iff.mpr hc)
  obtain ⟨d, hd, e, he, heq⟩ := Finset.mem_add.mp hm
  obtain rfl : d = b := mem_singleton.mp (support_monomial_subset hd)
  have hne' : e ≠ a := fun h ↦ hne (heq.symm.trans (congrArg (_ + ·) h))
  have h := add_lt_add_right (ha.strict he hne') (key w d)
  rw [← key_add hw, heq, key_add hw] at h
  exact lt_of_add_lt_add_right h

theorem spans_kept (hF : F.toFilter ≤ atTop)
    (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hrel : PrincipalOn A T u G) (hD : relationDegree G ≤ M)
    (hw : ∀ a b, w (a + b) = w a + w b) (ha : Leads w (shift J k (G i)) a) :
    span ℚ (columns F (data A J M u k) '' (kept M (relationDegree G) i a : Set _)) =
      span ℚ (Set.range (columns F (data A J M u k))) := by
  let z := columns F (data A J M u k)
  let U := span ℚ (z '' (kept M (relationDegree G) i a : Set _))
  let bad := (window J (M - relationDegree G)).filter fun b ↦ z (i,b + a) ∉ U
  have kept_mem {x} (hx : x ∈ rows J s M) (hn : z x ∉ U) :
      x ∈ deleted M (relationDegree G) i a := by
    by_contra hh
    exact hn (subset_span (Set.mem_image_of_mem z (show x ∈ kept M (relationDegree G) i a
      from mem_sdiff.mpr ⟨hx, hh⟩)))
  apply le_antisymm (span_mono (Set.image_subset_range _ _)) (span_le.mpr ?_)
  rintro _ ⟨x, rfl⟩
  change z x ∈ U
  by_contra hx
  have hx' : x ∈ rows J s M := by
    by_contra h
    exact hx (by unfold z; rw [columns_data_zero h]; exact U.zero_mem)
  obtain ⟨b', hb', rfl⟩ := mem_map.mp (kept_mem hx' hx)
  obtain ⟨b, hb, hmin⟩ := bad.exists_min_image (key w)
    ⟨b', mem_filter.mpr ⟨hb', hx⟩⟩
  obtain ⟨hbw, hbn⟩ := mem_filter.mp hb
  have hp : (i,b + a) ∈ rows J s M :=
    deleted_subset hD ((fits_relationDegree G i).shifted k _ ha.1) (mem_map.mpr ⟨b,hbw,rfl⟩)
  apply hbn
  let c := fun x : Label J s ↦ (monomial b 1 * shift J k (G x.1)).coeff x.2
  have hc : c (i,b + a) ≠ 0 := by
    simpa only [c, coeff_monomial_mul, one_mul] using mem_support_iff.mp ha.1
  apply mem_of_pivot_relation (c := c) hp hc (shifted_relation_zero hF hT hrel hD k hbw)
  intro y hy hne hn
  by_contra hy'
  obtain ⟨d, hd, rfl⟩ := mem_map.mp (kept_mem hy hy')
  exact (smaller_multiplier (b := b) (c := d) hw ha
    (fun hh ↦ hne (Prod.ext rfl hh)) hn).not_ge
    (hmin d (mem_filter.mpr ⟨hd, hy'⟩))

theorem extracted_kept (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hrel : PrincipalOn A T u G) (hD : relationDegree G ≤ M)
    (hw : ∀ a b, w (a + b) = w a + w b) (ha : Leads w (shift J k (G i)) a) :
    Extracted (columns F (data A J M u k)) (kept M (relationDegree G) i a) :=
  ⟨independent_kept hF hT hrel hD hw ha, spans_kept hF hT hrel hD hw ha⟩

end

end FloorAdelic.GeneralWeights
