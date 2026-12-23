module

public import FloorAdelic.Degree

/-! Local bases with distinct coefficient budgets. The pivot may be
chosen in any nonzero component, independently at each place. -/

@[expose] public section
noncomputable section
namespace FloorAdelic

open Filter Finset MvPolynomial Real FloorRigidity FloorRigidity.Adelic
open FloorRigidity.Relation FloorRigidity.Filtration
open scoped Classical

variable {A : Base} {J s M : ℕ} [Weights J] {F : Ultrafilter ℕ}
  {u : ℕ → Fin s → ℤ} {G : Fin s → Form J} {T : Set ℕ}
  {r : Place → Fin s → ℝ}

def localCost (A : Base) (r : Place → Fin s → ℝ) (v : Place) (x : Label J s) :=
  r v x.1 + x.2 none * localX A v 1

def LocalBounds (F : Ultrafilter ℕ) (u : ℕ → Fin s → ℤ) (r : Place → Fin s → ℝ) :=
  ∀ v i, SlopeBound F (fun m ↦ m) v (fun m ↦ u m i) (r v i)

theorem LocalBounds.budget (A : Base) (h : LocalBounds F u r) : ∃ c, Budget A F u c := by
  let R := ∑ i, |r none i|
  have ha : 0 < rate A := A.rate_pos
  refine ⟨R / rate A, fun δ hd ↦ ?_⟩
  rw [div_mul_cancel₀ _ ha.ne']
  apply eventually_all.mpr
  intro i
  filter_upwards [h none i δ hd] with m hm
  by_cases he : u m i = 0
  · simp only [he,Int.cast_zero, abs_zero, log_zero]
    unfold R
    positivity
  have he' : (u m i : ℚ) ≠ 0 := by exact_mod_cast he
  have he'' := hm he'
  rw [av_none, Rat.cast_intCast] at he''
  exact he''.trans (mul_le_mul_of_nonneg_right
    (add_le_add_left ((le_abs_self _).trans (single_le_sum
      (f := fun j ↦ |r none j|) (fun _ _ ↦ abs_nonneg _) (mem_univ i))) _) (Nat.cast_nonneg _))

theorem LocalBounds.data_slope (h : LocalBounds F u r) (A : Base) (v : Place)
    {x : Label J s} (hx : x ∈ rows J s M) :
    SlopeBound F (fun m ↦ m) v (data A J M u (chart v) x) (localCost A r v x) := by
  intro δ hd
  filter_upwards [h v x.1 δ hd] with m hm
  intro hn
  apply (local_col_le v hx hn).trans
  rw [data_eq hx, local_col] at hn
  have he := hm (left_ne_zero_of_mul hn)
  rw [localCost,localWeight,localX_eq A v m]
  linarith

theorem LocalBounds.bases (hF : F.toFilter ≤ atTop) (h : LocalBounds F u r)
    {B : Place → Finset (Label J s)}
    (hb : ∀ v, Extracted (columns F (data A J M u (chart v))) (B v))
    (hs : ∀ v, B v ⊆ rows J s M) :
    0 ≤ ∑ v ∈ places A.primes, ∑ x ∈ B v, localCost A r v x := by
  obtain ⟨c,hc⟩ := h.budget A
  let p : Place := some ⟨2,Nat.prime_two⟩
  have hctrl (i : B p) : Controlled F A.primes (data A J M u 0 i) :=
    hc.data_control (hs p i.property)
  obtain ⟨H,Q,hH,hh,hQ,hq,hint⟩ := Controlled.uniform hF hctrl
  exact sum_slopes_nonneg (tendsto_natCast_atTop_atTop.mono_left hF)
    A.primes (w := fun v ↦ data A J M u (chart v)) (B := B p) (C := B)
    (hb p) (fun v _ ↦ hb v) (fun v _ ↦ span_data_eq F A J M u (chart v) 0)
    hH (hh.mono fun m hm i hi ↦ hm ⟨i,hi⟩) hQ hq
    (hint.mono fun m hm i hi ↦ hm ⟨i,hi⟩) (fun v _ _ hi ↦ h.data_slope A v (hs v hi))

theorem sum_cost (A : Base) (r : Place → Fin s → ℝ) {D : ℕ} {x : Place → Label J s}
    (hD : D ≤ M) (hx : ∀ v, wt (x v).2 ≤ D) :
    (∑ v ∈ places A.primes, ∑ y ∈ kept M D (x v).1 (x v).2, localCost A r v y) =
    (monomialCount (floorWeights J) M : ℝ) * (∑ v ∈ places A.primes, ∑ i, r v i) -
      (monomialCount (floorWeights J) (M-D) : ℝ) *
        (∑ v ∈ places A.primes, localCost A r v (x v)) := by
  have total : (∑ v ∈ places A.primes, ∑ y ∈ rows J s M, localCost A r v y) =
      (monomialCount (floorWeights J) M : ℝ) * (∑ v ∈ places A.primes, ∑ i, r v i) := by
    rw [sum_comm, rows, sum_product]
    simp only [localCost, sum_add_distrib, ← Finset.mul_sum, sum_localX,
      mul_zero, add_zero, sum_const, nsmul_eq_mul, window_card]
    rw [sum_comm]
  have he (v : Place) (b : Exp J) :
      localCost A r v (pivot (x v).1 (x v).2 b) =
        localCost A r v (x v) + b none * localX A v 1 := by
    change localCost A r v ((x v).1,b + (x v).2) = _
    simp only [localCost, Finsupp.add_apply, Nat.cast_add]
    ring
  have del : (∑ v ∈ places A.primes, ∑ y ∈ deleted M D (x v).1 (x v).2, localCost A r v y) =
      (monomialCount (floorWeights J) (M-D) : ℝ) *
        (∑ v ∈ places A.primes, localCost A r v (x v)) := by
    simp only [deleted, sum_map, he]
    rw [sum_comm]
    simp only [sum_add_distrib, ← Finset.mul_sum, sum_localX, mul_zero, add_zero,
      sum_const, nsmul_eq_mul, window_card]
  rw [← total, ← del, eq_sub_iff_add_eq, ← sum_add_distrib]
  exact sum_congr rfl fun v _ ↦ sum_sdiff (deleted_subset hD (hx v))

/-- A relation with a principal kernel allows independent choices of a
component and a monomial order at each place. -/
theorem exchange (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (h : LocalBounds F u r) (hg : GeneratesRelations A T u G)
    {x : Place → Label J s}
    (hx : ∀ v, ∃ w : Exp J → ℝ, (∀ a b, w (a+b) = w a + w b) ∧
      Leads w (shift J (chart v) (G (x v).1)) (x v).2) :
    (∑ v ∈ places A.primes, localCost A r v (x v)) ≤
      ∑ v ∈ places A.primes, ∑ i, r v i := by
  choose w hw hx' using hx
  have haux (M : ℕ) (hm : relationDegree G ≤ M) :
      (monomialCount (floorWeights J) (M-relationDegree G) : ℝ) *
        (∑ v ∈ places A.primes, localCost A r v (x v)) ≤
      monomialCount (floorWeights J) M * (∑ v ∈ places A.primes, ∑ i, r v i) := by
    let B := fun v ↦ kept M (relationDegree G) (x v).1 (x v).2
    have hb (v : Place) : Extracted (columns F (data A J M u (chart v))) (B v) :=
      extracted_kept hF hT hg hm (hw v) (hx' v)
    have hd (v) : wt (x v).2 ≤ relationDegree G :=
      ((fits_relationDegree G _).shifted (chart v)) _ (hx' v).1
    have hs := h.bases hF hb fun _ ↦ sdiff_subset
    unfold B at hs
    rw [sum_cost A r hm hd] at hs
    exact sub_nonneg.mp hs
  by_cases ha : 0 ≤ ∑ v ∈ places A.primes, ∑ i, r v i
  · exact compare_windows (floorWeights_pos J) _ ha haux
  have h0 := haux _ le_rfl
  have hm : (monomialCount (floorWeights J) (relationDegree G - relationDegree G) : ℝ) ≤
      monomialCount (floorWeights J) (relationDegree G) :=
    Nat.cast_le.mpr (monomialCount_mono (floorWeights_pos J) (Nat.sub_le _ _))
  exact le_of_mul_le_mul_left (h0.trans (mul_le_mul_of_nonpos_right hm (le_of_not_ge ha)))
    (Nat.cast_pos.mpr (monomialCount_pos (floorWeights_pos J) _))

end FloorAdelic
