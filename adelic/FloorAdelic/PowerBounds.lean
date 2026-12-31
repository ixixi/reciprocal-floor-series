module

public import FloorAdelic.PowerWindows

/-! Arbitrary positive weights in the place-by-place estimates.
Adapted from FloorRigidity/RelationsPlaces.lean and RelationsEstimate.lean
at rational-power-floor-rigidity a147eebc0af28253edcc41e120dff2aa98cf0581,
and from FloorAdelic/Degree.lean and Exchange.lean in this project.
The row and all polynomial multipliers now have rational coefficients. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.GeneralWeights

open FloorRigidity FloorRigidity.Adelic FloorRigidity.Filtration
open FloorRigidity.Relation (Place chart localX controlled_X sum_localX)
open Filter Finset MvPolynomial Real
open scoped Classical

section
open Height
variable {A : Base} {J s M m : ℕ} [Powers J] {F : Ultrafilter ℕ} {u : ℕ → Fin s → ℤ}

def localWeight (A : Base) (v : Place) (m : ℕ) (u : Fin s → ℤ) (x : Label J s) :=
  log (av v (u x.1)) + x.2 none * localX A v m

def localPoint (A : Base) (v : Place) (m : ℕ) (j : Fin J) : ℚ :=
  floorAtPower (A.X m) j + (-chart v : ℤ) * A.X m ^ orders J j

theorem localPoint_le (A : Base) (v : Place) (m : ℕ) (j : Fin J) :
    av v (localPoint A v m j) ≤ 1 := by
  cases v with
  | some p =>
    simp only [localPoint, chart, neg_zero, Int.cast_zero, zero_mul, add_zero]
    exact int_integral ∅ _ p (by simp)
  | none =>
    rw [av_none]
    have h₁ := Int.floor_le (A.X m ^ orders J j)
    have h₂ := Int.lt_floor_add_one (A.X m ^ orders J j)
    have h : |(⌊A.X m ^ orders J j⌋ : ℚ) + (-1 : ℚ) * A.X m ^ orders J j| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    simp only [localPoint, chart, Int.cast_neg, Int.cast_one]
    exact_mod_cast h

theorem local_col (A : Base) (u : ℕ → Fin s → ℤ) (v : Place) (m : ℕ) (x : Label J s) :
    col A u (chart v) x m = (u m x.1 : ℚ) * (A.X m ^ x.2 none *
      ∏ j : Fin J, localPoint A v m j ^ x.2 (some j)) := by
  rw [col, monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp only [map_one, one_mul, map_prod, map_pow, shift_X, Fintype.prod_option, point, eval_X,
    sample, map_add, map_mul]
  have hc (k : ℤ) : eval (sample J (A.X m)) (C (k : ℚ)) = (k : ℚ) := eval_C _
  simp only [sample] at hc
  simp only [hc, localPoint]

theorem local_col_le (v : Place) {x : Label J s} (hx : x ∈ rows J s M)
    (hn : data A J M u (chart v) x m ≠ 0) :
    log (av v (data A J M u (chart v) x m)) ≤ localWeight A v m (u m) x := by
  rw [data_eq hx, local_col] at hn ⊢
  let p := ∏ j : Fin J, localPoint A v m j ^ x.2 (some j)
  have hp : av v p ≤ 1 := by
    unfold p
    rw [map_prod]
    apply prod_le_one₀ (fun _ _ ↦ (av v).nonneg _)
    intro j _
    rw [map_pow]
    exact pow_le_one₀ ((av v).nonneg _) (localPoint_le _ _ _ _)
  have hn' := right_ne_zero_of_mul hn
  rw [map_mul, log_mul ((av v).ne_zero (left_ne_zero_of_mul hn)) ((av v).ne_zero hn'),
    map_mul, log_mul ((av v).ne_zero (left_ne_zero_of_mul hn'))
      ((av v).ne_zero (right_ne_zero_of_mul hn')), map_pow, log_pow]
  exact add_le_add_right (add_le_of_nonpos_right (log_nonpos ((av v).nonneg _) hp)) _

theorem controlled_floor (A : Base) (F : Ultrafilter ℕ) (j : Fin J) :
    Controlled F A.primes (fun m ↦ (floorAtPower (A.X m) j : ℚ)) := by
  let d := orders J j
  have hd : (0 : ℝ) < d := by exact_mod_cast orders_pos J j
  refine Controlled.of_integral (mul_pos hd A.rate_pos) ?_
    (Eventually.of_forall fun _ ↦ int_integral _ _)
  apply Eventually.of_forall
  intro m
  have eq : floorAtPower (A.X m) j = A.P (m * d) := by simp [floorAtPower, Base.X, Base.P, pow_mul, d]
  rw [eq, A.height_P]
  refine (A.log_P_bounds _).2.trans_eq ?_
  rw [Nat.cast_mul]
  ring

end

section
variable {A : Base} {J s M D m : ℕ} [Powers J] {F : Ultrafilter ℕ} {u : ℕ → Fin s → ℤ}
    {G : Fin s → Poly J} {T : Set ℕ}

def term (A : Base) (v : Place) (m : ℕ) (a : Exp J) : ℝ := a none * localX A v m

omit [Powers J] in
theorem term_add (A : Base) (v : Place) (m : ℕ) (a b : Exp J) :
    term A v m (a + b) = term A v m a + term A v m b := by
  simp [term, add_mul]

structure Leading (A : Base) (v : Place) (m : ℕ) (u : Fin s → ℤ)
    (G : Fin s → Poly J) (x : Label J s) : Prop where
  leads : Leads (term A v m) (shift J (chart v) (G x.1)) x.2
  dominates : ∀ i, ∀ a ∈ (shift J (chart v) (G i)).support,
    localWeight A v m u (i,a) ≤ localWeight A v m u x

theorem exists_leading (A : Base) (v : Place) (m : ℕ) (u : Fin s → ℤ)
    (hG : ∃ i, G i ≠ 0) (hD : relationDegree G ≤ M) :
    ∃ x ∈ rows J s M, Leading A v m u G x := by
  let g := fun j ↦ shift J (chart v) (G j)
  let L := (rows J s M).filter fun x ↦ x.2 ∈ (g x.1).support
  have mem {i : Fin s} {a : Exp J} (ha : a ∈ (g i).support) : (i,a) ∈ L :=
    mem_filter.mpr ⟨mem_rows.mpr (((fits_relationDegree G i).shifted (chart v) _ ha).trans hD), ha⟩
  have hL : L.Nonempty := by
    obtain ⟨i, hi⟩ := hG
    have hn : g i ≠ 0 := (map_ne_zero_iff _ (shift_injective _)).mpr hi
    obtain ⟨a, ha⟩ := support_nonempty.mpr hn
    exact ⟨_, mem ha⟩
  obtain ⟨⟨i,a⟩, hx, hmax⟩ := L.exists_max_image (localWeight A v m u) hL
  have ha : a ∈ (g i).support := (mem_filter.mp hx).2
  obtain ⟨b, hb⟩ := exists_leads (term A v m) (support_nonempty.mp ⟨a, ha⟩)
  refine ⟨(i,b), (mem_filter.mp (mem hb.1)).1, hb, ?_⟩
  intro j c hc
  exact (hmax _ (mem hc)).trans (add_le_add_right (hb.max ha) _)

end

section
variable {A : Base} {J s M : ℕ} [Powers J] {F : Ultrafilter ℕ}
  {u : ℕ → Fin s → ℤ} {G : Fin s → Poly J} {T : Set ℕ} {c : ℝ}

theorem data_control (h : Budget A F u c)
    {x : Label J s} (hx : x ∈ rows J s M) :
    Controlled F A.primes (data A J M u 0 x) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  rw [data_eq hx]
  have eq : col A u 0 x = fun m ↦ (u m x.1 : ℚ) * (A.X m ^ x.2 none *
      ∏ j : Fin J, (floorAtPower (A.X m) j : ℚ) ^ x.2 (some j)) := by
    funext m
    simpa [localPoint, chart] using local_col A u (some p) m x
  rw [eq]
  exact (h.control _).mul
    (((controlled_X A F).pow _).mul (Controlled.prod fun j ↦ (controlled_floor A F j).pow _))

omit [Powers J] in
theorem unit_weight (A : Base) (v : Place) (x : Label J s) :
    localWeight A v 1 (fun _ ↦ 1) x = x.2 none * localX A v 1 := by
  simp [localWeight]

/-- The maximum X-exponent over the whole row. -/
def rowDegree (G : Fin s → Poly J) := univ.sup fun i ↦ (G i).degreeOf none

omit [Powers J] in
theorem degree_witness (h : ∃ i, G i ≠ 0) :
    ∃ i, ∃ a ∈ (G i).support, a none = rowDegree G := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨b,hb⟩ := support_nonempty.mpr hi
  by_cases hd : rowDegree G = 0
  · exact ⟨i,b,hb,le_antisymm ((monomial_le_degreeOf none hb).trans
      (le_sup (f := fun j ↦ (G j).degreeOf none) (mem_univ i))) (hd ▸ Nat.zero_le _)⟩
  obtain ⟨j,_,hj⟩ := (Finset.le_sup_iff (s := univ)
    (f := fun j ↦ (G j).degreeOf none) (Nat.pos_of_ne_zero hd)).mp le_rfl
  rw [degreeOf_eq_sup] at hj
  obtain ⟨a,ha,hge⟩ := (Finset.le_sup_iff (Nat.pos_of_ne_zero hd)).mp hj
  exact ⟨j,a,ha,le_antisymm ((monomial_le_degreeOf none ha).trans
    (le_sup (f := fun k ↦ (G k).degreeOf none) (mem_univ j))) hge⟩

def errDegree (G : Fin s → Poly J) := rowDegree fun i ↦ substituteErrors J (G i)

def price (A : Base) (G : Fin s → Poly J) :=
  (errDegree G : ℝ) * rate A + (rowDegree G : ℝ) * log A.b

/-- The real pivot pays for the shifted degree. At primes of b use a
term of maximal ordinary degree, and at primes of a use an X-free term. -/
theorem pivot_price {x : Place → Label J s}
    (hx : ∀ v, Leading A v 1 (fun _ ↦ 1) G (x v))
    (hG : ∃ i, G i ≠ 0) (hp : ∃ i, ∃ a ∈ (G i).support, a none = 0) :
    price A G ≤ localWeight A none 1 (fun _ ↦ 1) (x none) +
      ∑ p ∈ A.primes, localWeight A (some p) 1 (fun _ ↦ 1) (x (some p)) := by
  obtain ⟨i,hi⟩ := hG
  obtain ⟨j,b,hb,hd⟩ := degree_witness (G := fun i ↦ shift J 1 (G i))
    ⟨i, (map_ne_zero_iff _ (shift_injective 1)).mpr hi⟩
  have he : b none = errDegree G := by simpa [errDegree] using hd
  apply add_le_add
  · have h := (hx none).dominates j b hb
    rw [unit_weight, localX_real] at h
    simpa only [he] using h
  obtain ⟨l,d,hd,hdeg⟩ := degree_witness ⟨i,hi⟩
  obtain ⟨k,a,ha,hz⟩ := hp
  rw [Base.primes, sum_union A.disjoint_primes]
  apply le_add_of_nonneg_of_le
  · apply sum_nonneg
    intro p _
    have h := (hx (some p)).dominates k a (by simpa [chart] using ha)
    rw [unit_weight] at h
    simpa only [hz, Nat.cast_zero, zero_mul] using h
  rw [← localX_den A, Finset.mul_sum]
  apply sum_le_sum
  intro p _
  have h := (hx (some p)).dominates l d (by simpa [chart] using hd)
  rw [unit_weight] at h
  simpa only [hdeg] using h

end

section
variable {A : Base} {J s M : ℕ} [Powers J] {F : Ultrafilter ℕ}
  {u : ℕ → Fin s → ℤ} {G : Fin s → Poly J} {T : Set ℕ}
  {r : Place → Fin s → ℝ}

def localCost (A : Base) (r : Place → Fin s → ℝ) (v : Place) (x : Label J s) :=
  r v x.1 + x.2 none * localX A v 1

theorem data_slope (h : LocalBounds F u r) (A : Base) (v : Place)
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

theorem cost_bases (hF : F.toFilter ≤ atTop) (h : LocalBounds F u r)
    {B : Place → Finset (Label J s)}
    (hb : ∀ v, Extracted (columns F (data A J M u (chart v))) (B v))
    (hs : ∀ v, B v ⊆ rows J s M) :
    0 ≤ ∑ v ∈ places A.primes, ∑ x ∈ B v, localCost A r v x := by
  obtain ⟨c,hc⟩ := h.budget A
  let p : Place := some ⟨2,Nat.prime_two⟩
  have hctrl (i : B p) : Controlled F A.primes (data A J M u 0 i) :=
    data_control hc (hs p i.property)
  obtain ⟨H,Q,hH,hh,hQ,hq,hint⟩ := Controlled.uniform hF hctrl
  exact sum_slopes_nonneg (tendsto_natCast_atTop_atTop.mono_left hF)
    A.primes (w := fun v ↦ data A J M u (chart v)) (B := B p) (C := B)
    (hb p) (fun v _ ↦ hb v) (fun v _ ↦ span_data_eq F A J M u (chart v) 0)
    hH (hh.mono fun m hm i hi ↦ hm ⟨i,hi⟩) hQ hq
    (hint.mono fun m hm i hi ↦ hm ⟨i,hi⟩) (fun v _ _ hi ↦ data_slope h A v (hs v hi))

theorem sum_cost (A : Base) (r : Place → Fin s → ℝ) {D : ℕ} {x : Place → Label J s}
    (hD : D ≤ M) (hx : ∀ v, wt (x v).2 ≤ D) :
    (∑ v ∈ places A.primes, ∑ y ∈ kept M D (x v).1 (x v).2, localCost A r v y) =
    (monomialCount (orders J) M : ℝ) * (∑ v ∈ places A.primes, ∑ i, r v i) -
      (monomialCount (orders J) (M-D) : ℝ) *
        (∑ v ∈ places A.primes, localCost A r v (x v)) := by
  have total : (∑ v ∈ places A.primes, ∑ y ∈ rows J s M, localCost A r v y) =
      (monomialCount (orders J) M : ℝ) * (∑ v ∈ places A.primes, ∑ i, r v i) := by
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
      (monomialCount (orders J) (M-D) : ℝ) *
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
    (h : LocalBounds F u r) (hg : PrincipalOn A T u G)
    {x : Place → Label J s}
    (hx : ∀ v, ∃ w : Exp J → ℝ, (∀ a b, w (a+b) = w a + w b) ∧
      Leads w (shift J (chart v) (G (x v).1)) (x v).2) :
    (∑ v ∈ places A.primes, localCost A r v (x v)) ≤
      ∑ v ∈ places A.primes, ∑ i, r v i := by
  choose w hw hx' using hx
  have haux (M : ℕ) (hm : relationDegree G ≤ M) :
      (monomialCount (orders J) (M-relationDegree G) : ℝ) *
        (∑ v ∈ places A.primes, localCost A r v (x v)) ≤
      monomialCount (orders J) M * (∑ v ∈ places A.primes, ∑ i, r v i) := by
    let B := fun v ↦ kept M (relationDegree G) (x v).1 (x v).2
    have hb (v : Place) : Extracted (columns F (data A J M u (chart v))) (B v) :=
      extracted_kept hF hT hg hm (hw v) (hx' v)
    have hd (v) : wt (x v).2 ≤ relationDegree G :=
      ((fits_relationDegree G _).shifted (chart v)) _ (hx' v).1
    have hs := cost_bases hF h hb fun _ ↦ sdiff_subset
    unfold B at hs
    rw [sum_cost A r hm hd] at hs
    exact sub_nonneg.mp hs
  by_cases ha : 0 ≤ ∑ v ∈ places A.primes, ∑ i, r v i
  · exact compare_windows (orders_pos J) _ ha haux
  have h0 := haux _ le_rfl
  have hm : (monomialCount (orders J) (relationDegree G - relationDegree G) : ℝ) ≤
      monomialCount (orders J) (relationDegree G) :=
    Nat.cast_le.mpr (monomialCount_mono (orders_pos J) (Nat.sub_le _ _))
  exact le_of_mul_le_mul_left (h0.trans (mul_le_mul_of_nonpos_right hm (le_of_not_ge ha)))
    (Nat.cast_pos.mpr (monomialCount_pos (orders_pos J) _))

end

variable {A : Base} {J s : ℕ} [Powers J] {F : Ultrafilter ℕ}
  {u : ℕ → Fin s → ℤ} {G : Fin s → Poly J} {T : Set ℕ} {c : ℝ}

/-- The same budget is available to every coordinate at infinity. -/
theorem degree_bound (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hu : ∀ i, SlopeBound F (fun m ↦ m) none (fun m ↦ u m i) (c * rate A))
    (hg : PrincipalOn A T u G)
    (hp : ∃ i, ∃ a ∈ (G i).support, a none = 0) :
    (errDegree G : ℝ) + log A.b / rate A * rowDegree G ≤ (s - 1 : ℝ) * c := by
  have hr : 0 < rate A := A.rate_pos
  have hn : ∃ i, G i ≠ 0 := by
    obtain ⟨i,a,ha,_⟩ := hp
    exact ⟨i, support_nonempty.mp ⟨a,ha⟩⟩
  let r := fun (v : Place) (_ : Fin s) ↦ if v = none then c * rate A else 0
  have hb : LocalBounds F u r := by
    intro v i
    cases v with
    | none => exact hu i
    | some p => exact SlopeBound.zero hF (fun _ ↦ int_integral ∅ _ p (by simp))
  choose x _ hx using fun v ↦ exists_leading A v 1 (fun _ ↦ 1) hn (le_refl _)
  have he := exchange (x := x) hF hT hb hg
    (fun v ↦ ⟨term A v 1,term_add A v 1,(hx v).leads⟩)
  have hcost := pivot_price hx hn hp
  rw [places, sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
    sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h)] at he
  simp only [localCost, r,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, reduceCtorEq, ite_false, ite_true,
    zero_add, mul_zero, add_zero] at he
  simp only [unit_weight, price] at hcost
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul, mul_right_comm (log _ / _), div_mul_cancel₀ _ hr.ne']
  linarith

end FloorAdelic.GeneralWeights
