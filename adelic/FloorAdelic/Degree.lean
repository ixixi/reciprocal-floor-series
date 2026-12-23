module

public import FloorRigidity.RelationsEstimate
public import FloorRigidity.MixedGrowth

/-! The degree bound for a single relation. The same archimedean height
budget is assigned to every coordinate, even to zero coordinates. This
allows a different pivot at each place without losing one extra budget. -/

@[expose] public section
noncomputable section
namespace FloorAdelic

open Filter Finset MvPolynomial Real FloorRigidity FloorRigidity.Adelic
open FloorRigidity.Relation FloorRigidity.Filtration
open scoped Classical

variable {A : Base} {J s M : ℕ} [Weights J] {F : Ultrafilter ℕ}
  {u : ℕ → Fin s → ℤ} {G : Fin s → Form J} {T : Set ℕ} {c : ℝ}

def rate (A : Base) := log ((A.a : ℝ) / A.b)

def Budget (A : Base) (F : Ultrafilter ℕ) (u : ℕ → Fin s → ℤ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in F.toFilter, ∀ i,
    log |(u m i : ℝ)| ≤ (c * rate A + ε) * m

theorem localX_eq (A : Base) (v : Place) (m : ℕ) :
    localX A v m = localX A v 1 * m := by
  simp only [localX, Base.X, pow_one, map_pow, log_pow, mul_comm]

theorem localX_real (A : Base) : localX A none 1 = rate A := by
  rw [localX, av_none, abs_of_pos (by exact_mod_cast A.X_pos 1 : (0:ℝ) < A.X 1)]
  simp [rate, Base.X]

theorem localX_den (A : Base) :
    ∑ p ∈ A.b.primesOf, localX A (some p) 1 = log A.b := by
  have e (p : Nat.Primes) : localX A (some p) 1 = -A.slope (some p) := by
    simp only [localX, Base.X, pow_one, Base.slope, map_inv₀, log_inv, neg_neg]
  simp only [e, sum_neg_distrib, A.slope_right, neg_neg]

theorem Budget.control (h : Budget A F u c) (i : Fin s) :
    Controlled F A.primes (fun m ↦ (u m i : ℚ)) := by
  refine Controlled.of_integral (H := |c * rate A| + 1) (by positivity) ?_
    (Eventually.of_forall fun _ ↦ int_integral _ _)
  filter_upwards [h 1 zero_lt_one] with m hm
  rw [Rat.logHeight₁_eq_log_max]
  simp [Rat.num_intCast, Rat.den_intCast, Nat.cast_max, Nat.cast_one]
  rcases le_total |(u m i : ℝ)| 1 with he|he
  · rw [max_eq_right he, log_one]
    positivity
  rw [max_eq_left he]
  exact (hm i).trans (mul_le_mul_of_nonneg_right
    (add_le_add_left (by rw [← abs_mul]; exact le_abs_self _) _) (Nat.cast_nonneg _))

theorem Budget.data_control (h : Budget A F u c)
    {x : Label J s} (hx : x ∈ rows J s M) :
    Controlled F A.primes (data A J M u 0 x) := by
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  rw [data_eq hx]
  have eq : col A u 0 x = fun m ↦ (u m x.1 : ℚ) * (A.X m ^ x.2 none *
      ∏ j : Fin (J + 1), (floors (A.X m) j : ℚ) ^ x.2 (some j)) := by
    funext m
    simpa [localPoint, chart] using local_col A u (some p) m x
  rw [eq]
  exact (h.control _).mul
    (((controlled_X A F).pow _).mul (Controlled.prod fun j ↦ (controlled_floor A F j).pow _))

def charge (A : Base) (c : ℝ) (v : Place) (x : Label J s) :=
  localWeight A v 1 (fun _ ↦ 1) x + if v = none then c * rate A else 0

omit [Weights J] in
theorem unit_weight (A : Base) (v : Place) (x : Label J s) :
    localWeight A v 1 (fun _ ↦ 1) x = x.2 none * localX A v 1 := by
  simp [localWeight]

theorem Budget.data_slope (h : Budget A F u c) (v : Place)
    {x : Label J s} (hx : x ∈ rows J s M) :
    SlopeBound F (fun m ↦ m) v (data A J M u (chart v) x) (charge A c v x) := by
  intro δ hd
  filter_upwards [h δ hd] with m hm
  intro hn
  apply (local_col_le v hx hn).trans
  rw [charge, unit_weight, localWeight, localX_eq A v m]
  cases v with
  | none =>
    simp only [av_none, Rat.cast_intCast, ite_true]
    linarith [hm x.1]
  | some p =>
    simp only [reduceCtorEq, ite_false, add_zero]
    have hn' : log (av (some p) (u m x.1)) ≤ 0 :=
      log_nonpos ((av _).nonneg _) (int_integral ∅ _ p (by simp))
    linarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) m)]

/-- Compare arbitrary extracted bases of the monomial space at all places. -/
theorem Budget.bases (hF : F.toFilter ≤ atTop) (h : Budget A F u c)
    {B : Place → Finset (Label J s)}
    (hb : ∀ v, Extracted (columns F (data A J M u (chart v))) (B v))
    (hs : ∀ v, B v ⊆ rows J s M) :
    0 ≤ ∑ v ∈ places A.primes, ∑ x ∈ B v, charge A c v x := by
  let p : Place := some ⟨2,Nat.prime_two⟩
  have hctrl (i : B p) : Controlled F A.primes (data A J M u 0 i) :=
    h.data_control (hs p i.property)
  obtain ⟨H,Q,hH,hh,hQ,hq,hint⟩ := Controlled.uniform hF hctrl
  exact sum_slopes_nonneg (tendsto_natCast_atTop_atTop.mono_left hF)
    A.primes (w := fun v ↦ data A J M u (chart v)) (B := B p) (C := B)
    (hb p) (fun v _ ↦ hb v) (fun v _ ↦ span_data_eq F A J M u (chart v) 0)
    hH (hh.mono fun m hm i hi ↦ hm ⟨i,hi⟩) hQ hq
    (hint.mono fun m hm i hi ↦ hm ⟨i,hi⟩) (fun v _ _ hi ↦ h.data_slope v (hs v hi))


/-- The maximum X-exponent over the whole row. -/
def rowDegree (G : Fin s → Form J) := univ.sup fun i ↦ (G i).degreeOf none

omit [Weights J] in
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

def errDegree (G : Fin s → Form J) := rowDegree fun i ↦ inErrorCoordinates J (G i)

def price (A : Base) (G : Fin s → Form J) :=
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

theorem sum_charge (A : Base) (c : ℝ) {D : ℕ} {x : Place → Label J s}
    (hD : D ≤ M) (hx : ∀ v, wt (x v).2 ≤ D) :
    (∑ v ∈ places A.primes, ∑ y ∈ kept M D (x v).1 (x v).2, charge A c v y) =
    (monomialCount (floorWeights J) M : ℝ) * s * (c * rate A) -
      (monomialCount (floorWeights J) (M-D) : ℝ) *
        (c * rate A + (localWeight A none 1 (fun _ ↦ 1) (x none) +
         ∑ p ∈ A.primes, localWeight A (some p) 1 (fun _ ↦ 1) (x (some p)))) := by
  have hcard : ((kept M D (x none).1 (x none).2).card : ℝ) =
      s * (monomialCount (floorWeights J) M : ℝ) - monomialCount (floorWeights J) (M-D) := by
    rw [kept, card_sdiff_of_subset (deleted_subset hD (hx none)),
      Nat.cast_sub (card_le_card (deleted_subset hD (hx none)))]
    simp [rows, deleted, window_card]
  simp only [charge, sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [sum_kept A 1 (fun _ : Fin s ↦ (1:ℤ)) (x := x) hD (fun v _ ↦ hx v)]
  have h0 (p : Nat.Primes) : finiteLog p 1 = 0 := by
    simp [finiteLog]
  rw [places, sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  simp only [Int.cast_one, abs_one, log_one, h0, sum_const_zero, add_zero,
    mul_zero, reduceCtorEq, ite_false, ite_true, hcard]
  ring


/-- Select the cutoff only after fixing the relation. -/
theorem compare_windows {r : ℕ} {w : Fin r → ℕ} (hw : ∀ i, 0 < w i)
    (D : ℕ) {a b : ℝ} (ha : 0 ≤ a)
    (h : ∀ M ≥ D, (monomialCount w (M-D) : ℝ) * b ≤ monomialCount w M * a) :
    b ≤ a := by
  by_contra! he
  have hb := ha.trans_lt he
  have hε : 0 < 2 * (1 - a / b) := mul_pos (by norm_num)
    (sub_pos.mpr ((div_lt_one hb).mpr he))
  obtain ⟨M,hM,hlt⟩ := exists_monomialCount_ratio hw D hε
  rw [show 1 - 2 * (1 - a / b) / 2 = a / b by ring] at hlt
  apply (h M hM).not_gt
  rw [mul_comm _ a, ← div_lt_iff₀ hb, mul_div_right_comm]
  exact hlt

/-- Degree bound on a principal kernel. One component needs a term
independent of X, but common factors not involving X need no extra test.
The exponents d and δ can be attained in different components. -/
theorem degree_bound (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hc : 0 ≤ c) (hu : Budget A F u c) (hg : GeneratesRelations A T u G)
    (hp : ∃ i, ∃ a ∈ (G i).support, a none = 0) :
    (errDegree G : ℝ) + log A.b / rate A * rowDegree G ≤ (s - 1 : ℝ) * c := by
  have hr : 0 < rate A := A.rate_pos
  have hn : ∃ i, G i ≠ 0 := by
    obtain ⟨i,a,ha,_⟩ := hp
    exact ⟨i, support_nonempty.mp ⟨a,ha⟩⟩
  have h : c * rate A + price A G ≤ s * (c * rate A) := by
    apply compare_windows (floorWeights_pos J) (relationDegree G) (by positivity)
    intro M hM
    choose x _ hx using fun v ↦ exists_leading A v 1 (fun _ ↦ 1) hn hM
    let B := fun v ↦ kept M (relationDegree G) (x v).1 (x v).2
    have hb (v : Place) : Extracted (columns F (data A J M u (chart v))) (B v) :=
      extracted_kept hF hT hg hM (term_add A v 1) (hx v).leads
    have hw (v) : wt (x v).2 ≤ relationDegree G :=
      ((fits_relationDegree G _).shifted (chart v)) _ (hx v).leads.1
    have hs := hu.bases hF hb fun _ ↦ sdiff_subset
    unfold B at hs
    rw [sum_charge A c hM hw] at hs
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (add_le_add_right (pivot_price hx hn hp) _)
      (Nat.cast_nonneg _)).trans (sub_nonneg.mp hs)
  apply le_of_mul_le_mul_right _ hr
  rw [add_mul, mul_right_comm (log _ / _), div_mul_cancel₀ _ hr.ne']
  unfold price at h
  linarith

/-- A primitive generator over any infinite set, with coefficient sizes
bounded by exp((c+o(1)) log X). -/
theorem primitive_degree_bound (ht : T.Infinite)
    (hc : 0 ≤ c)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, m ∈ T → ∀ i,
      log |(u m i : ℝ)| ≤ (c + ε) * log (A.X m : ℝ))
    (hg : GeneratesRelations A T u G)
    (hp : ∀ d : Form J, (∀ i, d ∣ G i) → IsUnit d) :
    (errDegree G : ℝ) + log A.b / rate A * rowDegree G ≤ (s - 1 : ℝ) * c := by
  have : (atTop ⊓ 𝓟 T : Filter ℕ).NeBot :=
    frequently_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr ht)
  let F := Ultrafilter.of (atTop ⊓ 𝓟 T)
  have hF : F.toFilter ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hT : ∀ᶠ m in F.toFilter, m ∈ T :=
    (Ultrafilter.of_le _) (mem_inf_of_right (by simp))
  refine degree_bound hF hT hc ?_ hg (exists_X_free_term hp)
  intro δ hd
  have hr : 0 < rate A := A.rate_pos
  filter_upwards [hT, (hu _ (div_pos hd hr)).filter_mono hF] with m hm he i
  refine (he hm i).trans_eq ?_
  rw [show log (A.X m : ℝ) = (m:ℝ) * rate A by simp [rate,Base.X,log_pow]]
  field_simp

end FloorAdelic
