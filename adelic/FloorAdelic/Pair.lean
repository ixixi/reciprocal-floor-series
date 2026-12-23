module

public import FloorAdelic.Graph

/-! Two small linear forms in a pair of integers. An independent pair is
handled by replacing just the column for a high-degree component. For a
dependent pair, the primitive relation is compared with each form. -/

@[expose] public section
noncomputable section
namespace FloorAdelic

open Filter Finset MvPolynomial Real FloorRigidity FloorRigidity.Adelic
open FloorRigidity.Relation
open scoped Classical Topology

variable {A : Base} {J : ℕ} [Weights J] {F : Ultrafilter ℕ}
  {u : ℕ → Fin 2 → ℤ} {G P Q : Fin 2 → Form J} {T : Set ℕ}

def atPower (A : Base) (p : Form J) (m : ℕ) := evalZ (original J (A.X m)) p

theorem atPower_ne (A : Base) {p : Form J} (hp : p ≠ 0) :
    ∀ᶠ m in atTop, atPower A p m ≠ 0 :=
  (ScaleBoxes.fixedNonvanishing A.scaleBoxes (floorWeights J)).form p hp

theorem cast_shift (p : Form J) :
    Mixed.shift (floorWeights J) (p.map (Int.castRingHom ℚ)) =
    (inErrorCoordinates J p).map (Int.castRingHom ℚ) := by
  induction p using MvPolynomial.induction_on with
  | C z =>
    simp only [map_C, Mixed.shift, eval₂Hom_C, inErrorCoordinates, evalZ, Int.coe_castRingHom]
    simp
  | add p q hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,map_mul,map_mul,hp,map_X,Mixed.shift,eval₂Hom_X',
      inErrorCoordinates,evalZ_X]
    cases i <;> simp [point]

/-- Archimedean growth in the integral polynomial coordinates used by
the kernel theorem. -/
theorem atPower_growth (A : Base) {p : Form J} (hp : p ≠ 0) :
    Tendsto (fun m ↦ (log |(atPower A p m : ℝ)| -
      ((inErrorCoordinates J p).degreeOf none : ℝ) * (rate A * m)) / m)
      atTop (𝓝 0) := by
  let q := p.map (Int.castRingHom ℚ)
  have hn : q ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ Int.cast_injective)).mpr hp
  have h := Mixed.log_growth A (floorWeights_injective J) (floorWeights_pos J)
    (P := fun _ ↦ q) (fun _ ↦ hn) (D := q.totalDegree) (fun _ ↦ le_rfl)
    (fun _ ↦ tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hq : Mixed.xDegree (floorWeights J) q = (inErrorCoordinates J p).degreeOf none := by
    rw [Mixed.xDegree, cast_shift,degreeOf_eq_sup,
      support_map_of_injective _ (Int.cast_injective (α := ℚ)),← degreeOf_eq_sup]
  have he (m : ℕ) : log (A.X m : ℝ) = rate A * m := by
    simp [Base.X,rate,log_pow,mul_comm]
  simp only [hq,he,q,eval_map] at h
  exact h

theorem atPower_bounds (A : Base) {p : Form J} (hp : p ≠ 0)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ m in atTop, let d := ((inErrorCoordinates J p).degreeOf none : ℝ)
                   (d * rate A - ε) * m ≤ log |(atPower A p m : ℝ)| ∧
                   log |(atPower A p m : ℝ)| ≤ (d * rate A + ε) * m := by
  filter_upwards [(atPower_growth A hp).eventually (Metric.ball_mem_nhds _ he),
    eventually_gt_atTop 0] with m hm hm0
  rw [Real.dist_eq,sub_zero,abs_div,Nat.abs_cast,
    div_lt_iff₀ (by exact_mod_cast hm0 : (0:ℝ) < m),abs_lt] at hm
  dsimp only
  constructor <;> linarith

def cross (G P : Fin 2 → Form J) := G 0 * P 1 - G 1 * P 0

theorem cross_identity (A : Base) (m : ℕ) (h : value A G u m = 0) (P : Fin 2 → Form J) :
    atPower A (cross G P) m * u m 1 = atPower A (G 0) m * value A P u m ∧
    atPower A (cross G P) m * u m 0 = -atPower A (G 1) m * value A P u m := by
  simp only [atPower,cross,value,weighted,Fin.sum_univ_two,map_mul,map_sub] at h ⊢
  constructor
  · linear_combination -evalZ (original J (A.X m)) (P 0) * h
  · linear_combination evalZ (original J (A.X m)) (P 1) * h

omit [Weights J] in
theorem cross_ne (hG : G 0 ≠ 0) (h : cross P Q ≠ 0) :
    cross G P ≠ 0 ∨ cross G Q ≠ 0 := by
  by_contra! he
  apply mul_ne_zero hG h
  unfold cross at *
  linear_combination P 0 * he.2 - Q 0 * he.1

theorem degree_le (G : Fin 2 → Form J) (i : Fin 2) :
    (inErrorCoordinates J (G i)).degreeOf none ≤ errDegree G :=
  le_sup (f := fun j ↦ (inErrorCoordinates J (G j)).degreeOf none) (mem_univ i)


theorem small_coordinate {t : ℝ} (hF : F.toFilter ≤ atTop)
    (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hg : GeneratesRelations A T u G) (hne : cross G P ≠ 0)
    (ht : t < 0) (hs : SlopeBound F (fun m ↦ m) none (value A P u) t)
    (i : Fin 2) :
    ∀ᶠ m in F.toFilter, u m i ≠ 0 →
      log |(u m i : ℝ)| ≤ (errDegree G * rate A + t/2) * m := by
  let j : Fin 2 := if i = 0 then 1 else 0
  let ε := -t/6
  have he : 0 < ε := by unfold ε; linarith
  have heq (m) (hm : m ∈ T) :
      |(atPower A (cross G P) m : ℝ)| * |(u m i : ℝ)| =
      |(atPower A (G j) m : ℝ)| * |(value A P u m : ℝ)| := by
    obtain ⟨h₁,h₀⟩ := cross_identity (u := u) (G := G) A m (hg.1 m hm) P
    have h₀' := congrArg (fun q : ℚ ↦ |(q:ℝ)|) h₀
    have h₁' := congrArg (fun q : ℚ ↦ |(q:ℝ)|) h₁
    fin_cases i
    · simpa [j,abs_mul] using h₀'
    · simpa [j,abs_mul] using h₁'
  have hup : ∀ᶠ m in atTop, (atPower A (G j) m : ℝ) ≠ 0 →
      log |(atPower A (G j) m : ℝ)| ≤ (errDegree G * rate A + ε) * m := by
    by_cases hj : G j = 0
    · simp [atPower,hj]
    filter_upwards [atPower_bounds A hj he] with m hm _
    have hr : 0 ≤ rate A := A.rate_pos.le
    exact hm.2.trans (mul_le_mul_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (degree_le G j)) hr) _)
      (Nat.cast_nonneg _))
  filter_upwards [hT,(atPower_ne A hne).filter_mono hF,hs ε he,
    (atPower_bounds A hne he).filter_mono hF,hup.filter_mono hF] with m hm hn hval hlo hi hu
  have hc : (atPower A (cross G P) m : ℝ) ≠ 0 := by exact_mod_cast hn
  have hz : (u m i : ℝ) ≠ 0 := by exact_mod_cast hu
  have eq := heq m hm
  have hpos := mul_ne_zero (abs_ne_zero.mpr hc) (abs_ne_zero.mpr hz)
  rw [eq] at hpos
  have hj := left_ne_zero_of_mul hpos
  have hv := right_ne_zero_of_mul hpos
  have hv' : value A P u m ≠ 0 := by exact_mod_cast abs_ne_zero.mp hv
  have hb := hval hv'
  rw [av_none] at hb
  have hh := congrArg log eq
  rw [log_mul (abs_ne_zero.mpr hc) (abs_ne_zero.mpr hz), log_mul hj hv] at hh
  have hd : 0 ≤ ((inErrorCoordinates J (cross G P)).degreeOf none : ℝ) * rate A * m :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) A.rate_pos.le) (Nat.cast_nonneg _)
  have hl := hlo.1
  specialize hi (abs_ne_zero.mp hj)
  unfold ε at hi hl hb
  linarith only [hi,hl,hh,hb,hd]

theorem dependent_exclusion {t : ℝ} (hF : F.toFilter ≤ atTop)
    (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hq : ∀ m ∈ T, u m 1 ≠ 0) (hg : GeneratesRelations A T u G)
    (hp : ∀ d : Form J, (∀ i, d ∣ G i) → IsUnit d)
    (hne : cross G P ≠ 0) (ht : t < 0)
    (hs : SlopeBound F (fun m ↦ m) none (value A P u) t) : False := by
  let C := errDegree G * rate A + t/2
  have h := small_coordinate hF hT hg hne ht hs
  have hc : 0 ≤ C := by
    obtain ⟨m,hm,h₁,h₂⟩ := (hT.and ((h 1).and ((eventually_gt_atTop 0).filter_mono hF))).exists
    have h3 : (1 : ℝ) ≤ |(u m 1 : ℝ)| := by
      exact_mod_cast (show (1 : ℤ) ≤ |u m 1| from abs_pos.mpr (hq m hm))
    exact nonneg_of_mul_nonneg_left ((log_nonneg h3).trans (h₁ (hq m hm))) (Nat.cast_pos.mpr h₂)
  have hr : 0 < rate A := A.rate_pos
  have hb : Budget A F u (C / rate A) := by
    intro δ hd
    rw [div_mul_cancel₀ _ hr.ne']
    apply eventually_all.mpr
    intro i
    filter_upwards [h i] with m hm
    by_cases h0 : u m i = 0
    · simp only [h0,Int.cast_zero,abs_zero,log_zero]
      positivity
    exact (hm h0).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le)
      (Nat.cast_nonneg _))
  have he := degree_bound hF hT (div_nonneg hc hr.le) hb hg (exists_X_free_term hp)
  have hlog : 0 ≤ log A.b := log_nonneg (by exact_mod_cast A.nonintegral.le)
  have hd := (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg hlog hr.le) (Nat.cast_nonneg (rowDegree G)))).trans he
  norm_num at hd
  have ha := (le_div_iff₀ hr).mp hd
  unfold C at ha
  linarith

theorem tail_independent (A : Base) (J : ℕ) [Weights J] (hq : ∀ m ∈ T, u m 1 ≠ 0) :
    IndependentOn A J T (fun m (i : Fin 1) ↦ u m i.succ) := by
  intro R hR
  have hn : R 0 ≠ 0 := fun h ↦ hR (funext fun i ↦ (congrArg R (Subsingleton.elim i 0)).trans h)
  by_contra h
  obtain ⟨m,⟨hm,hz⟩,he⟩ := ((Nat.frequently_atTop_iff_infinite.mpr h).and_eventually
    (atPower_ne A hn)).exists
  have hq' : (u m 1 : ℚ) ≠ 0 := by exact_mod_cast hq m hm
  apply mul_ne_zero hq' he
  simpa [weighted,Fin.sum_univ_succ,atPower] using hz

theorem filter_on {T : Set ℕ} (ht : T.Infinite) :
    ∃ F : Ultrafilter ℕ, F.toFilter ≤ atTop ∧ ∀ᶠ m in F.toFilter, m ∈ T := by
  have : (atTop ⊓ 𝓟 T : Filter ℕ).NeBot :=
    frequently_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr ht)
  exact ⟨Ultrafilter.of (atTop ⊓ 𝓟 T), (Ultrafilter.of_le _).trans inf_le_left,
    (Ultrafilter.of_le _) (mem_inf_of_right (by simp))⟩

theorem slope_of_exp {y : ℕ → ℚ} {t : ℝ}
    (h : ∀ᶠ m in F.toFilter, |(y m : ℝ)| ≤ exp (t * m)) :
    SlopeBound F (fun m ↦ m) none y t := by
  intro δ hd
  filter_upwards [h] with m hm hn
  rw [av_none]
  exact (log_le_iff_le_exp (abs_pos.mpr (by exact_mod_cast hn : (y m : ℝ) ≠ 0))).mpr
    (hm.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le)
      (Nat.cast_nonneg _))))

theorem budget_of_exp {s : ℕ} {u : ℕ → Fin s → ℤ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ᶠ m in F.toFilter, ∀ i, |(u m i : ℝ)| ≤ exp (c * rate A * m)) :
    Budget A F u c := by
  intro δ hd
  filter_upwards [h] with m hm i
  by_cases hn : u m i = 0
  · simp only [hn,Int.cast_zero,abs_zero,log_zero]
    have : 0 < rate A := A.rate_pos
    positivity
  exact (log_le_iff_le_exp (abs_pos.mpr (by exact_mod_cast hn : (u m i : ℝ) ≠ 0))).mpr
    ((hm i).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le)
      (Nat.cast_nonneg _))))

/-- Uniform in both integers. For two polynomial rows with nonzero
determinant, it suffices for one component of the first row to have
shifted degree greater than the permitted exponent. -/
theorem pair_exclusion (A : Base) (hd : cross P Q ≠ 0)
    {c t : ℝ} (hc : 0 ≤ c) (ht : t < 0)
    (hdeg : c < ((inErrorCoordinates J (P 0)).degreeOf none : ℝ)) :
    ∀ᶠ m : ℕ in atTop, ∀ w : Fin 2 → ℤ, w 1 ≠ 0 →
      (∀ i, |(w i : ℝ)| ≤ exp (c * rate A * m)) →
      |((weighted P w (original J (A.X m)) : ℚ) : ℝ)| ≤ exp (t * m) →
      |((weighted Q w (original J (A.X m)) : ℚ) : ℝ)| ≤ exp (t * m) → False := by
  by_contra hn
  let S := {m : ℕ | ∃ w : Fin 2 → ℤ, w 1 ≠ 0 ∧
      (∀ i, |(w i : ℝ)| ≤ exp (c * rate A * m)) ∧
      |((weighted P w (original J (A.X m)) : ℚ) : ℝ)| ≤ exp (t * m) ∧
      |((weighted Q w (original J (A.X m)) : ℚ) : ℝ)| ≤ exp (t * m)}
  have hs : S.Infinite := by
    apply Nat.frequently_atTop_iff_infinite.mp
    unfold Filter.Frequently
    simp only [not_exists,not_and]
    exact hn
  choose! w hw using (show ∀ m ∈ S, ∃ w : Fin 2 → ℤ, w 1 ≠ 0 ∧
      (∀ i, |(w i : ℝ)| ≤ exp (c * rate A * m)) ∧
      |((weighted P w (original J (A.X m)) : ℚ) : ℝ)| ≤ exp (t * m) ∧
      |((weighted Q w (original J (A.X m)) : ℚ) : ℝ)| ≤ exp (t * m) from fun _ h ↦ h)
  by_cases hi : IndependentOn A J S w
  · obtain ⟨F,hF,hS⟩ := filter_on hs
    have hp : P 0 ≠ 0 := by
      intro h
      simp only [h,map_zero,degreeOf_zero,Nat.cast_zero] at hdeg
      exact hdeg.not_ge hc
    have he := independent_weight hF hS hi
      (budget_of_exp hc (hS.mono fun m hm ↦ (hw m hm).2.1))
      (slope_of_exp (y := value A P w) (hS.mono fun m hm ↦ (hw m hm).2.2.1)) hp
    norm_num at he
    exact ht.not_ge ((mul_nonneg (sub_nonneg.mpr hdeg.le) A.rate_pos.le).trans he)
  have hq : ∀ m ∈ S, w m 1 ≠ 0 := fun m hm ↦ (hw m hm).1
  obtain ⟨T,G,hsub,ht',hG,hp,hg,_⟩ := exists_primitive_generator
    (A := A) (J := J) (w := w) (s := 1)
    (fun _ h ↦ atPower_ne A h) (tail_independent A J hq) hi
  obtain ⟨F,hF,hT⟩ := filter_on ht'
  have hq' : ∀ m ∈ T, w m 1 ≠ 0 := fun m hm ↦ hq m (hsub hm)
  rcases cross_ne hG hd with h|h
  · exact dependent_exclusion hF hT hq' hg hp h ht
      (slope_of_exp (hT.mono fun m hm ↦ (hw m (hsub hm)).2.2.1))
  · exact dependent_exclusion hF hT hq' hg hp h ht
      (slope_of_exp (hT.mono fun m hm ↦ (hw m (hsub hm)).2.2.2))

end FloorAdelic
