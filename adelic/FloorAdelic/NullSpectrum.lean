module

public import FloorAdelic.Realization
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! At the critical Cantor dimension the finite spectrum has Hausdorff
measure zero. Each positive orbit minimum stays clear of a neighbourhood
of zero. The resulting invariant sets omit an entire cylinder. -/

@[expose] public section
noncomputable section
namespace FloorAdelic
open ReciprocalFloorSeries Filter Function MeasureTheory Measure Metric
open scoped Topology ENNReal NNReal

/-- Positive Cantor points which are minima of their forward orbits. -/
def orbitMin : Set ℝ :=
  {t | 0 < t ∧ t ∈ cantorSet ∧ ∀ k : ℕ, t ≤ shift3^[k] t}

/-- All positive finite exponents from finite rational alphabets and infinite support. -/
def finiteSpectrum (x : ℚ) : Set ℝ :=
  {u | 0 < u ∧ ∃ a : ℕ → ℚ, (Set.range a).Finite ∧ (∃ᶠ n in atTop, a n ≠ 0) ∧
    exponent (series x a) = ENNReal.ofReal u}

theorem finiteSpectrum_eq {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) :
    finiteSpectrum x = (fun t ↦ 2 / t) '' orbitMin := by
  ext u
  constructor
  · rintro ⟨hu,ha⟩
    have hp : 0 < 2 / u := by positivity
    have hi := div_div_cancel₀ (b := u) (by norm_num : (2:ℝ) ≠ 0)
    refine ⟨_,⟨hp,(spectrum_iff hx hb hp).mp ?_⟩,hi⟩
    rwa [hi]
  · rintro ⟨t,⟨ht,hm⟩,rfl⟩
    exact ⟨by positivity,(spectrum_iff hx hb ht).mpr hm⟩

local notation "δ" => (Real.log 2 / Real.log 3)

private theorem delta_nonneg : 0 ≤ δ :=
  div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))

private theorem critical_scale : (3:ℝ≥0∞) ^ δ = 2 := by
  have h : (3:ℝ) ^ δ = 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have he := ENNReal.ofReal_rpow_of_nonneg (by norm_num : (0:ℝ) ≤ 3) delta_nonneg
  rw [h] at he
  norm_num at he
  exact he

private theorem radius_power (n : ℕ) :
    ENNReal.ofReal ((3:ℝ)^n)⁻¹ ^ δ = ((2:ℝ≥0∞)^n)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat,ENNReal.inv_rpow,← ENNReal.rpow_natCast_mul,mul_comm (n:ℝ),
    ENNReal.rpow_mul_natCast,critical_scale]

private def cylinder (n : ℕ) (w : Fin n → Bool) : Set ℝ :=
  {x | ∃ f : ℕ → Bool, (∀ i : Fin n, f i = w i) ∧
    Real.ofDigits (fun i ↦ cond (f i) (2 : Fin 3) 0) = x}

private theorem cylinder_diam (n : ℕ) (w : Fin n → Bool) :
    ediam (cylinder n w) ≤ ENNReal.ofReal ((3:ℝ)^n)⁻¹ := by
  apply ediam_le_of_forall_dist_le
  rintro _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
  rw [Real.dist_eq]
  have h : ∀ i < n, cond (f i) (2 : Fin 3) 0 = cond (g i) (2 : Fin 3) 0 := by
    intro i hi
    rw [(hf ⟨i,hi⟩).trans (hg ⟨i,hi⟩).symm]
  simpa using Real.abs_ofDigits_sub_ofDigits_le
    (x := fun i ↦ cond (f i) (2 : Fin 3) 0) (y := fun i ↦ cond (g i) (2 : Fin 3) 0) h

private theorem cylinder_cover (n : ℕ) : cantorSet ⊆ ⋃ w, cylinder n w := by
  intro x hx
  let f := cantorSetEquivNatToBool ⟨x,hx⟩
  refine Set.mem_iUnion.mpr ⟨(fun i ↦ f i),f,fun _ ↦ rfl,?_⟩
  exact congrArg Subtype.val (cantorSetEquivNatToBool.symm_apply_apply ⟨x,hx⟩)

private theorem inv_three_tendsto : Tendsto (fun n : ℕ ↦ ((3:ℝ)^n)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

/-- Cover the ternary Cantor set by its two-symbol cylinders at each depth. -/
theorem cantorSet_critical_le : μH[δ] cantorSet ≤ 1 := by
  have hr := ENNReal.tendsto_ofReal inv_three_tendsto
  rw [ENNReal.ofReal_zero] at hr
  apply (hausdorffMeasure_le_liminf_sum δ cantorSet _ hr cylinder
    (Eventually.of_forall cylinder_diam) (Eventually.of_forall cylinder_cover)).trans
  refine liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  apply hn.trans
  calc
    _ ≤ ∑ _ : Fin n → Bool, ENNReal.ofReal ((3:ℝ)^n)⁻¹ ^ δ :=
      Finset.sum_le_sum fun i _ ↦ ENNReal.rpow_le_rpow (cylinder_diam n i) delta_nonneg
    _ = 1 := by
      rw [radius_power,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,Nat.cast_pow,Nat.cast_ofNat]
      exact ENNReal.mul_inv_cancel (by positivity) (by finiteness)

private def branches (S : Set ℝ) : Set ℝ :=
  (fun x ↦ x/3) '' S ∪ (fun x ↦ (2+x)/3) '' S

private theorem branch_lipschitz (a : ℝ) :
    LipschitzWith (3:ℝ≥0)⁻¹ (fun x : ℝ ↦ (a+x)/3) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq,Real.dist_eq,← sub_div,add_sub_add_left_eq_sub,abs_div]
  norm_num [div_eq_mul_inv,mul_comm]

private theorem branches_measure (S : Set ℝ) : μH[δ] (branches S) ≤ μH[δ] S := by
  have h₀ : LipschitzWith (3:ℝ≥0)⁻¹ (fun x : ℝ ↦ x/3) := by
    simpa using branch_lipschitz 0
  apply (measure_union_le _ _).trans
  apply (add_le_add (h₀.hausdorffMeasure_image_le delta_nonneg S)
    ((branch_lipschitz 2).hausdorffMeasure_image_le delta_nonneg S)).trans
  rw [← add_mul,ENNReal.coe_inv (by norm_num),ENNReal.coe_ofNat,ENNReal.inv_rpow,
    critical_scale,ENNReal.inv_two_add_inv_two,one_mul]

/-- Cantor points whose orbits avoid the initial interval of length ε. -/
private def survivor (ε : ℝ) : Set ℝ :=
  cantorSet ∩ ⋂ k : ℕ, {x | ε ≤ shift3^[k] x}

private theorem survivor_measurable (ε : ℝ) : MeasurableSet (survivor ε) := by
  have h : Continuous shift3 := by unfold shift3; fun_prop
  exact (isClosed_cantorSet.inter (isClosed_iInter fun k ↦
    isClosed_le continuous_const (h.iterate k))).measurableSet

private theorem survivor_sub (ε : ℝ) (n : ℕ) :
    survivor ε ⊆ branches^[n] (survivor ε) := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    rintro x ⟨hx,h⟩
    have hm : shift3 x ∈ survivor ε := by
      refine ⟨shift3_mem hx 1,Set.mem_iInter.mpr fun k ↦ ?_⟩
      exact Set.mem_iInter.mp h (k+1)
    have hi := ih hm
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨y,hy,rfl⟩ | ⟨y,hy,rfl⟩
    · rw [shift3_zero hy] at hi
      exact Or.inl ⟨_,hi,rfl⟩
    · rw [shift3_two hy] at hi
      exact Or.inr ⟨_,hi,rfl⟩

private theorem scaled_sub (S : Set ℝ) (n : ℕ) :
    (fun x ↦ x / 3^n) '' S ⊆ branches^[n] S := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply']
    rintro _ ⟨x,hx,rfl⟩
    exact Or.inl ⟨_,ih ⟨x,hx,rfl⟩,by simp only [pow_succ,div_div]⟩

private theorem iter_measure (S : Set ℝ) (n : ℕ) :
    μH[δ] (branches^[n] S) ≤ μH[δ] S := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (branches_measure _).trans ih

/-- The original set and a scaled copy are disjoint subsets of the
same iterated union. Its measure is at most that of the original set. -/
private theorem survivor_null {ε : ℝ} (hε : 0 < ε) : μH[δ] (survivor ε) = 0 := by
  obtain ⟨n,hn⟩ := (inv_three_tendsto.eventually (gt_mem_nhds hε)).exists
  let K := survivor ε
  let D := (fun x ↦ x / 3^n) '' K
  have hd : Disjoint D K := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hy
    have h₁ := (cantorSet_subset_unitInterval hx.1).2
    have h₂ : ε ≤ x / 3^n := Set.mem_iInter.mp hy.2 0
    have h₃ := div_le_div_of_nonneg_right h₁ (by positivity : (0:ℝ) ≤ 3^n)
    rw [one_div] at h₃
    exact hn.not_ge (h₂.trans h₃)
  have hfin : μH[δ] K ≠ ∞ :=
    ((measure_mono (show K ⊆ cantorSet from Set.inter_subset_left)).trans
      cantorSet_critical_le).trans_lt ENNReal.one_lt_top |>.ne
  have hD : μH[δ] D = 0 := by
    have hu : D ∪ K ⊆ branches^[n] K :=
      Set.union_subset (scaled_sub K n) (survivor_sub ε n)
    apply nonpos_iff_eq_zero.mp
    apply ENNReal.le_of_add_le_add_left hfin
    rw [add_zero,add_comm,← measure_union hd (survivor_measurable ε)]
    exact (measure_mono hu).trans (iter_measure K n)
  have hf : DifferentiableOn ℝ (fun y : ℝ ↦ y * 3^n) D := by fun_prop
  apply measure_mono_null _ (hf.hausdorffMeasure_image_eq_zero delta_nonneg hD)
  intro x hx
  exact ⟨_,⟨x,hx,rfl⟩,div_mul_cancel₀ x (by positivity : (3:ℝ)^n ≠ 0)⟩

theorem orbitMin_null : μH[δ] orbitMin = 0 := by
  apply measure_mono_null _ (measure_iUnion_null
    (fun n : ℕ ↦ survivor_null (by positivity : (0:ℝ) < ((3:ℝ)^n)⁻¹)))
  rintro x ⟨hx,hc,hm⟩
  obtain ⟨n,hn⟩ := (inv_three_tendsto.eventually (gt_mem_nhds hx)).exists
  exact Set.mem_iUnion.mpr ⟨n,hc,Set.mem_iInter.mpr fun k ↦ hn.le.trans (hm k)⟩

/-- The spectrum is null even in the critical Hausdorff dimension. -/
theorem finiteSpectrum_null {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) :
    μH[Real.log 2 / Real.log 3] (finiteSpectrum x) = 0 := by
  rw [finiteSpectrum_eq hx hb]
  have hf : DifferentiableOn ℝ (fun t : ℝ ↦ 2 / t) orbitMin :=
    (differentiableOn_const 2).div differentiableOn_id (fun _ h ↦ h.1.ne')
  exact hf.hausdorffMeasure_image_eq_zero delta_nonneg orbitMin_null

end FloorAdelic
