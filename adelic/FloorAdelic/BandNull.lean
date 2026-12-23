module

public import FloorAdelic.BandCover

/-! Each band has zero Hausdorff measure in its own dimension. The critical
weights sum to one, while avoiding an interval above the smallest fixed
point omits an entire cylinder at some finite depth. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Bands

open Function Real Filter MeasureTheory Measure Metric
open scoped NNReal ENNReal Topology

variable {k : ℕ} {r : ℝ}

def edge (k : ℕ) : ℝ := 2/(3^(k+1)-1)

theorem edge_pos (k : ℕ) : 0 < edge k :=
  div_pos (by norm_num) (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))

theorem edge_gt (k : ℕ) : (1:ℝ)/3^(k+1) < edge k := by
  have hp : (0:ℝ) < 3^(k+1)-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  rw [edge,div_lt_div_iff₀ (by positivity) hp]
  linarith

private def high (ε : ℝ) : Set ℝ :=
  cantorSet ∩ ⋂ j : ℕ, {x | ε ≤ shift3^[j] x}

private theorem measurable_high (ε : ℝ) : MeasurableSet (high ε) := by
  have h : Continuous shift3 := by unfold shift3; fun_prop
  exact (isClosed_cantorSet.inter (isClosed_iInter fun j ↦
    isClosed_le continuous_const (h.iterate j))).measurableSet

private def unionMaps (k : ℕ) (S : Set ℝ) := ⋃ i : Fin (k+1), (branch i) '' S

private theorem high_sub {ε : ℝ} (he : edge k < ε) (n : ℕ) :
    high ε ⊆ (unionMaps k)^[n] (high ε) := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    rintro x ⟨hx,hs⟩
    have h : (1:ℝ)/3^(k+1) < x :=
      ((edge_gt k).trans he).trans_le (Set.mem_iInter.mp hs 0)
    obtain ⟨i,hi⟩ := leaf hx h
    refine Set.mem_iUnion.mpr ⟨i,_,ih ⟨shift3_mem hx (i.val+1),?_⟩,hi.symm⟩
    apply Set.mem_iInter.mpr
    intro j
    change ε ≤ shift3^[j] _
    rw [← iterate_add_apply]
    exact Set.mem_iInter.mp hs _

private theorem branch_mass (hr : normal k r) (i : ℕ) (S : Set ℝ) :
    μH[rate r] (branch i '' S) ≤ ENNReal.ofReal (r^(i+1)) * μH[rate r] S := by
  let c : ℝ≥0 := ⟨((3:ℝ)^(i+1))⁻¹,by positivity⟩
  have h : LipschitzWith c (branch i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist _ _ ≤ ((3:ℝ)^(i+1))⁻¹ * dist x y
    rw [Real.dist_eq,Real.dist_eq,branch,branch,← sub_div,add_sub_add_left_eq_sub,abs_div,
      abs_of_pos (show (0:ℝ) < 3^(i+1) by positivity),div_eq_mul_inv,mul_comm]
  have he : (c:ℝ≥0∞)^rate r = ENNReal.ofReal (r^(i+1)) := by
    rw [← ENNReal.ofReal_coe_nnreal,ENNReal.ofReal_rpow_of_nonneg c.coe_nonneg hr.pos.le]
    change ENNReal.ofReal ((((3:ℝ)^(i+1))⁻¹)^rate r) = _
    rw [Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
      mul_comm ((i+1:ℕ):ℝ), Real.rpow_mul_natCast (by norm_num),hr.scale,one_div,inv_pow,inv_inv]
  rw [← he]
  exact h.hausdorffMeasure_image_le hr.pos.le S

private theorem mass (hr : normal k r) (S : Set ℝ) (n : ℕ) :
    μH[rate r] ((unionMaps k)^[n] S) ≤ μH[rate r] S := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply',unionMaps]
    refine (measure_iUnion_fintype_le _ _).trans
      ((Finset.sum_le_sum (fun i _ => branch_mass hr i.val _)).trans ?_)
    rw [← Finset.sum_mul,← ENNReal.ofReal_sum_of_nonneg (fun i _ => pow_nonneg hr.1.le _),
      hr.2.2,ENNReal.ofReal_one,one_mul]
    exact ih

private def shrink (k n : ℕ) (x : ℝ) := edge k + (x-edge k)/(3^(k+1))^n

private theorem shrink_sub (k n : ℕ) (S : Set ℝ) :
    shrink k n '' S ⊆ (unionMaps k)^[n] S := by
  induction n with
  | zero =>
    rintro _ ⟨x,hx,rfl⟩
    simpa [shrink] using hx
  | succ n ih =>
    rw [iterate_succ_apply']
    rintro _ ⟨x,hx,rfl⟩
    refine Set.mem_iUnion.mpr ⟨Fin.last k,_,ih ⟨x,hx,rfl⟩,?_⟩
    have hp : (0:ℝ) < 3^(k+1)-1 :=
      sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
    rw [branch,Fin.val_last,shrink,shrink,pow_succ _ n,← div_div,div_eq_iff (by positivity),
      add_mul,div_mul_cancel₀ _ (by positivity)]
    have h : edge k * (3^(k+1)-1) = 2 := div_mul_cancel₀ _ hp.ne'
    linarith

private theorem high_null (hr : normal k r) {ε : ℝ} (he : edge k < ε) :
    μH[rate r] (high ε) = 0 := by
  have ht : Tendsto (fun n : ℕ => (((3:ℝ)^(k+1))^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_pow₀ (by norm_num) (by omega)))
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr he))).exists
  let K := high ε
  let D := shrink k n '' K
  have hd : Disjoint D K := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ hy
    have h₁ := (cantorSet_subset_unitInterval hx.1).2
    have h₂ : ε ≤ shrink k n x := Set.mem_iInter.mp hy.2 0
    have h₃ := div_le_div_of_nonneg_right (show x-edge k ≤ 1 by linarith [edge_pos k])
      (by positivity : (0:ℝ) ≤ (3^(k+1))^n)
    rw [one_div] at h₃
    unfold shrink at h₂
    linarith
  have hfin : μH[rate r] K ≠ ∞ := by
    have hs : K ⊆ survive k := fun _ h => ⟨h.1,fun i =>
      ((edge_gt _).trans he).trans_le (Set.mem_iInter.mp h.2 i)⟩
    exact ((measure_mono hs).trans (measure_le hr)).trans_lt ENNReal.one_lt_top |>.ne
  have hD : μH[rate r] D = 0 := by
    have hu : D ∪ K ⊆ (unionMaps k)^[n] K :=
      Set.union_subset (shrink_sub k n K) (high_sub he n)
    apply nonpos_iff_eq_zero.mp
    apply ENNReal.le_of_add_le_add_left hfin
    rw [add_zero,add_comm,← measure_union hd (measurable_high ε)]
    exact (measure_mono hu).trans (mass hr K n)
  have hf : DifferentiableOn ℝ (fun y : ℝ ↦ edge k + (y-edge k) * (3^(k+1))^n) D := by fun_prop
  apply measure_mono_null _ (hf.hausdorffMeasure_image_eq_zero hr.pos.le hD)
  intro x hx
  refine ⟨_,⟨x,hx,rfl⟩,?_⟩
  dsimp only [shrink]
  rw [add_sub_cancel_left,div_mul_cancel₀ _ (by positivity),add_sub_cancel]

theorem null (hr : normal k r) : μH[rate r] (shiftBand k) = 0 := by
  have ht : Tendsto (fun n : ℕ => ((3:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  let := nullSingletonClass_hausdorff ℝ hr.pos
  apply measure_mono_null _ (measure_union_null (measure_singleton (edge k)) (measure_iUnion_null
    (fun n : ℕ => high_null hr (lt_add_of_pos_right (edge k) (by positivity : 0 < ((3:ℝ)^n)⁻¹)))))
  rintro x ⟨hx,hl,_⟩
  rcases eq_or_lt_of_le (show edge k ≤ x from hl) with h|h
  · exact Or.inl (Set.mem_singleton_iff.mpr h.symm)
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr h))).exists
  exact Or.inr (Set.mem_iUnion.mpr ⟨n,hx.2.1,
    Set.mem_iInter.mpr fun j => le_trans (by linarith) (hx.2.2 j)⟩)

end FloorAdelic.Bands

namespace FloorAdelic
open Real MeasureTheory Measure Bands

theorem spectrumBand_null {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) {k : ℕ}
    {L : ℝ} (hl : 1 < L) (he : (∑ i : Fin (k+1), (1/L)^(i.val+1)) = 1) :
    μH[log L / log 3] (spectrumBand x k) = 0 := by
  have hr : normal k (1/L) := ⟨by positivity,(div_lt_one (by linarith : 0 < L)).mpr hl,he⟩
  have h : Bands.rate (1/L) = log L / log 3 := by rw [Bands.rate,one_div,one_div,inv_inv]
  rw [spectrumBand_eq hx hb,← h]
  have hf : DifferentiableOn ℝ (fun t : ℝ => 2/t) (shiftBand k) :=
    (differentiableOn_const 2).div differentiableOn_id (fun _ h => h.1.1.ne')
  exact hf.hausdorffMeasure_image_eq_zero hr.pos.le (Bands.null hr)

end FloorAdelic
