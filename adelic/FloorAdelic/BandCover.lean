module

public import FloorAdelic.NullSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! The band with k omissions corresponds to words in the alphabet
{2, 02, ..., 0^k 2}. Each symbol is a similarity of its own length. -/

@[expose] public section
noncomputable section
namespace FloorAdelic

open Function Real Filter MeasureTheory Measure Metric
open scoped Topology NNReal ENNReal Classical

def spectrumBand (x : ℚ) (k : ℕ) : Set ℝ :=
  finiteSpectrum x ∩ Set.Icc (2*3^k) (3^(k+1)-1)

def shiftBand (k : ℕ) : Set ℝ :=
  orbitMin ∩ Set.Icc (2/(3^(k+1)-1)) (1/3^k)

theorem spectrumBand_eq {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) (k : ℕ) :
    spectrumBand x k = (fun t ↦ 2 / t) '' shiftBand k := by
  rw [spectrumBand,finiteSpectrum_eq hx hb]
  ext u
  have hp : (0:ℝ) < 3^(k+1)-1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  constructor
  · rintro ⟨⟨t,ht,rfl⟩,h₁,h₂⟩
    refine ⟨t,⟨ht,?_,?_⟩,rfl⟩
    · rw [div_le_iff₀ ht.1] at h₂
      rw [div_le_iff₀ hp]
      linarith
    · rw [le_div_iff₀ ht.1] at h₁
      rw [le_div_iff₀ (by positivity)]
      linarith
  · rintro ⟨t,⟨ht,h₁,h₂⟩,rfl⟩
    refine ⟨⟨_,ht,rfl⟩,?_,?_⟩
    · rw [le_div_iff₀ (by positivity)] at h₂
      rw [le_div_iff₀ ht.1]
      linarith
    · rw [div_le_iff₀ hp] at h₁
      rw [div_le_iff₀ ht.1]
      linarith

theorem spectrumBand_dim_eq {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) (k : ℕ) :
    dimH (spectrumBand x k) = dimH (shiftBand k) := by
  apply le_antisymm
  · rw [spectrumBand_eq hx hb]
    have hf : DifferentiableOn ℝ (fun t : ℝ => 2/t) (shiftBand k) :=
      (differentiableOn_const 2).div differentiableOn_id (fun _ h => h.1.1.ne')
    exact hf.dimH_image_le
  · have hf : DifferentiableOn ℝ (fun t : ℝ => 2/t) (spectrumBand x k) :=
      (differentiableOn_const 2).div differentiableOn_id (fun _ h => h.1.1.ne')
    refine (dimH_mono ?_).trans hf.dimH_image_le
    rw [spectrumBand_eq hx hb]
    exact fun t ht => ⟨_, ⟨t,ht,rfl⟩, div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0)⟩

namespace Bands

variable {k n : ℕ} {r : ℝ}

def normal (k : ℕ) (r : ℝ) : Prop :=
  0 < r ∧ r < 1 ∧ (∑ i : Fin (k+1), r^(i.val+1)) = 1

theorem exists_normal (hk : 0 < k) : ∃ r, normal k r := by
  let f : ℝ → ℝ := fun t => ∑ i : Fin (k+1), t^(i.val+1)
  have hf : Continuous f := by unfold f; fun_prop
  have hz : f 0 = 0 := by simp [f]
  have ho : 1 < f 1 := by simp [f,hk]
  obtain ⟨r,⟨h₁,h₂⟩,h⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num)
    hf.continuousOn (show (1:ℝ) ∈ Set.Icc (f 0) (f 1) from ⟨by linarith,ho.le⟩)
  exact ⟨r,lt_of_le_of_ne h₁ (by rintro rfl; linarith),
    lt_of_le_of_ne h₂ (by rintro rfl; linarith),h⟩

theorem normal.unique (hr : normal k r) {s : ℝ} (hs : normal k s) : r = s := by
  have hm : StrictMonoOn (fun r : ℝ => ∑ i : Fin (k+1), r^(i.val+1)) (Set.Ioi 0) := by
    intro x hx y hy hxy
    exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
      (fun i _ => pow_lt_pow_left₀ hxy (le_of_lt hx) (by omega))
  exact hm.injOn hr.1 hs.1 (hr.2.2.trans hs.2.2.symm)

def rate (r : ℝ) : ℝ := log (1/r) / log 3

theorem normal.pos (h : normal k r) : 0 < rate r :=
  div_pos (log_pos ((one_lt_div h.1).mpr h.2.1)) (log_pos (by norm_num))

theorem normal.scale (h : normal k r) : (3:ℝ) ^ rate r = 1/r :=
  Real.rpow_logb (by norm_num) (by norm_num) (by have := h.1; positivity)

def branch (a : ℕ) (t : ℝ) := (2+t)/3^(a+1)

def survive (k : ℕ) : Set ℝ :=
  {x | x ∈ cantorSet ∧ ∀ j : ℕ, 1/3^(k+1) < shift3^[j] x}

theorem shiftBand_sub (k : ℕ) : shiftBand k ⊆ survive k := by
  intro x hx
  refine ⟨hx.1.2.1,fun j => lt_of_lt_of_le ?_ (hx.2.1.trans (hx.1.2.2 j))⟩
  have hp : (0:ℝ) < 3^(k+1)-1 :=
    sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega))
  rw [div_lt_div_iff₀ (by positivity) hp]
  linarith

theorem leaf {x : ℝ} (hx : x ∈ cantorSet) (hk : (1:ℝ)/3^(k+1) < x) :
    ∃ i : Fin (k+1), x = branch i (shift3^[i.val+1] x) := by
  induction k generalizing x with
  | zero =>
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
    · norm_num at hk
      linarith [(cantorSet_subset_unitInterval hy).2]
    · refine ⟨0,?_⟩
      change _ = branch 0 (shift3 _)
      rw [shift3_two hy]
      simp [branch]
  | succ k ih =>
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨y,hy,rfl⟩|⟨y,hy,rfl⟩
    · rw [pow_succ _ (k+1),← div_div] at hk
      obtain ⟨i,hi⟩ := ih hy ((div_lt_div_iff_of_pos_right (by norm_num : (0:ℝ) < 3)).mp hk)
      refine ⟨i.succ,?_⟩
      rw [Fin.val_succ,iterate_succ_apply,shift3_zero hy]
      unfold branch at *
      rw [pow_succ _ (i.val+1),← div_div,← hi]
    · refine ⟨0,?_⟩
      change _ = branch 0 (shift3 _)
      rw [shift3_two hy]
      simp [branch]

theorem descend {x : ℝ} (hx : x ∈ survive k) :
    ∃ (i : Fin (k+1)) (y : ℝ), y ∈ survive k ∧ x = branch i y := by
  obtain ⟨i,hi⟩ := leaf hx.1 (hx.2 0)
  refine ⟨i,_,⟨shift3_mem hx.1 (i.val+1),?_⟩,hi⟩
  intro j
  rw [← iterate_add_apply]
  exact hx.2 _

abbrev Word (k n : ℕ) := Fin n → Fin (k+1)

def size {k : ℕ} : {n : ℕ} → Word k n → ℕ
  | 0, _ => 0
  | _+1,w => ((w 0).val+1) + size (fun i => w i.succ)

def tile {k : ℕ} : {n : ℕ} → Word k n → Set ℝ
  | 0, _ => Set.Icc 0 1
  | _+1, w => (branch (w 0)) '' tile (fun i => w i.succ)

theorem tile_cover (k n : ℕ) : survive k ⊆ ⋃ w : Word k n, tile w := by
  intro x hx
  apply Set.mem_iUnion.mpr
  induction n generalizing x with
  | zero => exact ⟨Fin.elim0,cantorSet_subset_unitInterval hx.1⟩
  | succ n ih =>
    obtain ⟨i,y,hy,rfl⟩ := descend hx
    obtain ⟨w,hw⟩ := ih hy
    refine ⟨Fin.cons i w,?_⟩
    simp only [tile,Fin.cons_zero,Fin.cons_succ]
    exact ⟨_,hw,rfl⟩

theorem length_le (w : Word k n) : n ≤ size w := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [size]
    have := ih fun i => w i.succ
    omega

theorem tile_bound (w : Word k n) {x y : ℝ} (hx : x ∈ tile w) (hy : y ∈ tile w) :
    dist x y ≤ ((3:ℝ)^(size w))⁻¹ := by
  rw [Real.dist_eq]
  induction n generalizing x y with
  | zero =>
    rw [tile] at hx hy
    simp only [size,pow_zero,inv_one]
    exact abs_le.mpr ⟨by linarith [hx.1,hy.2],by linarith [hy.1,hx.2]⟩
  | succ n ih =>
    rw [tile] at hx hy
    obtain ⟨u,hu,rfl⟩ := hx
    obtain ⟨v,hv,rfl⟩ := hy
    have hh := ih _ hu hv
    rw [branch,branch,← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (show (0:ℝ) < 3^((w 0).val+1) by positivity),
      size,pow_add _ ((w 0).val+1), mul_comm ((3:ℝ)^((w 0).val+1)), mul_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hh (by positivity)

theorem radius_sum (hr : normal k r) (n : ℕ) :
    ∑ w : Word k n, r^size w = 1 := by
  induction n with
  | zero => simp [size]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin (k+1))).sum_comp,Fintype.sum_prod_type]
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,size,Fin.cons_zero,Fin.cons_succ,pow_add,
      ← Finset.mul_sum]
    simp only [← pow_add]
    change (∑ i : Fin (k+1), r^(i.val+1) * ∑ w : Word k n, r^(size w)) = 1
    simp only [ih,mul_one]
    exact hr.2.2

theorem tile_diam (w : Word k n) :
    ediam (tile w) ≤ ENNReal.ofReal ((3:ℝ)^size w)⁻¹ :=
  ediam_le_of_forall_dist_le fun _ hx _ hy => tile_bound w hx hy

theorem tile_cost (hr : normal k r) (w : Word k n) :
    (ediam (tile w)) ^ rate r ≤ ENNReal.ofReal (r^size w) := by
  refine (ENNReal.rpow_le_rpow (tile_diam w) hr.pos.le).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hr.pos.le, Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul (by norm_num),mul_comm (size w:ℝ), Real.rpow_mul_natCast (by norm_num),
    hr.scale,one_div,inv_pow,inv_inv]

theorem measure_le (hr : normal k r) : μH[rate r] (survive k) ≤ 1 := by
  have ht : Tendsto (fun n : ℕ => ((3:ℝ)^n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have ht' := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at ht'
  apply (hausdorffMeasure_le_liminf_sum (rate r) (survive k) _ ht' (fun n => @tile k n)
    (Eventually.of_forall fun n w => (tile_diam w).trans (ENNReal.ofReal_le_ofReal
      (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (length_le w)))))
    (Eventually.of_forall (tile_cover k))).trans
  refine liminf_le_of_le (h := ?_)
  intro z hz
  obtain ⟨n,hn⟩ := hz.exists
  refine hn.trans ((Finset.sum_le_sum fun w _ => tile_cost hr w).trans ?_)
  have := hr.1
  rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ => by positivity),radius_sum hr n,ENNReal.ofReal_one]

theorem upper (hr : normal k r) : dimH (shiftBand k) ≤ ENNReal.ofReal (rate r) := by
  let d : ℝ≥0 := ⟨_,hr.pos.le⟩
  have hn : μH[(d:ℝ)] (survive k) ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (measure_le hr)
  refine (dimH_mono (shiftBand_sub k)).trans ?_
  change _ ≤ ENNReal.ofReal (d:ℝ)
  rw [ENNReal.ofReal_coe_nnreal]
  exact dimH_le_of_hausdorffMeasure_ne_top hn

end Bands
end FloorAdelic
