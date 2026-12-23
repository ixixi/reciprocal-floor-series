module

public import FloorAdelic.Spectrum
public import Mathlib.Topology.Instances.CantorSet

/-! Normalize a finite exponent μ by t = 2/μ. The admissible t are
exactly the positive Cantor points which never drop below their initial
value under the ternary shift. -/

@[expose] public section
noncomputable section
namespace FloorAdelic
open ReciprocalFloorSeries Filter Function
open scoped Topology ENNReal

variable {a : ℕ → ℚ} {t : ℝ}

/-- A continuous extension of the ternary shift across the central gap. -/
def shift3 (x : ℝ) : ℝ := max (3*x-2) (min (3*x) (2-3*x))

private theorem shift3_continuous : Continuous shift3 := by unfold shift3; fun_prop

theorem shift3_zero {x : ℝ} (h : x ∈ cantorSet) : shift3 (x/3) = x := by
  obtain ⟨hl,hr⟩ := cantorSet_subset_unitInterval h
  unfold shift3
  rw [min_eq_left (by linarith),max_eq_right (by linarith)]
  ring

theorem shift3_two {x : ℝ} (h : x ∈ cantorSet) : shift3 ((2+x)/3) = x := by
  obtain ⟨hl,hr⟩ := cantorSet_subset_unitInterval h
  unfold shift3
  rw [max_eq_left (min_le_of_right_le (by linarith))]
  ring

theorem shift3_eq_cantorStep (ht : t ∈ cantorSet) : shift3 t = cantorStep t := by
  rw [cantorSet_eq_union_halves] at ht
  rcases ht with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · have h := cantorSet_subset_unitInterval hx
    rw [shift3_zero hx,cantorStep,ite_eq_left (Set.mem_Icc.mpr ⟨by linarith [h.1],
      by linarith [h.2]⟩)]
    ring
  · rw [shift3_two hx,cantorStep,ite_eq_right (fun h ↦ by
      linarith [h.2,(cantorSet_subset_unitInterval hx).1])]
    ring

theorem shift3_mem (ht : t ∈ cantorSet) (k : ℕ) : shift3^[k] t ∈ cantorSet := by
  induction k with
  | zero => exact ht
  | succ k ih =>
    rw [iterate_succ_apply',shift3_eq_cantorStep ih]
    exact cantorStep_mem_cantorSet ih

/-- Read the support up to n-1 in reverse order, with ternary digits 0,2. -/
def past (a : ℕ → ℚ) (n : ℕ) := 2 * mass a n / 3^n

theorem past_succ (a : ℕ → ℚ) (n : ℕ) :
    past a (n+1) = ((if a n = 0 then 0 else 2) + past a n)/3 := by
  rw [past,past,mass_succ,pow_succ]
  split <;> field_simp <;> ring

theorem past_mem (a : ℕ → ℚ) (n : ℕ) : past a n ∈ cantorSet := by
  induction n with
  | zero => simpa [past,mass] using zero_mem_cantorSet
  | succ n ih =>
    rw [past_succ,cantorSet_eq_union_halves]
    split
    · rw [zero_add]
      exact Or.inl ⟨_,ih,rfl⟩
    · exact Or.inr ⟨_,ih,rfl⟩

theorem shift3_past (a : ℕ → ℚ) (n k : ℕ) :
    shift3^[k] (past a (n+k)) = past a n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc,iterate_succ_apply,past_succ]
    split
    · rw [zero_add,shift3_zero (past_mem a _),ih]
    · rw [shift3_two (past_mem a _),ih]

theorem past_ratio {n : ℕ} (hn : a n ≠ 0) :
    ratio a n = 2 / past a n := by
  rw [ratio,ite_eq_right hn,past,div_div_eq_mul_div,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem past_eventually_gt (ha : ∃ᶠ n in atTop, a n ≠ 0)
    {c : ℝ} (hc : 0 < c) (hg : growth a < ENNReal.ofReal (2/c)) :
    ∀ᶠ n in atTop, c < past a n := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventually_lt_of_limsup_lt hg)
  filter_upwards [eventually_ge_atTop N,mass_eventually_pos ha] with n hn hp
  have hex : ∃ m, n ≤ m ∧ a m ≠ 0 := frequently_atTop.mp ha n
  let m := Nat.find hex
  have hm : n ≤ m ∧ a m ≠ 0 := Nat.find_spec hex
  have he : mass a m = mass a n := by
    symm
    apply Finset.sum_subset (Finset.range_mono hm.1)
    intro i hi hi'
    have h0 : a i = 0 := by
      by_contra h
      exact Nat.find_min hex (Finset.mem_range.mp hi) ⟨le_of_not_gt (mt Finset.mem_range.mpr hi'),h⟩
    simp [h0]
  have hs := (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < 2/c)).mp (hN m (hn.trans hm.1))
  rw [ratio,ite_eq_right hm.2,he,div_lt_div_iff₀ hp hc] at hs
  rw [past,lt_div_iff₀ (by positivity)]
  rw [mul_comm c]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3)
    hm.1) hc.le).trans_lt hs


/-- The accumulation point selected by the limsup is a minimum of its
own forward orbit. -/
theorem orbit_necessary (ha : ∃ᶠ n in atTop, a n ≠ 0)
    (ht : 0 < t) (hg : growth a = ENNReal.ofReal (2/t)) :
    t ∈ cantorSet ∧ ∀ k : ℕ, t ≤ shift3^[k] t := by
  let u := fun n ↦ ENNReal.ofReal (ratio a n)
  obtain ⟨f,hf,hf'⟩ := (MapClusterPt.limsup (u := u) (f := atTop)).exists_seq_tendsto
  change Tendsto (u ∘ f) atTop (𝓝 (growth a)) at hf
  rw [hg] at hf
  have h2 : 0 < 2/t := by positivity
  have he := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hf
  rw [ENNReal.toReal_ofReal h2.le] at he
  have hp : Tendsto (past a ∘ f) atTop (𝓝 t) := by
    have hh := (tendsto_const_nhds (x := (2:ℝ))).div he h2.ne'
    rw [div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0)] at hh
    apply hh.congr'
    filter_upwards [hf.eventually (Ioi_mem_nhds (ENNReal.ofReal_pos.mpr h2))] with n hn
    have hn' : 0 < ratio a (f n) := ENNReal.ofReal_pos.mp hn
    have hx : a (f n) ≠ 0 := fun h ↦ by simp [ratio,h] at hn'
    change 2 / (ENNReal.ofReal (ratio a (f n))).toReal = past a (f n)
    rw [ENNReal.toReal_ofReal hn'.le,past_ratio hx,div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0)]
  have hm := isClosed_cantorSet.mem_of_tendsto hp (Eventually.of_forall fun _ ↦ past_mem _ _)
  refine ⟨hm,fun k ↦ ?_⟩
  by_contra! h
  obtain ⟨c,hc,htc⟩ := exists_between h
  have hc0 := (cantorSet_subset_unitInterval (shift3_mem hm k)).1.trans_lt hc
  have hh : growth a < ENNReal.ofReal (2/c) := by
    rw [hg,ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact div_lt_div_of_pos_left (by norm_num) hc0 htc
  obtain ⟨N,hN⟩ := eventually_atTop.mp (past_eventually_gt ha hc0 hh)
  apply hc.not_ge
  apply ge_of_tendsto ((shift3_continuous.iterate k).continuousAt.tendsto.comp hp)
  filter_upwards [hf'.eventually (eventually_ge_atTop (N+k))] with n hn
  change c ≤ shift3^[k] (past a (f n))
  obtain ⟨m,hm'⟩ := Nat.exists_eq_add_of_le' (show k ≤ f n by omega)
  rw [hm',shift3_past]
  exact (hN m (by omega)).le

/-- A lower limit estimate and a single convergent subsequence at
retained positions suffice for the exponent formula. -/
theorem growth_of_past (ht : 0 < t) (hl : ∀ c < t, ∀ᶠ n in atTop, c ≤ past a n)
    (f : ℕ → ℕ) (hf : Tendsto f atTop atTop) (ha : ∀ n, a (f n) ≠ 0)
    (hp : Tendsto (past a ∘ f) atTop (𝓝 t)) :
    growth a = ENNReal.ofReal (2/t) := by
  refine le_antisymm ?_ ?_
  · rw [growth,limsup_le_iff]
    intro y hy
    obtain ⟨s,hs,hs',hsy⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
    have hs2 := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hs'
    have hs0 : 0 < s := lt_trans (by positivity) hs2
    have hc : 2/s < t := (div_lt_iff₀ hs0).mpr (by linarith [(div_lt_iff₀ ht).mp hs2])
    filter_upwards [hl _ hc] with n hn
    apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hsy
    by_cases hz : a n = 0
    · simp [ratio,hz,hs]
    rw [past_ratio hz,div_le_iff₀ ((by positivity : 0 < 2/s).trans_le hn)]
    linarith [(div_le_iff₀ hs0).mp hn]
  · let u := fun n ↦ ENNReal.ofReal (ratio a n)
    have ht' : Tendsto (u ∘ f) atTop (𝓝 (ENNReal.ofReal (2/t))) := by
      apply (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        ((tendsto_const_nhds (x := (2:ℝ))).div hp ht.ne')).congr'
      exact Eventually.of_forall fun i ↦ by simp [u,past_ratio (ha i)]
    exact ht'.limsup_eq ▸ hf.limsup_comp_le_limsup (u := u)

end FloorAdelic
