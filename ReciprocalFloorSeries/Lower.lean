module

public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! A common denominator before each retained term gives a lower bound
for the irrationality exponent. No coprimality of floor values is needed. -/

@[expose] public section

open Filter Finset
open scoped ENNReal

namespace ReciprocalFloorSeries

noncomputable section

def weight (A : ℝ) (n : ℕ) : ℝ := (⌊A ^ (3 ^ (n + 1) : ℕ)⌋₊ : ℝ)⁻¹

def series (A : ℝ) (a : ℕ → ℚ) : ℝ := ∑' n, (a n : ℝ) * weight A n

def mass (a : ℕ → ℚ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, if a i = 0 then 0 else (3 : ℝ) ^ i

def ratio (a : ℕ → ℚ) (n : ℕ) : ℝ :=
  if a n = 0 then 0 else 3 ^ n / mass a n

def growth (a : ℕ → ℚ) : ℝ≥0∞ :=
  limsup (fun n => ENNReal.ofReal (ratio a n)) atTop

variable {a : ℕ → ℚ}

theorem mass_nonneg (a : ℕ → ℚ) (n : ℕ) : 0 ≤ mass a n := by
  unfold mass
  apply sum_nonneg
  intro i _
  split <;> positivity

theorem mass_succ (a : ℕ → ℚ) (n : ℕ) :
    mass a (n + 1) = mass a n + if a n = 0 then 0 else 3 ^ n :=
  sum_range_succ _ _

theorem mass_bound (a : ℕ → ℚ) (n : ℕ) : 2 * mass a n < 3 ^ n := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass_succ, pow_succ]
    split <;> linarith [show 0 < (3 : ℝ)^n by positivity]

theorem mass_eventually_pos (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    ∀ᶠ n in atTop, 0 < mass a n := by
  obtain ⟨i, hi⟩ := ha.exists
  filter_upwards [eventually_gt_atTop i] with n hn
  unfold mass
  apply sum_pos'
  · intro j _
    split <;> positivity
  · exact ⟨i, mem_range.mpr hn, by simp [hi]⟩

def exponent (x : ℝ) : ℝ≥0∞ :=
  ⨆ p : ℝ, ⨆ _ : LiouvilleWith p x, ENNReal.ofReal p

namespace Bounds

variable {A : ℝ} {a : ℕ → ℚ}

def height (A : ℝ) (n : ℕ) : ℝ := A ^ (3 ^ (n+1) : ℕ)

def truncation (A : ℝ) (a : ℕ → ℚ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (a i : ℝ) * weight A i

theorem height_one (hA : 1 < A) (n : ℕ) : 1 ≤ height A n :=
  one_le_pow₀ hA.le

theorem height_tendsto (hA : 1 < A) : Tendsto (height A) atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt hA).comp
    ((tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 3 by decide)).comp
      (tendsto_add_atTop_nat 1))

theorem denom_pos (hA : 1 < A) (n : ℕ) : 0 < ⌊height A n⌋₊ :=
  Nat.le_floor (by simpa using height_one hA n)

theorem weights (hA : 1 < A) (n : ℕ) :
    1 / height A n ≤ weight A n ∧ weight A n ≤ 2 / height A n := by
  have hu := height_one hA n
  have hv : (1 : ℝ) ≤ ⌊height A n⌋₊ := by exact_mod_cast denom_pos hA n
  have hp : 0 < height A n := by linarith
  have hq : (0 : ℝ) < ⌊height A n⌋₊ := by linarith
  change _ ≤ (⌊height A n⌋₊ : ℝ)⁻¹ ∧ (⌊height A n⌋₊ : ℝ)⁻¹ ≤ _
  rw [← one_div]
  exact ⟨one_div_le_one_div_of_le hq (Nat.floor_le hp.le),
    (div_le_div_iff₀ hq hp).mpr (by linarith [Nat.lt_floor_add_one (height A n)])⟩

theorem weight_summable (hA : 1 < A) : Summable (weight A) := by
  have hp := zero_lt_one.trans hA
  refine Summable.of_nonneg_of_le (fun i => by unfold weight; positivity) ?_
    ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hA)).mul_left 2)
  intro i
  rw [inv_pow, ← div_eq_mul_inv]
  exact (weights hA i).2.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (pow_le_pow_right₀ hA.le ((Nat.le_succ i).trans (Nat.lt_pow_self (by decide : 1 < 3)).le)))

theorem error_bound (hA : 1 < A) {C : ℝ} (hC : 0 < C) (ha : ∀ i, |(a i : ℝ)| ≤ C) (n : ℕ) :
    |series A a - truncation A a n| ≤ (2 * C * (1 - A⁻¹)⁻¹) / height A n := by
  have hp : (0 : ℝ) < A := by linarith
  let f i := (a i : ℝ) * weight A i
  have hf : Summable f := by
    apply Summable.of_norm_bounded ((weight_summable hA).mul_left C)
    intro i
    have hw : 0 ≤ weight A i := by unfold weight; positivity
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_right (ha i) hw
  have he : series A a = truncation A a n + ∑' i, f (i+n) :=
    (hf.sum_add_tsum_nat_add n).symm
  rw [he, add_sub_cancel_left, ← Real.norm_eq_abs]
  have hgeo := (hasSum_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ hA)).mul_left (2 * C / height A n)
  have hm (i : ℕ) : ‖f (i+n)‖ ≤ 2 * C / height A n * A⁻¹ ^ i := by
    have hle : 3 ^ (n+1) + i ≤ (3 : ℕ) ^ (i+n+1) := by
      induction i with
      | zero => simp
      | succ i ih =>
        have := Nat.pow_lt_pow_right (by decide : 1 < 3) (show i+n+1 < i+1+n+1 by omega)
        omega
    have hx : height A n * (A : ℝ)^i ≤ height A (i+n) := by
      unfold height
      rw [← pow_add]
      exact pow_le_pow_right₀ hA.le hle
    have hw : 0 ≤ weight A (i+n) := by unfold weight; positivity
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, inv_pow, ← div_eq_mul_inv, div_div]
    calc
      _ ≤ C * (2 / height A (i+n)) :=
        mul_le_mul (ha _) (weights hA _).2 hw hC.le
      _ = 2 * C / height A (i+n) := by rw [← mul_div_assoc, mul_comm C]
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
        (mul_pos (lt_of_lt_of_le zero_lt_one (height_one hA n)) (by positivity)) hx
  have hn := Summable.of_nonneg_of_le (fun i => norm_nonneg _) hm hgeo.summable
  exact (norm_tsum_le_tsum_norm hn).trans
    ((hn.tsum_le_tsum hm hgeo.summable).trans_eq (hgeo.tsum_eq.trans (by ring)))

theorem truncation_ne (hA : 1 < A) (hz : ∀ n, ∃ z : ℤ, a n = z)
    {C : ℝ} (hC : 0 < C) (ha : ∀ i, |(a i : ℝ)| ≤ C) :
    ∀ᶠ n in atTop, a n ≠ 0 → series A a ≠ truncation A a n := by
  let K := 2 * C * (1 - A⁻¹)⁻¹
  filter_upwards [(height_tendsto hA).eventually (eventually_gt_atTop K)] with n hn hne heq
  have hp : 0 < height A n := zero_lt_one.trans_le (height_one hA _)
  have hnext : height A (n+1) = height A n ^ 3 := by
    unfold height
    rw [pow_succ (3 : ℕ) (n+1), pow_mul]
  have hk : K < height A n ^ 2 := hn.trans_le (by
    simpa [sq] using mul_le_mul_of_nonneg_left (height_one hA n) hp.le)
  have ht : |series A a - truncation A a (n+1)| < 1 / height A n := by
    refine (error_bound hA hC ha _).trans_lt ?_
    rw [hnext, div_lt_div_iff₀ (by positivity) hp, one_mul, pow_succ]
    exact mul_lt_mul_of_pos_right hk hp
  have hb : 1 ≤ |(a n : ℝ)| := by
    obtain ⟨z,hz'⟩ := hz n
    have hzn : z ≠ 0 := by intro h; simp [hz', h] at hne
    rw [hz']
    exact_mod_cast Int.one_le_abs hzn
  rw [heq, truncation, truncation, sum_range_succ, sub_add_cancel_left, abs_neg, abs_mul] at ht
  exact ht.not_ge ((weights hA n).1.trans
    ((le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) hb)))

/-- Use the product of the preceding nonzero terms’ denominators. It is at most
A^(3 mass) and at least as large as each factor. -/
theorem fraction (hA : 1 < A) (hz : ∀ n, ∃ z : ℤ, a n = z) (n : ℕ) :
    ∃ (q : ℕ) (p : ℤ), 0 < q ∧ (q : ℝ) ≤ A ^ (mass a n * 3) ∧
      (∀ i < n, a i ≠ 0 → ⌊height A i⌋₊ ≤ q) ∧
      truncation A a n = (p : ℝ) / q := by
  have hp : (0 : ℝ) < A := zero_lt_one.trans hA
  induction n with
  | zero =>
    refine ⟨1, 0, by decide, ?_, ?_, ?_⟩ <;> simp [mass, truncation]
  | succ n ih =>
    obtain ⟨q,p,hq,hb,hd,he⟩ := ih
    have hs : truncation A a (n+1) = truncation A a n + (a n : ℝ) * weight A n :=
      sum_range_succ _ _
    rw [mass_succ, hs]
    by_cases h : a n = 0
    · refine ⟨q, p, hq, by simpa [h] using hb, ?_, by simp [he, h]⟩
      intro i hi hai
      exact hd i (lt_of_le_of_ne (Nat.le_of_lt_succ hi) (by rintro rfl; contradiction)) hai
    let d := ⌊height A n⌋₊
    have hd' : 0 < d := denom_pos hA _
    obtain ⟨z,hz'⟩ := hz n
    refine ⟨q*d, p*d+z*q, by positivity, ?_, ?_, ?_⟩
    · have hdle : (d : ℝ) ≤ height A n :=
        Nat.floor_le (zero_le_one.trans (height_one hA n))
      rw [ite_eq_right h, add_mul, Real.rpow_add hp, Nat.cast_mul]
      have hh : A ^ ((3 : ℝ)^n * 3) = height A n := by
        rw [← pow_succ, height, ← Real.rpow_natCast (A : ℝ) (3 ^ (n+1))]
        norm_num
      rw [hh]
      exact mul_le_mul hb hdle (by positivity) (by positivity)
    · intro i hi hai
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt | rfl
      · exact (hd i lt hai).trans (Nat.le_mul_of_pos_right _ hd')
      · exact Nat.le_mul_of_pos_left _ hq
    · rw [he, hz']
      change _ + _ * (d : ℝ)⁻¹ = _
      push_cast
      field_simp
theorem approximations (hA : 1 < A) (hz : ∀ n, ∃ z : ℤ, a n = z)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) {C : ℝ} (hC : 0 < C) (hc : ∀ i, |(a i : ℝ)| ≤ C)
    {s : ℝ} (hs : 0 ≤ s) (hr : ∃ᶠ n in atTop, s < ratio a n) :
    LiouvilleWith s (series A a) := by
  have hp : 0 < A := zero_lt_one.trans hA
  let K := 2 * C * (1 - A⁻¹)⁻¹
  have hk : 0 ≤ K := by
    have := sub_pos.mpr (inv_lt_one_of_one_lt₀ hA)
    unfold K
    positivity
  refine ⟨K+1, frequently_atTop.mpr fun B => ?_⟩
  obtain ⟨i,hi,hB⟩ := (ha.and_eventually
    ((height_tendsto hA).eventually (eventually_ge_atTop (B : ℝ)))).exists
  obtain ⟨n,hn,hi',hm,he⟩ := (hr.and_eventually ((eventually_gt_atTop i).and
    ((mass_eventually_pos ha).and (truncation_ne hA hz hC hc)))).exists
  obtain ⟨q,p,hq,hb,hd,heq⟩ := fraction hA hz n
  have hn' : a n ≠ 0 := by
    intro hh
    rw [ratio, ite_eq_left hh] at hn
    exact hn.not_ge hs
  rw [ratio, ite_eq_right hn'] at hn
  have hle : (q : ℝ) ^ s ≤ height A n := by
    refine (Real.rpow_le_rpow (by positivity) hb hs).trans ?_
    rw [← Real.rpow_mul hp.le, height, ← Real.rpow_natCast A (3 ^ (n+1))]
    apply Real.rpow_le_rpow_of_exponent_le hA.le
    push_cast
    rw [pow_succ]
    linarith [(lt_div_iff₀ hm).mp hn]
  refine ⟨q, (Nat.le_floor hB).trans (hd i hi' hi), p, ?_, ?_⟩
  · rw [← heq]
    exact he hn'
  · rw [← heq]
    have ht : 0 < height A n := zero_lt_one.trans_le (height_one hA n)
    exact (error_bound hA hC hc n).trans_lt
      ((div_le_div_of_nonneg_left hk (by positivity) hle).trans_lt
        (div_lt_div_of_pos_right (by linarith : K < K+1) (by positivity)))

end Bounds

open Bounds

variable {A : ℝ}

theorem two_le_growth (ha : ∃ᶠ n in atTop, a n ≠ 0) : 2 ≤ growth a := by
  rw [← ENNReal.ofReal_ofNat 2, growth, le_limsup_iff]
  intro y hy
  refine (ha.and_eventually (mass_eventually_pos ha)).mono fun n hn => hy.trans_le ?_
  apply ENNReal.ofReal_le_ofReal
  rw [ratio, ite_eq_right hn.1, le_div_iff₀ hn.2]
  exact (mass_bound a n).le

theorem lower_integral (hA : 1 < A) (hz : ∀ n, ∃ z : ℤ, a n = z)
    (hf : (Set.range a).Finite) (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    growth a ≤ exponent (series A a) := by
  obtain ⟨M,hM⟩ := (hf.image (fun q : ℚ => |(q : ℝ)|)).bddAbove
  have hb (n : ℕ) : |(a n : ℝ)| ≤ |M| + 1 :=
    (hM (Set.mem_image_of_mem (fun q : ℚ => |(q : ℝ)|) (Set.mem_range_self n))).trans
      ((le_abs_self M).trans (by linarith))
  by_contra! h
  obtain ⟨s,hs,hx,hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hg : ∃ᶠ n in atTop, s < ratio a n := by
    unfold growth at hr
    exact (frequently_lt_of_lt_limsup (h := hr)).mono fun _ hn =>
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hn
  have ht := approximations hA hz ha (by positivity) hb hs hg
  exact hx.not_ge (le_iSup₂_of_le s ht le_rfl)

theorem clear_denominators {ι : Type*} {a : ι → ℚ} (h : (Set.range a).Finite) :
    ∃ d : ℚ, d ≠ 0 ∧ ∀ n, ∃ z : ℤ, d * a n = z := by
  classical
  let D := ∏ q ∈ h.toFinset, q.den
  have hd : D ≠ 0 := prod_ne_zero_iff.mpr fun q _ => q.den_pos.ne'
  refine ⟨D, by exact_mod_cast hd, fun n => ?_⟩
  obtain ⟨m, hm⟩ : (a n).den ∣ D :=
    dvd_prod_of_mem Rat.den (h.mem_toFinset.mpr (Set.mem_range_self n))
  refine ⟨(m : ℤ) * (a n).num, ?_⟩
  rw [hm, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_comm, ← mul_assoc,
    Rat.mul_den_eq_num, mul_comm]

theorem growth_scale {d : ℚ} (hd : d ≠ 0) (a : ℕ → ℚ) :
    growth (fun n => d * a n) = growth a := by
  simp only [growth, ratio, mass, mul_eq_zero, hd, false_or]

/-- The growth lower bound for arbitrary real bases and signed finite alphabets. -/
theorem growth_le_exponent (hA : 1 < A) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) : growth a ≤ exponent (series A a) := by
  obtain ⟨d,hd,hz⟩ := clear_denominators hf
  have hf' : (Set.range fun n => d * a n).Finite :=
    (hf.image (d * ·)).subset (by rintro _ ⟨n, rfl⟩; exact ⟨a n, ⟨n, rfl⟩, rfl⟩)
  have he := lower_integral hA hz hf' (ha.mono fun _ hn => mul_ne_zero hd hn)
  rw [growth_scale hd] at he
  simpa only [series, Rat.cast_mul, mul_assoc, tsum_mul_left, exponent,
    LiouvilleWith.rat_mul_iff hd] using he

theorem irrational_of_one_lt {x : ℝ} (h : 1 < exponent x) : Irrational x := by
  by_contra hrat
  apply h.not_ge
  refine iSup_le fun s => iSup_le fun hs => ?_
  have hle : s ≤ 1 := le_of_not_gt fun hgt => hrat (hs.irrational hgt)
  simpa using ENNReal.ofReal_le_ofReal hle

theorem irrational_series (hA : 1 < A) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) : Irrational (series A a) :=
  irrational_of_one_lt (lt_of_lt_of_le (by norm_num : (1 : ℝ≥0∞) < 2)
    ((two_le_growth ha).trans (growth_le_exponent hA hf ha)))

theorem exponent_top (hA : 1 < A) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) (hg : growth a = ∞) :
    exponent (series A a) = ∞ :=
  top_unique (hg ▸ growth_le_exponent hA hf ha)

end

end ReciprocalFloorSeries
