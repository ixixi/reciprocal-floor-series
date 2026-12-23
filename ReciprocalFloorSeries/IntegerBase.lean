module

public import ReciprocalFloorSeries.Lower

/-! At an integer base the last denominator already clears the entire sum.
For the full sequence the product bound is therefore strictly weaker. -/

@[expose] public section

open Filter Finset
open scoped ENNReal

namespace ReciprocalFloorSeries

open Bounds

variable {b : ℕ} {a : ℕ → ℚ}

private theorem common (hb : 1 < b) (hz : ∀ i, ∃ z : ℤ, a i = z) (n : ℕ) :
    ∃ p : ℤ, truncation b a n = (p : ℝ) / (b : ℝ) ^ (3^n : ℕ) := by
  have hp : (0 : ℝ) < b := by exact_mod_cast (zero_lt_one.trans hb)
  induction n with
  | zero => exact ⟨0, by simp [truncation]⟩
  | succ n ih =>
    obtain ⟨p,hp'⟩ := ih
    obtain ⟨z,hz'⟩ := hz n
    refine ⟨p * (b : ℤ) ^ ((3:ℕ) ^ (n+1) - 3^n) + z, ?_⟩
    have hw : weight b n = ((b : ℝ) ^ (3 ^ (n+1) : ℕ))⁻¹ := by
      unfold weight
      rw [← Nat.cast_pow, Nat.floor_natCast, Nat.cast_pow]
    have he : truncation b a (n+1) = truncation b a n + (a n : ℝ) * weight b n :=
      sum_range_succ _ _
    rw [he, hp', hz', hw]
    push_cast
    rw [pow_sub₀ _ hp.ne' (Nat.pow_lt_pow_succ (by decide : 1 < 3)).le]
    field_simp

private theorem int_lower (hb : 1 < b) (hz : ∀ n, ∃ z : ℤ, a n = z)
    (hf : (Set.range a).Finite) (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    LiouvilleWith 3 (series b a) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨M,hM⟩ := (hf.image (fun q : ℚ => |(q : ℝ)|)).bddAbove
  have hc (n : ℕ) : |(a n : ℝ)| ≤ |M| + 1 :=
    (hM (Set.mem_image_of_mem (fun q : ℚ => |(q : ℝ)|) (Set.mem_range_self n))).trans
      ((le_abs_self M).trans (by linarith))
  have ht : Tendsto (fun n : ℕ => b ^ (3 ^ n : ℕ)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).comp
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (3 : ℕ)))
  refine ⟨2 * (|M|+1) * (1 - (b : ℝ)⁻¹)⁻¹ + 1, ht.frequently (Eventually.of_forall ?_).frequently⟩
  intro n
  obtain ⟨p,he⟩ := common hb hz n
  refine ⟨p, (irrational_series hb' hf ha).ne_rational p _, ?_⟩
  push_cast
  rw [← he, Real.rpow_ofNat, ← pow_mul, ← pow_succ]
  exact (error_bound hb' (by positivity) hc n).trans_lt
    (div_lt_div_of_pos_right (by linarith) (zero_lt_one.trans_le (height_one hb' n)))

theorem integer_base_lower (hb : 1 < b) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) : 3 ≤ exponent (series b a) := by
  obtain ⟨d,hd,hz⟩ := clear_denominators hf
  have hf' : (Set.range fun n => d * a n).Finite :=
    (hf.image (d * ·)).subset (by rintro _ ⟨n, rfl⟩; exact ⟨a n, ⟨n, rfl⟩, rfl⟩)
  have he := int_lower hb hz hf' (ha.mono fun _ hn => mul_ne_zero hd hn)
  simp only [series, Rat.cast_mul, mul_assoc, tsum_mul_left, LiouvilleWith.rat_mul_iff hd] at he
  rw [← ENNReal.ofReal_ofNat 3]
  exact le_iSup₂_of_le 3 he le_rfl

theorem growth_ones : growth (fun _ => 1) = 2 := by
  let u : ℕ → ℚ := fun _ => 1
  have hm (n : ℕ) : 2 * mass u n = 3^n - 1 := by
    induction n with
    | zero => simp [mass]
    | succ n ih =>
      rw [mass_succ, ite_eq_right (show u n ≠ 0 from one_ne_zero), pow_succ]
      linarith
  have ha : ∃ᶠ n in atTop, u n ≠ 0 := (Eventually.of_forall fun _ => one_ne_zero).frequently
  refine le_antisymm ?_ (two_le_growth ha)
  rw [growth, limsup_le_iff]
  intro y hy
  obtain ⟨s,hs,hs',hsy⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
  rw [← ENNReal.ofReal_ofNat 2] at hs'
  have h : 2 < s := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mp hs'
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
  filter_upwards [ht.eventually (eventually_gt_atTop (s / (s-2))), mass_eventually_pos ha]
    with n hn hp
  apply lt_of_le_of_lt (ENNReal.ofReal_le_ofReal _) hsy
  change ratio u n ≤ s
  rw [ratio, ite_eq_right (show u n ≠ 0 from one_ne_zero), div_le_iff₀ hp]
  have hh := (div_lt_iff₀ (by linarith : 0 < s-2)).mp hn
  nlinarith [congrArg (fun x : ℝ => s * x) (hm n)]

/-- Even the all-one sequence prevents extending the equality to integer bases. -/
theorem integer_base_strict (hb : 1 < b) :
    growth (fun _ => 1) < exponent (series b (fun _ => 1)) := by
  rw [growth_ones]
  exact (by norm_num : (2 : ℝ≥0∞) < 3).trans_le
    (integer_base_lower hb Set.finite_range_const (Eventually.of_forall fun _ => one_ne_zero).frequently)

end ReciprocalFloorSeries
