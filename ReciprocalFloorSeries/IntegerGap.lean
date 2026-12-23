module

public import ReciprocalFloorSeries.IntegerDirections

/-! In a bounded integer alphabet, a sufficiently isolated nonzero coefficient
gives a lower bound on the value at the reciprocal of an integer. -/

@[expose] public noncomputable section
namespace ReciprocalFloorSeries.Lacunary
open Filter Finset
open scoped Topology

variable {B : ℕ} {M : ℝ}

private theorem tail (hB : 1 < B) (hM : 0 ≤ M) (z : ℕ → ℤ) (hz : ∀ j, |(z j : ℝ)| ≤ M)
    (s : Finset ℕ) (m G : ℕ) (hs : ∀ j ∈ s, m + G ≤ j) :
    |∑ j ∈ s, (z j : ℝ) * ((B : ℝ)^m * (B : ℝ)⁻¹^j)| ≤
      M * (B : ℝ)⁻¹^G * (1 - (B : ℝ)⁻¹)⁻¹ := by
  have h : (1 : ℝ) < B := by exact_mod_cast hB
  have hb := zero_lt_one.trans h
  have h₁ := inv_lt_one_of_one_lt₀ h
  let g := fun j => j - (m+G)
  have hi : Set.InjOn g (s : Set ℕ) := by
    intro i hi j hj he
    have := hs i hi
    have := hs j hj
    unfold g at he
    omega
  have hsum : ∑ j ∈ s, (B : ℝ)⁻¹^(g j) ≤ (1 - (B : ℝ)⁻¹)⁻¹ := by
    rw [← sum_image hi (f := fun i => (B : ℝ)⁻¹ ^ i),
      ← tsum_geometric_of_lt_one (by positivity) h₁]
    exact (summable_geometric_of_lt_one (by positivity) h₁).sum_le_tsum _ (by
      intros; positivity)
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hsum (show 0 ≤ M * (B : ℝ)⁻¹^G by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  have he : (B : ℝ)^m * (B : ℝ)⁻¹^j = (B : ℝ)⁻¹^G * (B : ℝ)⁻¹^(g j) := by
    conv_lhs => arg 2; arg 2; rw [← Nat.add_sub_of_le (hs j hj)]
    rw [pow_add,pow_add,← mul_assoc,← mul_assoc,inv_pow, mul_inv_cancel₀ (by positivity),one_mul]
  rw [he,abs_mul,abs_of_nonneg (show 0 ≤ (B : ℝ)⁻¹^G * (B : ℝ)⁻¹^(g j) by positivity),
    mul_assoc]
  exact mul_le_mul_of_nonneg_right (hz j) (by positivity)

private theorem leading (hB : 1 < B) (z : ℕ → ℤ) (s : Finset ℕ) (m G : ℕ)
    (hm : m ∈ s) (hne : z m ≠ 0) (hsmall : |(z m : ℝ)| < (B : ℝ)^G)
    (hs : ∀ j ∈ s, j ≠ m → j + G ≤ m) :
    1 ≤ |∑ j ∈ s, (z j : ℝ) * ((B : ℝ)^m * (B : ℝ)⁻¹^j)| := by
  have hb : (0 : ℝ) < B := by exact_mod_cast (zero_lt_one.trans hB)
  let u (j : ℕ) := z j * (B : ℤ)^(m-j)
  have hd : (B : ℤ)^G ∣ ∑ j ∈ s.erase m, u j := by
    apply dvd_sum
    intro j hj
    obtain ⟨hn,hj'⟩ := mem_erase.mp hj
    have := hs j hj' hn
    exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
  have hne' : ∑ j ∈ s, u j ≠ 0 := by
    intro hz
    rw [← add_sum_erase _ _ hm, show u m = z m by simp [u]] at hz
    apply hne
    apply Int.eq_zero_of_abs_lt_dvd (m := (B : ℤ)^G)
    · rw [eq_neg_of_add_eq_zero_left hz]
      exact dvd_neg.mpr hd
    · exact_mod_cast hsmall
  have he : ∑ j ∈ s, (z j : ℝ) * ((B : ℝ)^m * (B : ℝ)⁻¹^j) =
      ((∑ j ∈ s, u j : ℤ) : ℝ) := by
    rw [Int.cast_sum]
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ m := by
      by_cases h : j = m
      · exact h.le
      · have := hs j hj h; omega
    simp only [u, Int.cast_mul,Int.cast_pow,Int.cast_natCast,inv_pow,pow_sub₀ _ hb.ne' hj']
  rw [he]
  exact_mod_cast Int.one_le_abs hne'

private theorem gap_estimate (hB : 1 < B) (hM : 0 ≤ M) (z : ℕ → ℤ) (hz : ∀ j, |(z j : ℝ)| ≤ M)
    (s : Finset ℕ) (m G : ℕ) (hm : m ∈ s) (hne : z m ≠ 0)
    (hgap : ∀ j ∈ s, j ≠ m → j + G ≤ m ∨ m + G ≤ j)
    (hsize : M < (B : ℝ)^G) (ht : M * (B : ℝ)⁻¹^G * (1 - (B : ℝ)⁻¹)⁻¹ < 1/2) :
    1/2 < |∑ j ∈ s, (z j : ℝ) * ((B : ℝ)^m * (B : ℝ)⁻¹^j)| := by
  have hlo := leading hB z (s.filter (· ≤ m)) m G (mem_filter.mpr ⟨hm,le_rfl⟩)
    hne ((hz m).trans_lt hsize) (by
      intro j hj hn
      obtain ⟨hj,hjm⟩ := mem_filter.mp hj
      have := hgap j hj hn
      omega)
  have hhi := tail hB hM z hz (s.filter (fun j => ¬ j ≤ m)) m G (by
    intro j hj
    obtain ⟨hj,hjm⟩ := mem_filter.mp hj
    have := hgap j hj (by omega)
    omega)
  rw [← sum_filter_add_sum_filter_not s (· ≤ m)]
  exact lt_of_lt_of_le (by linarith : _ < _ - _) (abs_sub_abs_le_abs_add _ _)

private theorem choose_gap {d : ℕ} (hd : 1 < d) (hB : 1 < B) (M : ℝ) :
    ∃ l : ℕ, M < (B : ℝ)^(d^l) ∧ M * (B : ℝ)⁻¹^(d^l) * (1 - (B : ℝ)⁻¹)⁻¹ < 1/2 := by
  have h : (1 : ℝ) < B := by exact_mod_cast hB
  have hg := tendsto_pow_atTop_atTop_of_one_lt hd
  have hb := (tendsto_pow_atTop_atTop_of_one_lt h).comp hg
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ h)).comp hg
  have ht := (hz.const_mul M).mul_const (1 - (B : ℝ)⁻¹)⁻¹
  rw [mul_zero,zero_mul] at ht
  exact ((hb.eventually (eventually_gt_atTop M)).and
    (ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2))).exists

theorem nonvanishing {d r : ℕ} {a : ℕ → Fin r → ℚ} (hB : 1 < B) (hd : 1 < d)
    (hf : (Set.range a).Finite) (ha : Family.Detects a) (p : MvPolynomial (Fin r) ℚ)
    (hp : p ≠ 0) :
    ¬Tendsto (fun n => (word d a n p).eval₂ (algebraMap ℚ ℝ) (B : ℝ)⁻¹) atTop (𝓝 0) := by
  intro ht
  obtain ⟨s,hs,hs'⟩ := finite_coeffs hd hf p
  have := hs.to_subtype
  obtain ⟨q,hq,hz⟩ := clear_denominators (Set.finite_range (fun c : s => c.val))
  choose z he using hz
  obtain ⟨M,hM⟩ := (Set.finite_range (fun x : s => |(z x : ℝ)|)).bddAbove
  let c (n j : ℕ) : s := ⟨_,hs' n j⟩
  have hc (n j : ℕ) : |(z (c n j) : ℝ)| ≤ |M| :=
    (hM (Set.mem_range_self (c n j))).trans (le_abs_self _)
  obtain ⟨w,hw,hk⟩ := max_degree hp
  obtain ⟨l,hsize,hsm⟩ := choose_gap hd hB |M|
  obtain ⟨m,hdiv,hcost,hne⟩ := target hd hf ha l p hk hw rfl
  have ht' := (ht.const_mul ((q : ℝ) * (B : ℝ)^m)).abs
  rw [mul_zero,abs_zero] at ht'
  obtain ⟨n,hn,hsmall⟩ := (hne.and
    (ht'.eventually_lt_const (by norm_num : (0 : ℝ) < 1/2))).exists
  have hnem : (z ∘ c n) m ≠ 0 := by
    have h : q * (word d a n p).coeff m ≠ 0 := mul_ne_zero hq hn
    change q * (c n m).val ≠ 0 at h
    rw [he] at h
    exact fun h' => h (by rw [Function.comp_apply] at h';simp [h'])
  have bound := gap_estimate hB (abs_nonneg M) (z ∘ c n) (hc n)
    (word d a n p).support m (d^l) (Polynomial.mem_support_iff.mpr hn) hnem (by
      intro j hj hne'
      apply Digit.isolated hd hdiv _ hne'
      rw [hcost]
      exact (word_support hd a n j p hk (Polynomial.mem_support_iff.mp hj)).1) hsize hsm
  refine (not_lt_of_gt bound) ?_
  convert hsmall using 2
  rw [Polynomial.eval₂_eq_sum,Polynomial.sum_def,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have he' : q * (word d a n p).coeff j = z (c n j) := he (c n j)
  rw [Function.comp_apply,← Rat.cast_intCast,← he', Rat.cast_mul]
  simp only [eq_ratCast]
  ring

end ReciprocalFloorSeries.Lacunary
