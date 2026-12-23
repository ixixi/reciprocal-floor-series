module

public import FloorAdelic.NullSpectrum
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-! A Hölder surjection from the minimal points of the Cantor shift
onto the unit interval. Separate blocks of free digits by a two. -/
@[expose] public section
noncomputable section
namespace FloorAdelic.Coding
open Filter Real Function MeasureTheory Measure Metric
open scoped ENNReal NNReal Topology Classical

def encode (f : ℕ → Bool) := ofDigits fun i => cond (f i) (2 : Fin 3) 0

theorem mem (f : ℕ → Bool) : encode f ∈ cantorSet :=
  ofDigits_bool_to_fin_three_mem_cantorSet f

theorem decomp (f : ℕ → Bool) : encode f =
    ((if f 0 then (2 : ℝ) else 0) + encode (fun i => f (i+1))) / 3 := by
  unfold encode
  rw [ofDigits_eq_sum_add_ofDigits _ 1]
  cases h : f 0 <;> norm_num [ofDigitsTerm,h] <;> ring

theorem step (f : ℕ → Bool) : shift3 (encode f) = encode (fun i => f (i+1)) := by
  rw [decomp f]
  cases h : f 0
  · simpa using shift3_zero (mem (fun i => f (i+1)))
  · simpa using shift3_two (mem (fun i => f (i+1)))

theorem iterate (f : ℕ → Bool) (n : ℕ) :
    shift3^[n] (encode f) = encode (fun i => f (i+n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, step]
    simp [Nat.add_assoc, Nat.add_comm 1]

theorem digit (f : ℕ → Bool) (n : ℕ) :
    (if shift3^[n] (encode f) ≤ 1/3 then (0:Fin 2) else 1) =
      cond (f n) 1 0 := by
  rw [iterate, decomp, Nat.zero_add]
  have hh := cantorSet_subset_unitInterval (mem (fun i => f (i+1+n)))
  cases hf : f n
  · simp; rw [← one_div]; linarith [hh.2]
  · simp; rw [← one_div]; linarith [hh.1]

theorem marker_lower (f : ℕ → Bool) (n : ℕ) (hf : f n = true) :
    2 / 3^(n+1) ≤ encode f := by
  induction n generalizing f with
  | zero =>
    rw [decomp, ite_eq_left hf]
    linarith [(cantorSet_subset_unitInterval (mem (fun i => f (i+1)))).1]
  | succ n ih =>
    have h := ih (fun i => f (i+1)) hf
    rw [decomp, pow_succ _ (n+1), ← div_div]
    split <;> linarith

def bits (b : ℕ) (u : ℕ → Fin 2) (n : ℕ) : Bool :=
  if n < b+1 then false else if (b+1) ∣ n then true
    else decide (u (n - n/(b+1) - (b+1)) = 1)

def pos (b i : ℕ) := b+2+i+i/b

theorem free {b : ℕ} (hb : 0 < b) (u : ℕ → Fin 2) (i : ℕ) :
    bits b u (pos b i) = decide (u i = 1) := by
  have h1 := Nat.div_mul_le_self i b
  have h2 := Nat.mod_add_div i b
  have h3 := Nat.mod_lt i hb
  have lo : (i/b+1)*(b+1) < pos b i := by unfold pos; nlinarith
  have hi : pos b i < (i/b+1+1)*(b+1) := by unfold pos; nlinarith
  have he := Nat.div_eq_of_lt_le lo.le hi
  have hnd : ¬ (b+1) ∣ pos b i := by
    intro hh
    have hv := Nat.div_mul_cancel hh
    rw [he] at hv
    exact lo.ne hv
  rw [bits, ite_eq_right (show ¬pos b i < b+1 by unfold pos; generalize i/b = m; omega), ite_eq_right hnd, he]
  rw [show pos b i - (i/b+1) - (b+1) = i by unfold pos; generalize i/b = m; omega]

theorem minimal (b : ℕ) (u : ℕ → Fin 2) :
    let t := encode (bits b u)
    0 < t ∧ t ∈ cantorSet ∧ ∀ k : ℕ, t ≤ shift3^[k] t := by
  have hmark (n : ℕ) (hn : 0 < n) (hd : (b+1) ∣ n) : bits b u n = true :=
    by simp [bits, (Nat.le_of_dvd hn hd).not_gt,hd]
  have hpos := marker_lower _ _ (hmark (b+1) (by omega) dvd_rfl)
  refine ⟨lt_of_lt_of_le (by positivity) hpos, mem _, ?_⟩
  intro k
  by_cases hk : k = 0
  · simp [hk]
  let n := ((k-1)/(b+1)+1)*(b+1)
  have hz := Nat.mod_add_div (k-1) (b+1)
  have hm := Nat.mod_lt (k-1) (by omega : 0 < b+1)
  have hn : k ≤ n := by unfold n; nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hn' : n ≤ k+b := by unfold n; rw [Nat.add_mul, one_mul]; have := Nat.div_mul_le_self (k-1) (b+1); omega
  have h := marker_lower (fun i => bits b u (i+k)) (n-k)
    (by rw [Nat.sub_add_cancel hn]; exact hmark n (by omega) (dvd_mul_left _ _))
  rw [iterate]
  refine le_trans ?_ h
  have ha := ofDigits_eq_sum_add_ofDigits
    (fun i => cond (bits b u i) (2 : Fin 3) 0) (b+1)
  rw [Finset.sum_eq_zero (fun i hi => by
    simp [ofDigitsTerm, bits, Finset.mem_range.mp hi]), zero_add] at ha
  unfold encode
  rw [ha]
  refine (mul_le_of_le_one_right (by positivity) (ofDigits_le_one _)).trans ?_
  rw [← one_div]
  norm_num only [Nat.cast_ofNat]
  exact div_le_div₀ (by norm_num) (by norm_num) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega))

def readDigit (x : ℝ) (n : ℕ) : Fin 2 := if shift3^[n] x ≤ 1/3 then 0 else 1

def readout (b : ℕ) (x : ℝ) := ofDigits fun i => readDigit x (pos b i)

theorem onto {b : ℕ} (hb : 0 < b) :
    Set.Icc 0 1 ⊆ readout b '' {t | 0 < t ∧ t ∈ cantorSet ∧ ∀ k : ℕ, t ≤ shift3^[k] t} := by
  intro z hz
  obtain ⟨u,_,rfl⟩ := ofDigits_SurjOn (by decide : 1 < 2) hz
  refine ⟨_, minimal b u, congrArg ofDigits ?_⟩
  funext i
  rw [readDigit, digit, free hb]
  generalize u i = z
  exact (by decide : ∀ z : Fin 2, (bif decide (z = 1) then 1 else 0) = z) z

theorem shift_lip : LipschitzWith 3 shift3 := by
  have ha : LipschitzWith 3 fun x : ℝ => 3*x := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp [Real.dist_eq, ← mul_sub, abs_mul]
  have hb : LipschitzWith 3 fun x : ℝ => 3*x-2 := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa [Real.dist_eq] using ha.dist_le_mul x y
  have hc : LipschitzWith 3 fun x : ℝ => 2-3*x := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_sub_left]
    exact ha.dist_le_mul x y
  have h := hb.max (ha.min hc)
  rw [max_self, max_self] at h
  exact h

theorem gap {x y : ℝ} (hx : x ∈ cantorSet) (hy : y ∈ cantorSet) (n : ℕ)
    (h : readDigit x n ≠ readDigit y n) :
    ((3:ℝ)^(n+1))⁻¹ ≤ dist x y := by
  have sides {z : ℝ} (hz : z ∈ cantorSet) (hh : ¬shift3^[n] z ≤ 1/3) :
      2/3 ≤ shift3^[n] z := by
    have hm := shift3_mem hz n
    rw [cantorSet_eq_union_halves] at hm
    rcases hm with ⟨u,hu,he⟩|⟨u,hu,he⟩
    · linarith [(cantorSet_subset_unitInterval hu).2]
    · linarith [(cantorSet_subset_unitInterval hu).1]
  have hs : 1/3 ≤ dist (shift3^[n] x) (shift3^[n] y) := by
    rw [Real.dist_eq]
    unfold readDigit at h
    split at h <;> split at h <;> try contradiction
    · rename_i _ hg
      exact le_trans (by linarith [sides hy hg]) (neg_le_abs _)
    · rename_i hg _
      exact le_trans (by linarith [sides hx hg]) (le_abs_self _)
  have h' := hs.trans ((shift_lip.iterate n).dist_le_mul x y)
  norm_num only [NNReal.coe_pow, NNReal.coe_ofNat] at h'
  rw [← one_div, div_le_iff₀ (by positivity), pow_succ]
  linarith

def rate (b : ℕ) := (log 2 / log 3) * (b/(b+1:ℝ))

theorem rate_pos {b : ℕ} (hb : 0 < b) : 0 < rate b := by
  have := log_pos (by norm_num : (1:ℝ) < 2)
  have := log_pos (by norm_num : (1:ℝ) < 3)
  unfold rate
  positivity

theorem cost {b : ℕ} (hb : 0 < b) (i : ℕ) :
    ((2:ℝ)^i)⁻¹ ≤ (3:ℝ) ^ ((b+3:ℝ)*rate b) * (((3:ℝ)^(pos b i+1))⁻¹)^rate b := by
  have h₀ : 0 < (b:ℝ) := by exact_mod_cast hb
  have h₁ : 0 < log 2 / log 3 := div_pos (log_pos (by norm_num)) (log_pos (by norm_num))
  have ht : ((i:ℝ) + ↑(i/b)) * ((b:ℝ)/(b+1)) ≤ i := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h : (↑(i/b) : ℝ) ≤ i / (b:ℝ) := Nat.cast_div_le
    nlinarith [(le_div_iff₀ h₀).mp h]
  have hpow : (3:ℝ) ^ (log 2 / log 3) = 2 :=
    Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hi : (2:ℝ)^i = 3 ^ (log 2 / log 3 * i) := by
    rw [Real.rpow_mul_natCast (by norm_num), hpow]
  rw [hi, Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_neg (by norm_num), ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold pos rate
  push_cast
  linarith [mul_le_mul_of_nonneg_left ht h₁.le]

theorem holder {b : ℕ} (hb : 0 < b) {S : Set ℝ} (hs : S ⊆ cantorSet) :
    HolderOnWith ⟨3 ^ ((b+3:ℝ)*rate b),by positivity⟩ ⟨rate b,(rate_pos hb).le⟩
      (readout b) S := by
  intro x hx y hy
  by_cases he : ∃ i, readDigit x (pos b i) ≠ readDigit y (pos b i)
  · let n := Nat.find he
    have hg := gap (hs hx) (hs hy) (pos b n) (Nat.find_spec he)
    have hd : dist (readout b x) (readout b y) ≤ ((2:ℝ)^n)⁻¹ := by
      rw [Real.dist_eq]
      exact (abs_ofDigits_sub_ofDigits_le (n := n)
        (fun _ hi => not_not.mp (Nat.find_min he hi))).trans (by norm_num)
    have hu := (hd.trans (cost hb n)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hg (rate_pos hb).le)
        (by positivity))
    rw [edist_dist,edist_dist]
    let C : ℝ≥0 := ⟨3 ^ ((b+3:ℝ)*rate b),by positivity⟩
    change _ ≤ (C:ℝ≥0∞) * ENNReal.ofReal (dist x y) ^ rate b
    rw [ENNReal.ofReal_rpow_of_nonneg dist_nonneg (rate_pos hb).le,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal hu
  · push Not at he
    have hh : readout b x = readout b y := congrArg ofDigits (funext he)
    rw [hh, edist_self]
    exact bot_le

theorem lower {b : ℕ} (hb : 0 < b) :
    ENNReal.ofReal (rate b) ≤ dimH orbitMin := by
  let r : ℝ≥0 := ⟨rate b,(rate_pos hb).le⟩
  have hr : 0 < r := rate_pos hb
  have hi : dimH (Set.Icc (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_mem_nhds (Icc_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1))]
    simp
  have h1 : orbitMin ⊆ cantorSet := fun _ h => h.2.1
  have h2 := (dimH_mono (onto hb)).trans ((holder hb h1).dimH_image_le hr)
  rw [hi] at h2
  change 1 ≤ dimH orbitMin / (r:ℝ≥0∞) at h2
  have hw := (ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hr.ne' : (r:ℝ≥0∞) ≠ 0))
    (.inl ENNReal.coe_ne_top)).mp h2
  rw [one_mul] at hw
  change ENNReal.ofReal (r:ℝ) ≤ _
  rw [ENNReal.ofReal_coe_nnreal]; exact hw

theorem dimension_lower : ENNReal.ofReal (log 2 / log 3) ≤ dimH orbitMin := by
  have ht : Tendsto rate atTop (𝓝 (log 2 / log 3)) := by
    have h := (tendsto_natCast_div_add_atTop (1:ℝ)).const_mul (log 2 / log 3)
    rw [mul_one] at h
    exact h
  exact le_of_tendsto (ENNReal.tendsto_ofReal ht)
    ((eventually_gt_atTop 0).mono fun _ hb => lower hb)

end FloorAdelic.Coding

namespace FloorAdelic
open Real MeasureTheory Measure
open scoped ENNReal NNReal

/-- The finite irrationality exponents have the full dimension of the
Cantor set although their measure in that dimension vanishes. -/
theorem finiteSpectrum_dim {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) :
    dimH (finiteSpectrum x) = ENNReal.ofReal (log 2 / log 3) := by
  apply le_antisymm
  · let d : ℝ≥0 := ⟨log 2 / log 3,
      (div_pos (log_pos (by norm_num)) (log_pos (by norm_num))).le⟩
    have hn : μH[(d:ℝ)] (finiteSpectrum x) ≠ ∞ := by
      rw [show (d:ℝ) = log 2 / log 3 from rfl, finiteSpectrum_null hx hb]
      simp
    change _ ≤ ENNReal.ofReal (d:ℝ)
    rw [ENNReal.ofReal_coe_nnreal]
    exact dimH_le_of_hausdorffMeasure_ne_top hn
  · have hf : DifferentiableOn ℝ (fun t : ℝ => 2/t) (finiteSpectrum x) :=
      (differentiableOn_const 2).div differentiableOn_id (fun _ h => h.1.ne')
    refine Coding.dimension_lower.trans ((dimH_mono ?_).trans hf.dimH_image_le)
    rw [finiteSpectrum_eq hx hb]
    exact fun t ht => ⟨2/t, ⟨t,ht,rfl⟩, div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0)⟩

end FloorAdelic
