module

public import FloorAdelic.BandCoding

/-! Dimension of a single exponent band. The probability vector r, ..., r^(k+1)
partitions the unit interval. Reading these addresses from the marked words
gives a Hölder surjection whose exponents tend to the similarity dimension. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Bands

open Function Real Filter MeasureTheory Measure Metric
open scoped Classical NNReal ENNReal Topology

variable {k b : ℕ} {r : ℝ}

def cut (r : ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, r^(i+1)

theorem normal.partition (hr : normal k r) (x : Set.Icc (0:ℝ) 1) :
    ∃ i : Fin (k+1), ∃ y : Set.Icc (0:ℝ) 1, x.val = cut r i + r^(i.val+1)*y.val := by
  have aux (n : ℕ) (hn : x.val ≤ cut r (n+1)) :
      ∃ i ≤ n, cut r i ≤ x.val ∧ x.val ≤ cut r (i+1) := by
    induction n with
    | zero => exact ⟨0,le_rfl,by simpa [cut] using x.property.1,hn⟩
    | succ n ih =>
      rcases le_total x.val (cut r (n+1)) with h|h
      · obtain ⟨i,hi,hl,hu⟩ := ih h
        exact ⟨i,by omega,hl,hu⟩
      · exact ⟨_,le_rfl,h,hn⟩
  have he : cut r (k+1) = 1 := by
    rw [cut,← Fin.sum_univ_eq_sum_range]
    exact hr.2.2
  obtain ⟨i,hi,hl,hu⟩ := aux k (he.symm ▸ x.property.2)
  have hp := pow_pos hr.1 (i+1)
  rw [show cut r (i+1) = cut r i + r^(i+1) by simp [cut,Finset.sum_range_succ]] at hu
  refine ⟨⟨i,by omega⟩,⟨(x.val-cut r i)/r^(i+1), div_nonneg (sub_nonneg.mpr hl) hp.le,
    (div_le_one hp).mpr (by linarith)⟩,?_⟩
  dsimp
  rw [mul_div_cancel₀ _ hp.ne']
  ring

/-- An address under the interval partition with the similarity weights. -/
structure Address (r : ℝ) (u : Code k) (Z : ℕ → ℝ) : Prop where
  mem : ∀ i, Z i ∈ Set.Icc (0:ℝ) 1
  next : ∀ i, Z i = cut r (u i) + r^((u i).val+1)*Z (i+1)

theorem normal.address (hr : normal k r) (x : Set.Icc (0:ℝ) 1) :
    ∃ u : Code k, ∃ Z, Z 0 = x.val ∧ Address r u Z := by
  choose i y hy using hr.partition
  refine ⟨fun n => i (y^[n] x),fun n => (y^[n] x).val,rfl,fun n => (y^[n] x).property,?_⟩
  intro n
  rw [iterate_succ_apply']
  exact hy _

variable {u v : Code k} {Z T : ℕ → ℝ}

theorem Address.dist_le (hz : Address r u Z) (ht : Address r v T) (hr : normal k r)
    (n : ℕ) (h : ∀ i < n, u i = v i) : dist (Z 0) (T 0) ≤ r^digits u n := by
  have he : dist (Z 0) (T 0) = r^digits u n * dist (Z n) (T n) := by
    induction n with
    | zero => simp [digits]
    | succ n ih =>
      have hs : dist (Z n) (T n) = r^((u n).val+1) * dist (Z (n+1)) (T (n+1)) := by
        rw [hz.next n,ht.next n,← h n (by omega),Real.dist_eq,Real.dist_eq,
          add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos (pow_pos hr.1 ((u n).val+1))]
      rw [ih (fun i hi => h i (by omega)), hs, digits,digits,Finset.sum_range_succ,pow_add _ _ ((u n).val+1),
        mul_assoc]
  rw [he]
  apply mul_le_of_le_one_right (pow_nonneg hr.1.le _)
  rw [Real.dist_eq]
  exact abs_le.mpr ⟨by linarith [(hz.mem n).1,(ht.mem n).2],
    by linarith [(hz.mem n).2,(ht.mem n).1]⟩

def exponentAt (r : ℝ) (b : ℕ) : ℝ := rate r * (b/(b+1:ℝ))

theorem exp_pos (hr : normal k r) (hb : 0 < b) : 0 < exponentAt r b := by
  have := hr.pos
  unfold exponentAt
  positivity

def scaleAt (k b : ℕ) (r : ℝ) : ℝ :=
  (3:ℝ) ^ (((base k b : ℝ) + (k+1)) * exponentAt r b)

theorem cost (hr : normal k r) (hb : 0 < b) (u : Code k) (i : ℕ) :
    r^digits u i ≤ scaleAt k b r * (((3:ℝ)^(base k b + digits u i + i/b + (k+1)))⁻¹)^exponentAt r b := by
  have h₀ : 0 < (b:ℝ) := by exact_mod_cast hb
  have ht : ((digits u i:ℝ) + ↑(i/b)) * ((b:ℝ)/(b+1)) ≤ digits u i := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    have h : (↑(i/b) : ℝ) ≤ i / (b:ℝ) := Nat.cast_div_le
    have hi : (i:ℝ) ≤ digits u i := by exact_mod_cast digits_ge u i
    linarith [(le_div_iff₀ h₀).mp h]
  have hi : r^digits u i = (3:ℝ) ^ (-(rate r * digits u i)) := by
    rw [Real.rpow_neg (by norm_num),Real.rpow_mul_natCast (by norm_num),hr.scale,
      one_div,inv_pow,inv_inv]
  rw [hi,scaleAt,Real.inv_rpow (by positivity), ← Real.rpow_natCast_mul (by norm_num),
    ← Real.rpow_neg (by norm_num), ← Real.rpow_add (by norm_num)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  unfold exponentAt
  push_cast
  linarith [mul_le_mul_of_nonneg_left ht hr.pos.le]

theorem control (hr : normal k r) (hb : 0 < b) {X Y : ℕ → ℝ}
    (hx : Tracks (wrap b u) X) (hy : Tracks (wrap b v) Y)
    (hz : Address r u Z) (ht : Address r v T) :
    dist (Z 0) (T 0) ≤ scaleAt k b r * dist (X 0) (Y 0)^exponentAt r b := by
  by_cases hd : ∃ i, u i ≠ v i
  · let n := Nat.find hd
    have h : ∀ i < n, u i = v i := fun i hi => not_not.mp (Nat.find_min hd hi)
    have hg := hx.separated hb hy n h (Nat.find_spec hd)
    exact ((hz.dist_le ht hr n h).trans (cost hr hb u n)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hg (exp_pos hr hb).le)
        (by unfold scaleAt; positivity))
  · push Not at hd
    have hs : dist (Z 0) (T 0) ≤ 0 := by
      apply ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one hr.1.le hr.2.1)
      intro n
      exact (hz.dist_le ht hr n (fun i _ => hd i)).trans
        (pow_le_pow_of_le_one hr.1.le hr.2.1.le (digits_ge u n))
    exact hs.trans (by unfold scaleAt; positivity)

theorem lower (hk : 0 < k) (hr : normal k r) (hb : 0 < b) :
    ENNReal.ofReal (exponentAt r b) ≤ dimH (shiftBand k) := by
  choose u Z hz ha using hr.address
  choose X hx using fun x => tracks_exists (wrap b (u x))
  let f : Set.Icc (0:ℝ) 1 → ℝ := fun x => X x 0
  have hc (x y : Set.Icc (0:ℝ) 1) :
      dist x.val y.val ≤ scaleAt k b r * dist (f x) (f y)^exponentAt r b := by
    simpa only [hz x,hz y] using control hr hb (hx x) (hx y) (ha x) (ha y)
  have hinj : Injective f := by
    intro x y he
    have hh := hc x y
    rw [he,dist_self,Real.zero_rpow (exp_pos hr hb).ne',mul_zero] at hh
    exact Subtype.ext (dist_le_zero.mp hh)
  let : Nonempty (Set.Icc (0:ℝ) 1) := ⟨⟨0,by simp⟩⟩
  let g : ℝ → ℝ := fun t => (invFun f t).val
  have hgf (x : Set.Icc (0:ℝ) 1) : g (f x) = x.val := congrArg Subtype.val (leftInverse_invFun hinj x)
  let d : ℝ≥0 := ⟨_,(exp_pos hr hb).le⟩
  let C : ℝ≥0 := ⟨scaleAt k b r,by unfold scaleAt; positivity⟩
  have hd : 0 < d := exp_pos hr hb
  have hh : HolderOnWith C d g (Set.range f) := by
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [hgf,hgf,edist_dist,edist_dist,ENNReal.ofReal_rpow_of_nonneg dist_nonneg d.coe_nonneg,
      ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg]
    exact ENNReal.ofReal_le_ofReal (hc x y)
  have hi : dimH (Set.Icc (0:ℝ) 1) = 1 := by
    rw [Real.dimH_of_mem_nhds (Icc_mem_nhds (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1:ℝ)/2 < 1))]
    simp
  have hs : Set.Icc (0:ℝ) 1 ⊆ g '' Set.range f := fun x h =>
    ⟨f ⟨x,h⟩,Set.mem_range_self _,hgf ⟨x,h⟩⟩
  have ht : Set.range f ⊆ shiftBand k := by
    rintro _ ⟨x,rfl⟩
    exact (hx x).in_band hk
  have h2 := (dimH_mono hs).trans (hh.dimH_image_le hd)
  rw [hi] at h2
  have hw := (ENNReal.le_div_iff_mul_le (.inl (by exact_mod_cast hd.ne' : (d:ℝ≥0∞) ≠ 0))
    (.inl ENNReal.coe_ne_top)).mp h2
  rw [one_mul] at hw
  change ENNReal.ofReal (d:ℝ) ≤ _
  rw [ENNReal.ofReal_coe_nnreal]
  exact hw.trans (dimH_mono ht)

theorem dimension (hk : 0 < k) (hr : normal k r) :
    dimH (shiftBand k) = ENNReal.ofReal (rate r) := by
  refine le_antisymm (upper hr) ?_
  have ht : Tendsto (exponentAt r) atTop (𝓝 (rate r)) := by
    have h := (tendsto_natCast_div_add_atTop (1:ℝ)).const_mul (rate r)
    rw [mul_one] at h
    exact h
  exact le_of_tendsto (ENNReal.tendsto_ofReal ht)
    ((eventually_gt_atTop 0).mono fun _ hb => lower hk hr hb)

end FloorAdelic.Bands

namespace FloorAdelic

open Real MeasureTheory Measure Bands

variable {x : ℚ} {k : ℕ}

/-- Unique solution of the renewal equation in (1,∞). -/
theorem band_root (hk : 0 < k) :
    ∃! L : ℝ, 1 < L ∧ (∑ i : Fin (k+1), (1/L)^(i.val+1)) = 1 := by
  obtain ⟨r,hr⟩ := exists_normal hk
  refine ⟨1/r,⟨(one_lt_div hr.1).mpr hr.2.1,by rw [one_div,one_div,inv_inv]; exact hr.2.2⟩,?_⟩
  rintro L ⟨hl,he⟩
  have hh : normal k (1/L) := ⟨by positivity,(div_lt_one (by linarith : 0 < L)).mpr hl,he⟩
  rw [hr.unique hh,one_div,one_div,inv_inv]

/-- The degenerate first band consists just of the exponent 2. -/
theorem spectrumBand_zero (hx : 1 < x) (hb : x.den ≠ 1) :
    spectrumBand x 0 = {2} := by
  have hs : shift3 1 = 1 := by norm_num [shift3]
  have h₁ : (1:ℝ) ∈ cantorSet := by
    apply Set.mem_iInter.mpr
    intro n
    induction n with
    | zero => simp
    | succ n ih => exact Or.inr ⟨_,ih,by norm_num⟩
  have ht : (1:ℝ) ∈ orbitMin :=
    ⟨by norm_num,h₁,fun i => (Function.iterate_fixed hs i).ge⟩
  have h₂ : (2:ℝ) ∈ finiteSpectrum x := by
    rw [finiteSpectrum_eq hx hb]
    exact ⟨_,ht,by norm_num⟩
  ext y
  constructor
  · rintro ⟨_,h₁,h₂⟩
    norm_num at h₁ h₂
    exact Set.mem_singleton_iff.mpr (by linarith)
  · rintro rfl
    exact ⟨h₂, by norm_num, by norm_num⟩

/-- Exact Hausdorff dimension of each nontrivial band. -/
theorem spectrumBand_dim (hx : 1 < x) (hb : x.den ≠ 1) (hk : 0 < k) {L : ℝ}
    (hl : 1 < L) (he : (∑ i : Fin (k+1), (1/L)^(i.val+1)) = 1) :
    dimH (spectrumBand x k) = ENNReal.ofReal (log L / log 3) := by
  have hr : normal k (1/L) := ⟨by positivity,(div_lt_one (by linarith : 0 < L)).mpr hl,he⟩
  rw [spectrumBand_dim_eq hx hb,Bands.dimension hk hr,Bands.rate,one_div,one_div,inv_inv]

theorem spectrumBand_dim_one (hx : 1 < x) (hb : x.den ≠ 1) :
    dimH (spectrumBand x 1) = ENNReal.ofReal (log ((1 + √5)/2) / log 3) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hp : 1 < (1 + √5)/2 := by nlinarith [Real.sqrt_nonneg 5]
  refine spectrumBand_dim hx hb (by decide) hp ?_
  rw [Fin.sum_univ_two]
  norm_num
  field_simp
  nlinarith

end FloorAdelic
