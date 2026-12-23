module

public import FloorAdelic.Separation

/-! The support determines which of a disjoint sequence of closed
intervals contains the exponent. -/

@[expose] public section
noncomputable section
namespace FloorAdelic

open ReciprocalFloorSeries Filter Finset
open scoped ENNReal

variable {a : ℕ → ℚ} {k : ℕ}

/-- Every sufficiently late block of k consecutive positions contains
a nonzero coefficient. -/
def Covered (a : ℕ → ℚ) (k : ℕ) : Prop :=
  ∀ᶠ n in atTop, ∃ j, n ≤ j ∧ j < n + k ∧ a j ≠ 0

private theorem mass_mono (a : ℕ → ℚ) : Monotone (mass a) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [mass_succ]
  split <;> simp [show 0 ≤ (3:ℝ) ^ n by positivity]

private theorem covered_mass (hk : Covered a k) :
    ∃ C : ℝ, ∀ n : ℕ, (3:ℝ)^n ≤ (3^k-1) * mass a n + C := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hk
  have hp : 0 < k := by obtain ⟨j,hj,hj',_⟩ := hN N le_rfl; omega
  have h3 : (0:ℝ) < 3^k-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hp.ne')
  refine ⟨3^(N+k), fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n < N+k
    · exact (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hn.le).trans
        (le_add_of_nonneg_left (mul_nonneg h3.le (mass_nonneg a n)))
    obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ n by omega)
    obtain ⟨j,hm,hj,ha⟩ := hN m (by omega)
    have hl := mass_mono a (show j+1 ≤ m+k by omega)
    rw [mass_succ, ite_eq_right ha] at hl
    have hb := (add_le_add (mass_mono a hm)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hm)).trans hl
    have hi := ih m (by omega)
    rw [pow_add]
    linarith only [hi, mul_le_mul_of_nonneg_left hb h3.le]

theorem growth_le_of_covered (hk : Covered a k) :
    growth a ≤ ENNReal.ofReal (3^k - 1) := by
  have hp : 0 < k := by obtain ⟨_,j,hj,hj',_⟩ := Filter.Eventually.exists hk; omega
  have h3 : (0:ℝ) < 3^k-1 := sub_pos.mpr (one_lt_pow₀ (by norm_num) hp.ne')
  obtain ⟨C,hC⟩ := covered_mass hk
  rw [growth,limsup_le_iff]
  intro y hy
  obtain ⟨s,_,hs,hsy⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
  have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h3.le).mp hs
  have hs0 := h3.trans h
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3)
  filter_upwards [ht.eventually (eventually_gt_atTop (s*C / (s-(3^k-1))))] with n hn
  have hg := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  have hb : (3:ℝ)^n < s * mass a n := by
    apply lt_of_mul_lt_mul_left _ h3.le
    linarith only [mul_le_mul_of_nonneg_left (hC n) hs0.le,hg]
  have hm : 0 < mass a n := pos_of_mul_pos_right (lt_trans (by positivity) hb) hs0.le
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hsy
  rw [ratio]
  split
  · exact hs0.le
  · exact (div_lt_iff₀ hm).mpr hb |>.le

theorem growth_ge_of_not_covered (ha : ∃ᶠ n in atTop, a n ≠ 0) (hk : ¬ Covered a k) :
    ENNReal.ofReal (2 * 3^k) ≤ growth a := by
  classical
  rw [growth, le_limsup_iff]
  intro y hy
  rw [frequently_atTop]
  intro N
  have hg : ∃ᶠ n in atTop, ¬∃ j, n ≤ j ∧ j < n + k ∧ a j ≠ 0 := by
    simpa [frequently_atTop, Covered, eventually_atTop] using hk
  obtain ⟨n,hn,hN,hp⟩ := (hg.and_eventually
    ((eventually_ge_atTop N).and (mass_eventually_pos ha))).exists
  have hex : ∃ m, n ≤ m ∧ a m ≠ 0 := frequently_atTop.mp ha n
  let m := Nat.find hex
  have hm : n ≤ m ∧ a m ≠ 0 := Nat.find_spec hex
  have hmk : n + k ≤ m := le_of_not_gt (fun h => hn ⟨m,hm.1,h,hm.2⟩)
  have hmass : mass a m = mass a n := by
    symm
    apply sum_subset (range_mono hm.1)
    intro j hj hj'
    have hz : a j = 0 := by
      by_contra hj0
      exact Nat.find_min hex (mem_range.mp hj) ⟨le_of_not_gt (mt mem_range.mpr hj'),hj0⟩
    simp [hz]
  refine ⟨m,hN.trans hm.1,hy.trans_le (ENNReal.ofReal_le_ofReal ?_)⟩
  rw [ratio,ite_eq_right hm.2,hmass,le_div_iff₀ hp]
  apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hmk)
  rw [pow_add]
  linarith only [mul_le_mul_of_nonneg_right (mass_bound a n).le (by positivity : 0 ≤ (3:ℝ)^k)]

theorem growth_finite_iff (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    growth a ≠ ∞ ↔ ∃ k, Covered a k := by
  constructor
  · intro h
    obtain ⟨k,hk⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)
      |>.eventually (eventually_gt_atTop (growth a).toReal)).exists
    refine ⟨k,by_contradiction fun hn => ?_⟩
    have he := ENNReal.toReal_mono h (growth_ge_of_not_covered ha hn)
    rw [ENNReal.toReal_ofReal (by positivity)] at he
    linarith [ENNReal.toReal_nonneg (a := growth a)]
  · rintro ⟨k,hk⟩
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (growth_le_of_covered hk)

/-- At the least eventual covering length k+1, the exponent lies in
[2 * 3^k, 3^(k+1)-1]. In particular, no exponent lies between 2 and 6. -/
theorem exponent_band {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1)
    (hf : (Set.range a).Finite) (ha : ∃ᶠ n in atTop, a n ≠ 0)
    (hfin : exponent (series x a) ≠ ∞) :
    ∃ k : ℕ, Covered a (k+1) ∧ ¬Covered a k ∧
      ENNReal.ofReal (2 * 3^k) ≤ exponent (series x a) ∧
      exponent (series x a) ≤ ENNReal.ofReal (3^(k+1) - 1) := by
  classical
  rw [exponent_eq hx hb hf ha, ← growth_eq_subsequence ha] at hfin ⊢
  have he := (growth_finite_iff ha).mp hfin
  have hc := Nat.find_spec he
  have hp : 0 < Nat.find he := by
    obtain ⟨_,j,hj,hj',_⟩ := Filter.Eventually.exists hc
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le' hp
  have hn := Nat.find_min he (show k < Nat.find he by omega)
  rw [hk] at hc
  exact ⟨k,hc,hn,growth_ge_of_not_covered ha hn,growth_le_of_covered hc⟩


private theorem mass_spacing (ha : ∀ i j, a i ≠ 0 → a j ≠ 0 → i < j → i+k ≤ j)
    (n : ℕ) (hn : a n ≠ 0) : ((3:ℝ)^k-1) * mass a n < 3^n := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let S := (range n).filter fun i ↦ a i ≠ 0
    by_cases hs : S.Nonempty
    · let i := S.max' hs
      obtain ⟨hi,hne⟩ := mem_filter.mp (S.max'_mem hs)
      have hil := mem_range.mp hi
      have he : mass a n = mass a (i+1) := by
        symm
        apply sum_subset (range_mono hil)
        intro j hj hj'
        have hz : a j = 0 := by
          by_contra hj0
          exact hj' (mem_range.mpr (Nat.lt_succ_of_le (le_max' S j (mem_filter.mpr ⟨hj,hj0⟩))))
        simp [hz]
      rw [he,mass_succ,ite_eq_right hne]
      apply lt_of_lt_of_le _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (ha i n hne hn hil))
      rw [pow_add]
      linarith only [ih i hil hne]
    · have he : mass a n = 0 := by
        apply sum_eq_zero
        intro i hi
        have hz : a i = 0 := by
          by_contra hi'
          exact hs ⟨i,mem_filter.mpr ⟨hi,hi'⟩⟩
        simp [hz]
      rw [he,mul_zero]
      positivity

theorem growth_residue {r : ℕ} (hr : r < k) (hs : ∀ n, a n ≠ 0 ↔ n % k = r) :
    growth a = ENNReal.ofReal (3^k - 1) := by
  have hk : 0 < k := by omega
  have h (n : ℕ) : ∃ j, n ≤ j ∧ j < n + k ∧ a j ≠ 0 := by
    have he := Nat.mod_add_div n k
    have hlt := Nat.mod_lt n hk
    by_cases hl : n % k ≤ r
    · refine ⟨k*(n/k)+r, by omega, by omega, (hs _).mpr ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    · refine ⟨k*(n/k+1)+r, by rw [Nat.mul_add,Nat.mul_one]; omega,
        by rw [Nat.mul_add,Nat.mul_one]; omega, (hs _).mpr ?_⟩
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hf : ∃ᶠ n in atTop, a n ≠ 0 := by
    rw [frequently_atTop]
    intro n
    obtain ⟨j,hj,_,hne⟩ := h n
    exact ⟨j,hj,hne⟩
  refine le_antisymm (growth_le_of_covered (Eventually.of_forall h)) ?_
  rw [growth,le_limsup_iff]
  intro y hy
  refine (hf.and_eventually (mass_eventually_pos hf)).mono fun n hn ↦ hy.trans_le ?_
  apply ENNReal.ofReal_le_ofReal
  rw [ratio,ite_eq_right hn.1,le_div_iff₀ hn.2]
  refine (mass_spacing (k := k) ?_ n hn.1).le
  intro i j hi hj hij
  exact Nat.ModEq.add_le_of_lt (((hs i).mp hi).trans ((hs j).mp hj).symm : i ≡ j [MOD k]) hij


/-- Every fixed-length late window has at most k omissions. The starting
point after which this holds can depend on the length. -/
def ThinZeros (a : ℕ → ℚ) (k : ℕ) : Prop :=
  ∀ L : ℕ, ∀ᶠ n in atTop, ((Ico n (n+L)).filter fun j ↦ a j = 0).card ≤ k

private theorem thin_mass (n L : ℕ)
    (h : ((Ico n (n+L)).filter fun j ↦ a j = 0).card ≤ k) :
    (3:ℝ)^(n+L) ≤ 3^k * (2 * mass a (n+L) + 3^n) := by
  induction L generalizing k with
  | zero =>
    rw [Nat.add_zero]
    exact le_trans (le_add_of_nonneg_left (by have := mass_nonneg a n; positivity : (0:ℝ) ≤ 2 * mass a n))
      (le_mul_of_one_le_left (by have := mass_nonneg a n; positivity)
        (one_le_pow₀ (by norm_num)))
  | succ L ih =>
    rw [← Nat.add_assoc, Nat.Ico_succ_right_eq_insert_Ico (Nat.le_add_right _ _),
      Finset.filter_insert] at h
    rw [← Nat.add_assoc, pow_succ, mass_succ]
    by_cases hz : a (n+L) = 0
    · rw [ite_eq_left hz,card_insert_of_notMem (by simp)] at h
      rw [ite_eq_left hz,add_zero]
      cases k with
      | zero => omega
      | succ k =>
        rw [pow_succ]
        linarith only [ih (k := k) (by omega)]
    · rw [ite_eq_right hz] at h
      rw [ite_eq_right hz]
      linarith only [ih h,mul_le_mul_of_nonneg_right
        (show (1:ℝ) ≤ 3^k from one_le_pow₀ (by norm_num))
        (show (0:ℝ) ≤ 3^(n+L) by positivity)]

theorem growth_sparse_blocks (ha : ∃ᶠ n in atTop, a n ≠ 0) (h0 : ¬Covered a k)
    (ht : ThinZeros a k) : growth a = ENNReal.ofReal (2 * 3^k) := by
  refine le_antisymm ?_ (growth_ge_of_not_covered ha h0)
  rw [growth,limsup_le_iff]
  intro y hy
  obtain ⟨s,_,hs,hsy⟩ := ENNReal.lt_iff_exists_real_btwn.mp hy
  have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hs
  have hs0 : 0 < s := lt_trans (by positivity) h
  obtain ⟨L,hL⟩ := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)
    |>.eventually (eventually_gt_atTop (s * 3^k / (s-2*3^k)))).exists
  have hL' := (div_lt_iff₀ (sub_pos.mpr h)).mp hL
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht L)
  filter_upwards [eventually_ge_atTop (N+L),mass_eventually_pos ha] with m hm hp
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le' (show L ≤ m by omega)
  have hb := thin_mass n L (hN n (by omega))
  refine lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ?_) hsy
  rw [ratio]
  split
  · exact hs0.le
  rw [div_le_iff₀ hp]
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2*3^k)
  rw [pow_add] at hb ⊢
  linarith only [mul_le_mul_of_nonneg_left hb hs0.le,
    mul_le_mul_of_nonneg_left hL'.le (by positivity : (0:ℝ) ≤ 3^n)]

end FloorAdelic
