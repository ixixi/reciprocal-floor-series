module

public import FloorAdelic.NullSpectrum

/-! All gaps of the set of minimal ternary orbits. For a point outside
the set, the first return below its starting value finds both endpoints. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Gaps
open Function

/-- The two inverse branches on the Cantor set, extended through the middle
third by the right branch. A point in that third then has negative image. -/
def step (x : ℝ) := if x ≤ 1/3 then 3*x else 3*x-2

theorem step_le {x : ℝ} (h : x ≤ 1) : step x ≤ 1 := by
  unfold step
  split <;> linarith

theorem upper {x : ℝ} (h : x ≤ 1) (n : ℕ) : step^[n] x ≤ 1 := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact step_le ih

theorem step_cantor {x : ℝ} (h : x ∈ cantorSet) : step x = shift3 x := by
  rw [cantorSet_eq_union_halves] at h
  rcases h with ⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
  · rw [step,shift3_zero hx,ite_eq_left (by linarith [(cantorSet_subset_unitInterval hx).2])]
    ring
  · rw [step,shift3_two hx,ite_eq_right (by linarith [(cantorSet_subset_unitInterval hx).1])]
    ring

theorem same_orbit {x : ℝ} (h : x ∈ cantorSet) (n : ℕ) : step^[n] x = shift3^[n] x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',iterate_succ_apply',ih,step_cantor (shift3_mem h _)]

private theorem stays {x : ℝ} (h : ∀ i : ℕ, step^[i] x ∈ Set.Icc (0:ℝ) 1) (n : ℕ) :
    x ∈ preCantorSet n := by
  induction n generalizing x with
  | zero => exact h 0
  | succ n ih =>
    have hh := ih (x := step x) (fun i => h (i+1))
    rw [preCantorSet_succ]
    unfold step at hh
    split at hh
    · exact Or.inl ⟨_,hh,by ring⟩
    · exact Or.inr ⟨_,hh,by ring⟩

theorem mem_iff {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) :
    x ∈ orbitMin ↔ ∀ n : ℕ, x ≤ step^[n] x := by
  constructor
  · exact fun h n => (same_orbit h.2.1 n).symm ▸ h.2.2 n
  · intro h
    have hc : x ∈ cantorSet := Set.mem_iInter.mpr
      (stays (fun i => ⟨hx.le.trans (h i),upper hu i⟩))
    exact ⟨hx,hc,fun i => by rw [← same_orbit hc]; exact h i⟩

/-- A strict order reversal requires a difference of at least one digit. -/
private theorem spread {x y : ℝ} (n : ℕ) :
    ∃ z : ℤ, (3:ℝ)^n * (y - x) = step^[n] y - step^[n] x + 2*z := by
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    rw [iterate_succ_apply',iterate_succ_apply',pow_succ]
    rw [step,step]
    split <;> split
    · exact ⟨3*z,by push_cast; linear_combination 3*hz⟩
    · exact ⟨3*z-1,by push_cast; linear_combination 3*hz⟩
    · exact ⟨3*z+1,by push_cast; linear_combination 3*hz⟩
    · exact ⟨3*z,by push_cast; linear_combination 3*hz⟩

private theorem distance_one (x : ℝ) (n : ℕ) :
    1 - step^[n] x ≤ (3:ℝ)^n * (1-x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply',pow_succ]
    rw [step]
    split <;> linarith

/-- The first return time is the length of the primitive prefix
that defines a gap. -/
structure Drop (x : ℝ) (n : ℕ) : Prop where
  pos : 0 < x
  unit : x ≤ 1
  before : ∀ j < n, x ≤ step^[j] x
  after : step^[n] x < x

variable {x : ℝ} {n : ℕ}

theorem Drop.length (h : Drop x n) : 0 < n := by
  by_contra! hn
  have hh := h.after
  simp [show n = 0 by omega] at hh

theorem Drop.last (h : Drop x n) : -1 < step^[n] x := by
  have hn := h.length
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_apply']
  have hh := h.pos.trans_le (h.before m (by omega))
  rw [step]
  split <;> linarith

def lower (x : ℝ) (n : ℕ) := x - (1+step^[n] x)/3^n
def upperEnd (x : ℝ) (n : ℕ) := x + (x-step^[n] x)/(3^n-1)

theorem Drop.left (h : Drop x n) : lower x n < x :=
  sub_lt_self _ (div_pos (by linarith [h.last]) (by positivity))

theorem Drop.right (h : Drop x n) : x < upperEnd x n :=
  lt_add_of_pos_right _ (div_pos (by linarith [h.after])
    (sub_pos.mpr (one_lt_pow₀ (by norm_num) h.length.ne')))

theorem Drop.bound (h : Drop x n) : upperEnd x n ≤ 1 := by
  have hp := sub_pos.mpr (one_lt_pow₀ (by norm_num : (1:ℝ) < 3) h.length.ne')
  unfold upperEnd
  rw [← le_sub_iff_add_le',div_le_iff₀ hp]
  linarith [distance_one x n]

/-- A strictly positive integer numerator, even when the return is
from a point of the middle third. -/
theorem Drop.numerator (h : Drop x n) :
    ∃ m : ℕ, 1 ≤ m ∧ (3:ℝ)^n * x - step^[n] x = 2*m := by
  obtain ⟨z,hz⟩ := spread (x := 0) (y := x) n
  have hz0 : step^[n] 0 = 0 := Function.iterate_fixed (by norm_num [step] : step 0 = 0) n
  rw [hz0,sub_zero,sub_zero] at hz
  have hp : (0:ℝ) < z := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=n)) h.pos.le
    linarith [h.after]
  have hp' : 0 < z := by exact_mod_cast hp
  refine ⟨z.toNat,by omega,?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg hp'.le]
  linarith

theorem Drop.positive (h : Drop x n) : 0 < lower x n := by
  obtain ⟨m,hm,he⟩ := h.numerator
  rw [lower,sub_pos,div_lt_iff₀ (by positivity)]
  linarith [show (1:ℝ) ≤ m by exact_mod_cast hm]

/-- Affine continuation of the first j branches used at x. -/
def follow (x y : ℝ) (j : ℕ) := step^[j] x + (3:ℝ)^j * (y-x)

theorem follow_mono (x : ℝ) (j : ℕ) : StrictMono (fun y => follow x y j) := by
  intro y z hy
  dsimp only [follow]
  gcongr

theorem follow_succ (x y : ℝ) (j : ℕ) :
    follow x y (j+1) = if step^[j] x ≤ 1/3 then 3*follow x y j else 3*follow x y j-2 := by
  unfold follow
  rw [iterate_succ_apply',pow_succ,step]
  split <;> ring

theorem lower_eq (x : ℝ) (n : ℕ) : follow x (lower x n) n = -1 := by
  unfold follow lower
  field_simp
  ring

theorem upper_eq (h : Drop x n) : follow x (upperEnd x n) n = upperEnd x n := by
  have hp := sub_pos.mpr (one_lt_pow₀ (by norm_num : (1:ℝ) < 3) h.length.ne')
  unfold follow upperEnd
  field_simp
  ring

private theorem factor {j : ℕ} (hj : j ≤ n) (y : ℝ) :
    (3:ℝ)^(n-j) * ((3:ℝ)^j * (y-x)) = (3:ℝ)^n * (y-x) := by
  rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hj]

theorem Drop.floor (h : Drop x n) {j : ℕ} (hj : 0 < j) (hjn : j < n) :
    x ≤ follow x (lower x n) j := by
  have hj' : n-j < n := by omega
  obtain ⟨m,hm⟩ := spread (x := x) (y := step^[j] x) (n-j)
  rw [← iterate_add_apply,Nat.sub_add_cancel hjn.le] at hm
  have hm0 : (0:ℝ) < m := by
    have hs := mul_nonneg (show (0:ℝ) ≤ 3^(n-j) by positivity)
      (sub_nonneg.mpr (h.before j hjn))
    linarith [h.after,h.before (n-j) hj']
  have hm0' : (0:ℤ) < m := by exact_mod_cast hm0
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from by omega)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3^(n-j) by positivity)
  have hv := lower_eq x n
  unfold follow at hv ⊢
  linarith [factor (x:=x) hjn.le (lower x n), upper h.unit (n-j)]

theorem Drop.ceiling (h : Drop x n) {j : ℕ} (hj : j ≤ n) :
    follow x (upperEnd x n) j ≤ 1 := by
  have hh := distance_one (step^[j] x) (n-j)
  rw [← iterate_add_apply,Nat.sub_add_cancel hj] at hh
  have hv := (upper_eq h).le.trans h.bound
  unfold follow at hv ⊢
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 3^(n-j) by positivity)
  linarith [factor (x:=x) hj (upperEnd x n)]

theorem Drop.initial (h : Drop x n) {y : ℝ} (hl : lower x n ≤ y) (hu : y ≤ upperEnd x n)
    {j : ℕ} (hj : j < n) : step^[j] y = follow x y j := by
  induction j with
  | zero => simp [follow]
  | succ j ih =>
    have hv : 0 < follow x y (j+1) :=
      (h.pos.trans_le (h.floor (by omega) hj)).trans_le ((follow_mono x _).monotone hl)
    have hw := ((follow_mono x (j+1)).monotone hu).trans (h.ceiling hj.le)
    rw [iterate_succ_apply',ih (by omega),step,follow_succ]
    rw [follow_succ] at hv hw
    split_ifs at * <;> linarith

theorem Drop.final (h : Drop x n) {y : ℝ} (hl : lower x n < y) (hu : y ≤ upperEnd x n) :
    step^[n] y = follow x y n := by
  have hn := h.length
  have hv : -1 < follow x y n := (lower_eq x n).symm.trans_lt (follow_mono x n hl)
  have hw := ((follow_mono x n).monotone hu).trans (h.ceiling le_rfl)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [iterate_succ_apply',h.initial hl.le hu (by omega),step,follow_succ]
  rw [follow_succ] at hv hw
  split_ifs at * <;> linarith

theorem Drop.final_left (h : Drop x n) : step^[n] (lower x n) = 1 := by
  have hn := h.length
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hv := lower_eq x (j+1)
  rw [follow_succ] at hv
  have hh : ¬step^[j] x ≤ 1/3 := by
    intro hj
    have hh := h.after
    rw [iterate_succ_apply',step,ite_eq_left hj] at hh
    linarith [h.before j (by omega),h.pos]
  rw [ite_eq_right hh] at hv
  rw [iterate_succ_apply',h.initial le_rfl (h.left.trans h.right).le (by omega),
    step,ite_eq_left (by linarith)]
  linarith

theorem Drop.min_left (h : Drop x n) : lower x n ∈ orbitMin := by
  apply (mem_iff h.positive (h.left.le.trans h.unit)).mpr
  intro j
  rcases lt_or_ge j n with hj|hj
  · rcases j.eq_zero_or_pos with rfl|hpos
    · exact le_rfl
    rw [h.initial le_rfl (h.left.trans h.right).le hj]
    exact h.left.le.trans (h.floor hpos hj)
  · rw [← Nat.sub_add_cancel hj,iterate_add_apply,h.final_left,
      iterate_fixed (by norm_num [step] : step 1 = 1)]
    exact h.left.le.trans h.unit

theorem Drop.min_right (h : Drop x n) : upperEnd x n ∈ orbitMin := by
  apply (mem_iff (h.pos.trans h.right) h.bound).mpr
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    rcases lt_or_ge j n with hj|hj
    · rw [h.initial (h.left.trans h.right).le le_rfl hj,follow]
      have := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=j))
        (sub_nonneg.mpr h.right.le)
      linarith [h.before j hj]
    · have hn := h.length
      rw [← Nat.sub_add_cancel hj,iterate_add_apply,h.final (h.left.trans h.right) le_rfl,upper_eq h]
      exact ih (j-n) (by omega)

theorem Drop.excludes (h : Drop x n) {y : ℝ} (hl : lower x n < y) (hu : y < upperEnd x n) :
    y ∉ orbitMin := by
  intro hy
  have hf := (mem_iff hy.1 (cantorSet_subset_unitInterval hy.2.1).2).mp hy n
  rw [h.final hl hu.le,follow] at hf
  have he := upper_eq h
  unfold follow at he
  have ht := one_lt_pow₀ (by norm_num : (1:ℝ) < 3) h.length.ne'
  nlinarith [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hu)]

theorem exists_drop {x : ℝ} (hx : 0 < x) (hu : x ≤ 1) (h : x ∉ orbitMin) :
    ∃ n, Drop x n := by
  classical
  rw [mem_iff hx hu] at h
  push Not at h
  exact ⟨_,hx,hu,fun j hj => le_of_not_gt (Nat.find_min h hj),Nat.find_spec h⟩

end FloorAdelic.Gaps

namespace FloorAdelic
open Gaps

/-- The endpoints of a missing interval in the exponent spectrum. -/
def gapLeft (n m : ℕ) : ℝ := (3^n - 1) / (m:ℝ)
def gapRight (n m : ℕ) : ℝ := 2 * 3^n / (2*(m:ℝ)-1)

/-- A finite admissibility test. Run the piecewise linear map for n
steps on a rational point in the proposed interval. -/
def admissibleGap (n m : ℕ) : Prop :=
  0 < n ∧ 0 < m ∧ 2*m < 3^n ∧
  let x := ((2*(m:ℝ)-1)/3^n + 2*m/(3^n-1))/2
  Drop x n ∧ (3:ℝ)^n*x-step^[n] x = 2*m

/-- Both endpoints occur, with no finite exponent strictly between. -/
def SpectrumGap (A : ℚ) (u v : ℝ) : Prop :=
  u ∈ finiteSpectrum A ∧ v ∈ finiteSpectrum A ∧ u < v ∧
    ∀ z ∈ Set.Ioo u v, z ∉ finiteSpectrum A

namespace Gaps

variable {n m : ℕ} {x : ℝ} {A : ℚ}

theorem Drop.explicit (h : Drop x n) (he : (3:ℝ)^n*x-step^[n] x = 2*m) :
    lower x n = (2*(m:ℝ)-1)/3^n ∧ upperEnd x n = 2*m/(3^n-1) := by
  have hp := sub_pos.mpr (one_lt_pow₀ (by norm_num : (1:ℝ) < 3) h.length.ne')
  constructor
  · rw [lower,eq_div_iff (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith
  · rw [upperEnd,eq_div_iff hp.ne',add_mul,div_mul_cancel₀ _ hp.ne']
    linarith

theorem Drop.test (h : Drop x n) (hm : 0 < m) (he : (3:ℝ)^n*x-step^[n] x = 2*m) :
    admissibleGap n m := by
  obtain ⟨ha,hb⟩ := h.explicit he
  have hp := sub_pos.mpr (one_lt_pow₀ (by norm_num : (1:ℝ) < 3) h.length.ne')
  have hbound := h.bound
  rw [hb,div_le_iff₀ hp] at hbound
  have hm' : 2*(m:ℝ) < 3^n := by linarith
  refine ⟨h.length,hm,by exact_mod_cast hm',?_⟩
  dsimp only
  rw [← ha,← hb]
  let z := (lower x n + upperEnd x n)/2
  have hl : lower x n < z := by unfold z; linarith [h.left,h.right]
  have hu : z < upperEnd x n := by unfold z; linarith [h.left,h.right]
  have hv : (3:ℝ)^n*z-step^[n] z = 2*m := by
    rw [h.final hl hu.le,follow]
    linarith
  refine ⟨⟨h.positive.trans hl,hu.le.trans h.bound,?_,?_⟩,hv⟩
  · intro j hj
    change z ≤ step^[j] z
    rw [h.initial hl.le hu.le hj, follow]
    by_cases hzx : z ≤ x
    · rcases j.eq_zero_or_pos with rfl|hpos
      · simp
      have := mul_le_mul_of_nonneg_left hl.le (show (0:ℝ) ≤ 3^j by positivity)
      have hh := h.floor hpos hj
      unfold follow at hh
      linarith
    · have := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3) (n:=j))
        (sub_nonneg.mpr (le_of_not_ge hzx))
      linarith [h.before j hj]
  · change step^[n] z < z
    rw [hb,lt_div_iff₀ hp] at hu
    linarith

theorem reciprocal {u : ℝ} (hx : 1 < A) (hb : A.den ≠ 1) (hu : 0 < u) :
    u ∈ finiteSpectrum A ↔ 2/u ∈ orbitMin := by
  rw [finiteSpectrum_eq hx hb]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0)]
  · exact fun h => ⟨_,h,div_div_cancel₀ (by norm_num : (2:ℝ) ≠ 0)⟩

theorem Drop.gap (h : Drop x n) (he : (3:ℝ)^n*x-step^[n] x = 2*m)
    (hx : 1 < A) (hb : A.den ≠ 1) : SpectrumGap A (gapLeft n m) (gapRight n m) := by
  obtain ⟨ha,hb'⟩ := h.explicit he
  have hu : gapLeft n m = 2 / upperEnd x n := by
    rw [hb',gapLeft,div_div_eq_mul_div,mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]
  have hv : gapRight n m = 2 / lower x n := by rw [ha,gapRight,div_div_eq_mul_div]
  rw [hu,hv,SpectrumGap,finiteSpectrum_eq hx hb]
  have hpos := h.positive
  refine ⟨⟨_,h.min_right,rfl⟩,⟨_,h.min_left,rfl⟩,
    div_lt_div_of_pos_left (by norm_num) hpos (h.left.trans h.right),?_⟩
  rintro _ ⟨h1,h2⟩ ⟨y,hy,rfl⟩
  have hp := h.pos.trans h.right
  exact h.excludes (lt_of_not_ge (fun he' => not_le_of_gt h2
    (div_le_div_of_nonneg_left (by norm_num) hy.1 he')))
    (lt_of_not_ge (fun he' => not_le_of_gt h1
    (div_le_div_of_nonneg_left (by norm_num) hp he'))) hy

end Gaps

variable {A : ℚ} {n m : ℕ}

theorem admissibleGap.gap (h : admissibleGap n m) (hx : 1 < A) (hb : A.den ≠ 1) :
    SpectrumGap A (gapLeft n m) (gapRight n m) :=
  h.2.2.2.1.gap h.2.2.2.2 hx hb

/-- Complete list of complementary intervals in [2,∞), generated by
checking finitely many rational inequalities for each (n,m). -/
theorem finiteSpectrum_gaps (hx : 1 < A) (hb : A.den ≠ 1) {u : ℝ} (hu : 2 ≤ u) :
    u ∉ finiteSpectrum A ↔ ∃ n m, admissibleGap n m ∧ u ∈ Set.Ioo (gapLeft n m) (gapRight n m) := by
  constructor
  · intro h
    have hp : 0 < u := by linarith
    rw [reciprocal hx hb hp] at h
    obtain ⟨n,hd⟩ := exists_drop (by positivity : 0 < 2/u) ((div_le_one hp).mpr hu) h
    obtain ⟨m,hm,he⟩ := hd.numerator
    obtain ⟨ha,hb'⟩ := hd.explicit he
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (show 0 < m from hm)
    refine ⟨n,m,hd.test hm he,?_⟩
    have hl := hd.left
    have hr := hd.right
    have ht : 0 < (3:ℝ)^n-1 :=
      sub_pos.mpr (one_lt_pow₀ (by norm_num) hd.length.ne')
    rw [ha,div_lt_div_iff₀ (by positivity) hp] at hl
    rw [hb',div_lt_div_iff₀ hp ht] at hr
    have hs : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [Set.mem_Ioo,gapLeft,gapRight,div_lt_iff₀ hm',lt_div_iff₀ (by linarith)]
    constructor <;> linarith
  · rintro ⟨n,m,h,hu⟩
    exact (h.gap hx hb).2.2.2 _ hu

/-- An interval with endpoints in the spectrum is a gap precisely
when it passes the rational midpoint test for some pair (n,m). -/
theorem spectrumGap_iff (hx : 1 < A) (hb : A.den ≠ 1) {u v : ℝ} :
    SpectrumGap A u v ↔ ∃ n m, admissibleGap n m ∧ u = gapLeft n m ∧ v = gapRight n m := by
  constructor
  · rintro ⟨hu,hv,huv,ho⟩
    have h₂ : 2 ≤ u := by
      rw [finiteSpectrum_eq hx hb] at hu
      obtain ⟨t,ht,rfl⟩ := hu
      rw [le_div_iff₀ ht.1]
      linarith [(cantorSet_subset_unitInterval ht.2.1).2]
    let z := (u+v)/2
    have hz : z ∈ Set.Ioo u v := by dsimp [z]; constructor <;> linarith
    obtain ⟨n,m,h,hl,hr⟩ := (finiteSpectrum_gaps hx hb (h₂.trans hz.1.le)).mp (ho _ hz)
    obtain ⟨ha,hb',_,hc⟩ := h.gap hx hb
    refine ⟨n,m,h,le_antisymm ?_ ?_,le_antisymm ?_ ?_⟩
    · exact le_of_not_gt (fun ht => hc _ ⟨ht,hz.1.trans hr⟩ hu)
    · exact le_of_not_gt (fun ht => ho _ ⟨ht,hl.trans hz.2⟩ ha)
    · exact le_of_not_gt (fun ht => ho _ ⟨hz.1.trans hr,ht⟩ hb')
    · exact le_of_not_gt (fun ht => hc _ ⟨hl.trans hz.2,ht⟩ hv)
  · rintro ⟨n,m,h,rfl,rfl⟩
    exact h.gap hx hb

/-- Inside the first nontrivial band the value 7 is impossible. -/
theorem gap_thirteen_halves (hx : 1 < A) (hb : A.den ≠ 1) :
    SpectrumGap A (13/2) (54/7) := by
  have h : admissibleGap 3 4 := by
    unfold admissibleGap
    refine ⟨by decide,by decide,by decide,⟨by norm_num,by norm_num,?_,?_⟩,?_⟩
    · intro j hj
      interval_cases j <;> norm_num [Function.iterate_succ_apply,step]
    · norm_num [Function.iterate_succ_apply,step]
    · norm_num [Function.iterate_succ_apply,step]
  convert h.gap hx hb using 1 <;> norm_num [gapLeft,gapRight]

end FloorAdelic
