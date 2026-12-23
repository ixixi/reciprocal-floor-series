module

public import FloorAdelic.Block

/-! Uniform separation and the exact irrationality exponent. -/

@[expose] public section
noncomputable section
namespace FloorAdelic

open FloorRigidity ReciprocalFloorSeries ReciprocalFloorSeries.Window
open Filter Real Approx
open scoped Classical

theorem digits_finite (c : ℕ → ℚ) (L : ℕ) : (digits c L).Finite := by
  induction L with
  | zero => exact Set.finite_singleton _
  | succ L ih =>
    refine (ih.union ((ih.image (fun z ↦ z+3^L)).union (ih.image (fun z ↦ z-3^L)))).subset ?_
    intro z hz
    rcases hz with h|⟨_,h|h⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨_,h,sub_add_cancel _ _⟩)
    · exact Or.inr (Or.inr ⟨_,h,add_sub_cancel_right _ _⟩)

theorem digits_congr {c a : ℕ → ℚ} {L : ℕ}
    (h : ∀ i < L, (c i ≠ 0 ↔ a i ≠ 0)) : digits c L = digits a L := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [digits,digits,ih (fun i hi ↦ h i (by omega))]
    simp only [h L (Nat.lt_succ_self L)]

theorem integral_word (c : ℕ → ℚ) (L : ℕ) :
    ∃ (d : ℕ) (a : ℕ → ℤ), d ≠ 0 ∧ ∀ j < L, (a j : ℚ) = d * c j := by
  let d := ∏ j ∈ Finset.range L, (c j).den
  have hd : d ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦ Rat.den_ne_zero _
  have h (j : ℕ) (hj : j < L) : ∃ z : ℤ, (z:ℚ) = d * c j := by
    obtain ⟨r,hr⟩ : (c j).den ∣ d :=
      Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj)
    refine ⟨r * (c j).num,?_⟩
    rw [hr,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,mul_comm ((c j).den:ℚ),
      mul_assoc,Rat.den_mul_eq_num]
  choose! a ha using h
  exact ⟨d,a,hd,ha⟩

theorem separated_fixed (A : Base) (c : ℕ → ℚ) (L : ℕ)
    (b : ℝ) (hb : b ∈ digits c L) (hb0 : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℤ) (q : ℕ), 0 < q → (q:ℝ) ≤ (base A ^ n) ^ (b-1) →
      1 / ((base A ^ n) ^ (b+1) * q) ≤
        |powerBlock (base A ^ n) L c - (p:ℝ) / q| := by
  cases L with
  | zero =>
    have : b = 0 := hb
    linarith
  | succ J =>
    obtain ⟨d,a,hd,ha⟩ := integral_word c (J+1)
    have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
    have eq : digits c (J+1) = digits (fun j ↦ (a j:ℚ)) (J+1) :=
      digits_congr fun j hj ↦ by simp [ha j hj,hd']
    rw [eq] at hb
    obtain ⟨h,hb',⟨f⟩⟩ := normal hb
    rw [abs_of_pos hb0] at hb'
    subst b
    have hh : 0 < h := by exact_mod_cast hb0
    have hd0 : 0 < (d:ℝ) := by positivity
    filter_upwards [integral_exclusion A f hh,(H_top A).eventually
      (eventually_ge_atTop (8*log d))] with n hn hdn p q hq hq'
    have hx : 0 < (base A ^ n) :=
      zero_lt_one.trans_le (one_le_pow₀ (base_gt A).le)
    have hq0 : 0 < (q:ℝ) := by positivity
    have hv : integral A (J+1) a n = d * powerBlock (base A ^ n) (J+1) c := by
      unfold integral powerBlock
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      dsimp only
      rw [ha i (Finset.mem_range.mp hi),Rat.cast_mul,Rat.cast_natCast,mul_assoc]
    by_contra! hs
    apply hn (d*p) q (by exact_mod_cast hq.ne')
    · rw [Int.cast_natCast,abs_of_pos hq0]
      rw [rpow_def_of_pos hx,H_log] at hq'
      exact hq'.trans (exp_le_exp.mpr (by linarith [H_nonneg A n]))
    rw [hv,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
      show (q:ℝ) * (d * powerBlock (base A ^ n) (J+1) c) - d*p =
        (d:ℝ) * (q * (powerBlock (base A ^ n) (J+1) c - p/q)) by field_simp,
      abs_mul,abs_mul,abs_of_pos hd0,abs_of_pos hq0]
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs.le hq0.le) hd0.le) ?_
    rw [show (q:ℝ) * (1/((base A ^ n) ^ ((h:ℝ)+1)*q)) =
      1/(base A ^ n) ^ ((h:ℝ)+1) by field_simp,
      rpow_def_of_pos hx,H_log,mul_one_div]
    have hd'' := (log_le_iff_le_exp hd0).mp (show log d ≤ H A n / 8 by linarith)
    apply (div_le_div_of_nonneg_right hd'' (exp_pos _).le).trans
    rw [← exp_sub,exp_le_exp]
    linarith [H_nonneg A n]


/-- A common threshold for all words in a finite alphabet, all positive
signed indices and all numerators and denominators in the test. -/
def PowerSeparation (x : ℝ) : Prop :=
  ∀ S : Set ℚ, S.Finite → ∀ L : ℕ, ∀ᶠ m : ℕ in atTop,
    ∀ c : ℕ → ℚ, (∀ j < L, c j ∈ S) → ∀ b ∈ digits c L, 0 < b →
    ∀ (p : ℤ) (q : ℕ), 0 < q → (q : ℝ) ≤ (x ^ m) ^ (b-1) →
    1 / ((x ^ m) ^ (b+1) * q) ≤ |powerBlock (x ^ m) L c - (p : ℝ) / q|

theorem power_separation (A : Base) : PowerSeparation (base A) := by
  intro S hs L
  let := hs.fintype
  let word (w : Fin L → S) (i : ℕ) : ℚ := if hi : i < L then w ⟨i,hi⟩ else 0
  have h : ∀ᶠ n : ℕ in atTop, ∀ w : Fin L → S, ∀ b ∈ digits (word w) L, 0 < b →
      ∀ (p : ℤ) (q : ℕ), 0 < q → (q:ℝ) ≤ (base A ^ n) ^ (b-1) →
        1 / ((base A ^ n) ^ (b+1) * q) ≤
          |powerBlock (base A ^ n) L (word w) - (p:ℝ) / q| := by
    apply eventually_all.mpr
    intro w
    apply (digits_finite _ _).eventually_all.mpr
    intro b hb
    by_cases hp : 0 < b
    · exact (separated_fixed A _ _ _ hb hp).mono fun _ hh _ ↦ hh
    exact Eventually.of_forall fun _ hh ↦ (hp hh).elim
  filter_upwards [h] with n hn c hc b hb
  let w : Fin L → S := fun i ↦ ⟨c i,hc i i.isLt⟩
  have hw (j : ℕ) (hj : j < L) : c j = word w j := by simp [word,w,hj]
  have hd := digits_congr (c := c) (a := word w) (L := L) fun j hj ↦ by rw [hw j hj]
  rw [hd] at hb
  have he : powerBlock (base A ^ n) L c = powerBlock (base A ^ n) L (word w) :=
    Finset.sum_congr rfl fun i hi ↦ by rw [hw i (Finset.mem_range.mp hi)]
  rw [he]
  exact hn w b hb

theorem separation (A : Base) : Separation (base A) := by
  intro S hs L
  filter_upwards [stages_top.eventually (power_separation A S hs L)] with n hn c hc b hb
  rw [← powerBlock_height]
  exact hn c hc b hb

theorem base_of_rat {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) :
    ∃ A : Base, base A = x := by
  have hq : 0 < x := zero_lt_one.trans hx
  have he : (x.num.natAbs : ℝ)/x.den = x := by
    rw [Nat.cast_natAbs,Int.cast_abs,abs_of_pos (Int.cast_pos.mpr (Rat.num_pos.mpr hq)),Rat.cast_def]
  have hd : x.den < x.num.natAbs := by
    have h1 : (1:ℝ) < x := by exact_mod_cast hx
    rw [← he] at h1
    exact_mod_cast (one_lt_div (by exact_mod_cast x.den_pos : (0:ℝ) < x.den)).mp h1
  exact ⟨⟨_,_,show 1 < x.den by have := x.den_pos; omega,hd,x.reduced⟩,he⟩

/-- Proposition 4.1 for all large integer powers. -/
theorem power_separation_rat {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) :
    PowerSeparation (x:ℝ) := by
  obtain ⟨A,hA⟩ := base_of_rat hx hb
  rw [← hA]
  exact power_separation A

theorem separation_rat {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) : Separation (x:ℝ) := by
  obtain ⟨A,hA⟩ := base_of_rat hx hb
  rw [← hA]
  exact separation A

/-- Exact exponent, with no auxiliary Diophantine assumption. -/
theorem exponent_eq {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1)
    {a : ℕ → ℚ} (hf : (Set.range a).Finite) (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    exponent (series x a) = subsequenceGrowth a :=
  exponent_eq_of_separation (by exact_mod_cast hx) (separation_rat hx hb) hf ha

end FloorAdelic
