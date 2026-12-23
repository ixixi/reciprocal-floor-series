module

public import ReciprocalFloorSeries.Subsequence

/-! A finite set of signed ternary sums supplies indices for the rational
approximation problem. The gap bound also covers windows with missing stages. -/

@[expose] public section
noncomputable section

open Filter
open scoped ENNReal

namespace ReciprocalFloorSeries.Window

/-- Signed sums of the powers at nonzero positions before `L`. -/
def digits (a : ℕ → ℚ) : ℕ → Set ℝ
  | 0 => {0}
  | L+1 => digits a L ∪
      {b | a L ≠ 0 ∧ (b - 3^L ∈ digits a L ∨ b + 3^L ∈ digits a L)}

theorem endpoints (a : ℕ → ℚ) (L : ℕ) :
    mass a L ∈ digits a L ∧ -mass a L ∈ digits a L := by
  induction L with
  | zero => simp [mass, digits]
  | succ L ih =>
    rw [mass_succ, digits]
    by_cases h : a L = 0
    · simpa [h] using ih
    · rw [ite_eq_right h]
      exact ⟨Or.inr ⟨h, Or.inl (by simpa using ih.1)⟩,
        Or.inr ⟨h, Or.inr (by simpa [neg_add_rev, add_assoc, add_comm, add_left_comm] using ih.2)⟩⟩

/-- A one-sided gap estimate on the whole symmetric interval. Translation to
either outer copy increases the absolute value of the argument. -/
theorem next_digit {a : ℕ → ℚ} {L : ℕ} {r : ℝ} (hr : 2 ≤ r)
    (h : ∀ i < L, a i ≠ 0 → (3 : ℝ)^i ≤ r * (mass a i + 1/2))
    {t : ℝ} (hl : -mass a L ≤ t) (hu : t < mass a L) :
    ∃ b ∈ digits a L, t < b ∧ b - t ≤ (r - 2) * |t| + r/2 := by
  induction L generalizing t with
  | zero => simp [mass] at hl hu; linarith
  | succ L ih =>
    have step := @ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    rw [mass_succ] at hl hu
    rw [digits]
    by_cases hn : a L = 0
    · simp only [ite_eq_left hn, add_zero] at hl hu
      obtain ⟨b,hb,ht,hd⟩ := @step _ hl hu
      exact ⟨b, Or.inl hb,ht,hd⟩
    rw [ite_eq_right hn] at hl hu
    have he := h L (by omega) hn
    have hd := mass_bound a L
    have hp := mass_nonneg a L
    have hw : 0 < (3 : ℝ)^L := by positivity
    have mono {s : ℝ} (hs : |s| ≤ |t|) :=
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr)
    have gap (hs : mass a L ≤ |t|) :
        3^L - 2 * mass a L ≤ (r - 2) * |t| + r/2 := by
      linarith [mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hr)]
    by_cases h₁ : t < mass a L - 3^L
    · obtain ⟨b,hb,ht,hb'⟩ := step (t := t + 3^L) (by linarith) (by linarith)
      have hs : |t + 3^L| ≤ |t| := abs_le.mpr (by constructor <;> linarith [neg_le_abs t])
      exact ⟨b - 3^L, Or.inr ⟨hn, Or.inr (by simpa using hb)⟩,
        by linarith, by linarith [mono hs]⟩
    by_cases h₂ : t < -mass a L
    · exact ⟨-mass a L, Or.inl (endpoints a L).2, h₂,
        by linarith [gap (by linarith [neg_le_abs t])]⟩
    by_cases h₃ : t < mass a L
    · obtain ⟨b,hb,ht,hb'⟩ := @step _ (not_lt.mp h₂) h₃
      exact ⟨b, Or.inl hb,ht,hb'⟩
    by_cases h₄ : t < 3^L - mass a L
    · refine ⟨3^L - mass a L, Or.inr ⟨hn, Or.inl ?_⟩, h₄,
        by linarith [gap (by linarith [le_abs_self t])]⟩
      simpa using (endpoints a L).2
    obtain ⟨b,hb,ht,hb'⟩ := step (t := t - 3^L) (by linarith) (by linarith)
    have hs : |t - 3^L| ≤ |t| := abs_le.mpr (by constructor <;> linarith [le_abs_self t])
    exact ⟨b + 3^L, Or.inr ⟨hn, Or.inl (by simpa using hb)⟩,
      by linarith, by linarith [mono hs]⟩

variable {a : ℕ → ℚ} {r : ℝ}

/-- Extend the limsup bound across runs of zero coefficients by going forward
to the next retained index. -/
theorem eventual_mass (ha : ∃ᶠ n in atTop, a n ≠ 0)
    (hr : growth a < ENNReal.ofReal r) :
    ∀ᶠ n in atTop, (3 : ℝ)^n ≤ r * mass a n := by
  unfold growth at hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((eventually_lt_of_limsup_lt hr).and (mass_eventually_pos ha))
  filter_upwards [eventually_ge_atTop N] with n hn
  have h : ∃ i, n ≤ i ∧ a i ≠ 0 := frequently_atTop.mp ha n
  let i := Nat.find h
  obtain ⟨hi,hi'⟩ := Nat.find_spec h
  have eq : mass a i = mass a n := by
    have aux (j : ℕ) (hnj : n ≤ j) (hji : j ≤ i) : mass a j = mass a n := by
      induction j, hnj using Nat.le_induction with
      | base => rfl
      | succ j hj ih =>
        have hj' : a j = 0 := by
          by_contra hne
          exact (Nat.find_min h (show j < i from hji)) ⟨hj,hne⟩
        simp [mass_succ, hj', ih (by omega)]
    exact aux i hi le_rfl
  obtain ⟨hp,hq⟩ := hN i (hn.trans hi)
  have hlt : ratio a i < r := lt_of_not_ge (fun he => hp.not_ge (ENNReal.ofReal_le_ofReal he))
  rw [ratio, ite_eq_right hi', div_lt_iff₀ hq, eq] at hlt
  exact (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hi).trans hlt.le

theorem shift_mass (a : ℕ → ℚ) (n i : ℕ) :
    mass a (n+i) = mass a n + 3^n * mass (fun j => a (n+j)) i := by
  induction i with
  | zero => simp [mass]
  | succ i ih =>
    rw [← Nat.add_assoc, mass_succ, ih, mass_succ, pow_add]
    split <;> ring

theorem shift_bound {n : ℕ} (hr : 0 ≤ r)
    (h : ∀ i ≥ n, (3 : ℝ)^i ≤ r * mass a i) (i : ℕ) :
    (3 : ℝ)^i ≤ r * (mass (fun j => a (n+j)) i + 1/2) := by
  have hi := h (n+i) (by omega)
  rw [shift_mass, pow_add] at hi
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 3^n)
  linarith [mul_le_mul_of_nonneg_left (mass_bound a n).le hr]

end ReciprocalFloorSeries.Window
