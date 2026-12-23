module

public import FloorAdelic.Specialize

/-! Separation of an integral block with constant losses allowed in
both inequalities. These losses will absorb the common denominator of
a rational alphabet. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Approx

open Polynomial FloorRigidity ReciprocalFloorSeries ReciprocalFloorSeries.Window
open Filter Real
attribute [local instance] cubicWeights

variable {J h N i : ℕ} {A : Base}

def stages (n : ℕ) : ℕ := 3^(n+1)
def H (A : Base) (n : ℕ) := rate A * stages n

theorem stages_top : Tendsto stages atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3)).comp (tendsto_add_atTop_nat 1)

theorem H_top (A : Base) : Tendsto (H A) atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp stages_top).const_mul_atTop A.rate_pos

theorem H_nonneg (A : Base) (n : ℕ) : 0 ≤ H A n :=
  mul_nonneg A.rate_pos.le (Nat.cast_nonneg _)

theorem H_log (A : Base) (n : ℕ) : log (Bounds.height (base A) n) = H A n := by
  simp [Bounds.height,base,H,stages,rate,log_pow,mul_comm]

def realAt (A : Base) (L n : ℕ) : (Coeff L)[X] →+* ℝ :=
  (Rat.castHom ℝ).comp (spec L (A.X (stages n)))

theorem realAt_eq (A : Base) (n : ℕ) (p : (Coeff (J+1))[X]) :
    realAt A (J+1) n p = (atPower A (form J p) (stages n) : ℝ) := by
  rw [atPower,form_spec]
  rfl

theorem upper (A : Base) {p : (Coeff (J+1))[X]} (hp : Low p i N) :
    ∀ᶠ n in atTop, |realAt A (J+1) n p| ≤ exp (((N:ℝ)-i+1/8) * H A n) := by
  by_cases h0 : p = 0
  · subst p
    exact Eventually.of_forall fun n ↦ by rw [map_zero,abs_zero]; exact (exp_pos _).le
  have hn := (map_ne_zero_iff _ (form_inj J)).mpr h0
  have he : 0 < rate A/8 := div_pos A.rate_pos (by norm_num)
  filter_upwards [stages_top.eventually (atPower_ne A hn),
    stages_top.eventually (atPower_bounds A hn he)] with n hx hb
  rw [realAt_eq]
  apply (log_le_iff_le_exp (abs_pos.mpr (by exact_mod_cast hx :
    (atPower A (form J p) (stages n) : ℝ) ≠ 0))).mp
  apply hb.2.trans
  rw [form_degree]
  have hd : (p.natDegree : ℝ)+i ≤ N := by exact_mod_cast hp h0
  unfold H
  rw [← mul_assoc ((N:ℝ)-i+1/8)]
  have hm := mul_le_mul_of_nonneg_right hd (show 0 ≤ rate A from A.rate_pos.le)
  exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

theorem lower_den (A : Base) (J : ℕ) :
    ∀ᶠ n in atTop, exp (((size (J+1):ℝ)-1/8) * H A n) ≤ |realAt A (J+1) n (den (J+1))| := by
  have hn := (map_ne_zero_iff _ (form_inj J)).mpr (den_info (J+1)).1
  have he : 0 < rate A/8 := div_pos A.rate_pos (by norm_num)
  filter_upwards [stages_top.eventually (atPower_ne A hn),
    stages_top.eventually (atPower_bounds A hn he)] with n hx hb
  rw [realAt_eq]
  apply (le_log_iff_exp_le (abs_pos.mpr (by exact_mod_cast hx :
    (atPower A (form J (den (J+1))) (stages n) : ℝ) ≠ 0))).mp
  refine le_trans (le_of_eq ?_) hb.1
  rw [form_degree,(den_info _).2,H]
  ring

def integral (A : Base) (L : ℕ) (a : ℕ → ℤ) (n : ℕ) :=
  block (base A) n L (fun j ↦ (a j : ℚ))

theorem eval_num (A : Base) (L : ℕ) (a : ℕ → ℤ) (n : ℕ) :
    realAt A L n (num L a) = realAt A L n (den L) * integral A L a n :=
  num_spec A a L n

theorem loss (A : Base) {a : ℕ → ℤ} {q p : (Coeff (J+1))[X]}
    (he : Low (remn (num _ a) (den _) q p) h (size (J+1))) :
    ∀ᶠ n in atTop,
      |realAt A (J+1) n q * integral A (J+1) a n - realAt A (J+1) n p| ≤
        exp ((1/4 - (h:ℝ)) * H A n) := by
  filter_upwards [upper A he,lower_den A J] with n hb hw
  rw [remn,map_sub,map_mul,map_mul,eval_num,mul_assoc,mul_comm (integral _ _ _ _),
    ← mul_sub,abs_mul] at hb
  apply le_of_mul_le_mul_left _ ((exp_pos _).trans_le hw)
  refine hb.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hw (exp_pos _).le))
  rw [← exp_add]
  congr 1
  ring

/-- Absorb one factor 2 and at most a quarter of the log height. -/
theorem twice {a b z : ℝ} (hz : 0 ≤ z) (h2 : 2 ≤ exp (z/8))
    (h : a + 1/8 ≤ b) : exp (a*z) + exp (a*z) ≤ exp (b*z) := by
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right h2 (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  nlinarith

theorem pair_bound {p q y z d : ℝ} (hz : 0 ≤ z) (h2 : 2 ≤ exp (z/8))
    (hd : 1 ≤ d) (hy : |y| ≤ 1)
    (hq : |q| ≤ exp ((d-7/8)*z)) (he : |q*y-p| ≤ exp ((-d-7/8)*z)) :
    |p| ≤ exp ((d-1/2)*z) ∧ |q| ≤ exp ((d-1/2)*z) := by
  have hqq := (abs_mul q y).le.trans ((mul_le_of_le_one_right (abs_nonneg q) hy).trans hq)
  have he' := he.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by linarith : -d-7/8 ≤ d-7/8) hz))
  refine ⟨?_,hq.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hz))⟩
  exact (show |p| ≤ |q*y| + |q*y-p| by
    simpa only [sub_sub_cancel] using abs_sub (q*y) (q*y-p)).trans
    ((add_le_add hqq he').trans (twice hz h2 (by linarith)))

theorem small_form {p q y z d a b : ℝ} (hz : 0 ≤ z) (h2 : 2 ≤ exp (z/8))
    (hq : |q| ≤ exp ((d-7/8)*z)) (he : |q*y-p| ≤ exp ((-d-7/8)*z))
    (ha : |a| ≤ exp ((d+1/8)*z)) (hb : |a*y-b| ≤ exp ((1/4-d)*z)) :
    |p*a-q*b| ≤ exp ((-1/2)*z) := by
  rw [show p*a-q*b = q*(a*y-b)-(q*y-p)*a by ring]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul hq hb (abs_nonneg _) (exp_pos _).le)
    (mul_le_mul he ha (abs_nonneg _) (exp_pos _).le)).trans ?_
  rw [← exp_add,← exp_add]
  refine le_trans (b := exp ((-5/8)*z) + exp ((-5/8)*z))
    (add_le_add (exp_le_exp.mpr (by linarith)) (exp_le_exp.mpr (by linarith))) ?_
  exact twice hz h2 (by norm_num)


def rowAt (q p : (Coeff (J+1))[X]) : Fin 2 → Form J := ![form J q, -form J p]

theorem cert_det {a : ℕ → ℤ}
    (f : Frame (num (J+1) a) (den (J+1)) (size (J+1)) h) :
    cross (rowAt f.q f.p) (rowAt f.r f.s) ≠ 0 := by
  have hk := (map_ne_zero_iff _ (form_inj J)).mpr (C_ne_zero.mpr f.hk)
  rw [← f.det,map_sub,map_mul,map_mul] at hk
  simp [cross,rowAt]
  intro he
  apply hk
  linear_combination -he

theorem row_bound (A : Base) {a : ℕ → ℤ} {v w : (Coeff (J+1))[X]}
    (hv : Low v 0 h) (he : Low (remn (num _ a) (den _) v w) h (size (J+1))) :
    ∀ᶠ n in atTop, ∀ p q : ℤ, 2 ≤ exp (H A n/8) →
      |(q:ℝ)| ≤ exp (((h:ℝ)-7/8)*H A n) →
      |q*integral A (J+1) a n - p| ≤ exp ((-(h:ℝ)-7/8)*H A n) →
      |((weighted (rowAt v w) ![p,q] (original J (A.X (stages n))) : ℚ) : ℝ)| ≤
        exp ((-rate A/2) * stages n) := by
  filter_upwards [upper A hv, loss A he] with n hb hl p q h2 hq hp
  rw [Nat.cast_zero,sub_zero] at hb
  have hs := small_form (H_nonneg A n) h2 hq hp hb hl
  rw [realAt_eq,realAt_eq,H,← mul_assoc (-1/2),
    show -1/2 * rate A = -rate A/2 by ring] at hs
  simpa [weighted,Fin.sum_univ_two,rowAt,atPower,sub_eq_add_neg] using hs

theorem integral_le (A : Base) (J : ℕ) (a : ℕ → ℤ) :
    ∀ᶠ n in atTop, |integral A (J+1) a n| ≤ 1 := by
  filter_upwards [upper A (num_low (J+1) a),lower_den A J] with n he hw
  rw [eval_num,abs_mul] at he
  apply le_of_mul_le_mul_left _ ((exp_pos _).trans_le hw)
  rw [mul_one]
  exact he.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (by push_cast; linarith) (H_nonneg A n))).trans hw)

theorem integral_exclusion (A : Base) {a : ℕ → ℤ}
    (f : Frame (num (J+1) a) (den (J+1)) (size (J+1)) h) (hh : 0 < h) :
    ∀ᶠ n in atTop, ∀ p q : ℤ, q ≠ 0 →
      |(q:ℝ)| ≤ exp (((h:ℝ)-7/8)*H A n) →
      |q*integral A (J+1) a n - p| ≤ exp ((-(h:ℝ)-7/8)*H A n) → False := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hd : (h:ℝ)-1/2 < ((inErrorCoordinates J (rowAt f.q f.p 0)).degreeOf none : ℝ) := by
    change _ < ((inErrorCoordinates J (form J f.q)).degreeOf none : ℝ)
    rw [form_degree,(f.exact_degree (den_info _).1 (den_info _).2).2]
    linarith
  have hr : 0 < rate A := A.rate_pos
  have hp := pair_exclusion A (cert_det f) (by linarith : 0 ≤ (h:ℝ)-1/2)
    (by linarith : -rate A/2 < 0) hd
  filter_upwards [stages_top.eventually hp,integral_le A J a,
    row_bound A f.first (f.err₀.weaken (j := h) (by omega)),
    row_bound A (f.second.weaken (by omega)) f.err₁,
    (H_top A).eventually (eventually_ge_atTop (8*log 2))] with n hn hy h₁ h₂ hz p q hne hq he
  have h2 : 2 ≤ exp (H A n/8) := (log_le_iff_le_exp (by norm_num : (0:ℝ) < 2)).mp (by linarith)
  have hb := pair_bound (H_nonneg A n) h2 hh' hy hq he
  refine hn ![p,q] hne ?_ (h₁ p q h2 hq he) (h₂ p q h2 hq he)
  intro i
  rw [mul_assoc,← H]
  fin_cases i
  · exact hb.1
  · exact hb.2

end FloorAdelic.Approx
