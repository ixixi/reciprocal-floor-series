module

public import ReciprocalFloorSeries.Family

/-! Obstructions to shorter delays. A single nonzero letter gives the
degree threshold. In two coordinates, consecutive letters exploit the
additional cancellation between a cubed reciprocal and the next one. -/

@[expose] public section
noncomputable section

namespace FloorAdelic
open Filter Finset MvPolynomial ReciprocalFloorSeries
open ReciprocalFloorSeries.Bounds ReciprocalFloorSeries.Family

/-- A common look-ahead length for each fixed alphabet, degree-bounded
polynomial and positive test constant. The cutoff may depend on all three. -/
def SufficientDelay (A : ℝ) (r D L : ℕ) : Prop :=
  ∀ S : Set (Fin r → ℚ), S.Finite →
    ∀ P : MvPolynomial (Fin r) ℚ, P.totalDegree ≤ D →
      ∀ K : ℝ, 0 < K → ∀ᶠ n in atTop, ∀ a : ℕ → Fin r → ℚ,
        (∀ j < n+L, a j ∈ S) →
        |aeval (partialSums A a (n+L)) P| ≤ K / height A (n+L) →
        aeval (partialSums A a n) P = 0

namespace DelayLower

variable {A : ℝ} {r D L : ℕ}

theorem height_shift (A : ℝ) (n L : ℕ) :
    height A (n+1+L) = height A n ^ (3^(L+1) : ℕ) := by
  rw [height,height,← pow_mul,← pow_add,Nat.add_assoc]

theorem weight_pos (hA : 1 < A) (n : ℕ) : 0 < weight A n := by
  have hp := zero_lt_one.trans_le (height_one hA n)
  exact lt_of_lt_of_le (by positivity) (weights hA n).1

theorem floor_gap {y : ℝ} (hy : 1 ≤ y) :
    |(⌊y^3⌋₊ : ℝ) - (⌊y⌋₊ : ℝ)^3| ≤ 3*y^2 := by
  have hp := zero_le_one.trans hy
  have ha := Nat.floor_le hp
  have hb := Nat.floor_le (pow_nonneg hp 3)
  have hc : (⌊y⌋₊ : ℝ)^3 ≤ (⌊y^3⌋₊ : ℝ) := by
    have h : ⌊y⌋₊ ^ 3 ≤ ⌊y^3⌋₊ := Nat.le_floor (by
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) ha _)
    exact_mod_cast h
  rw [abs_of_nonneg (sub_nonneg.mpr hc)]
  calc
    _ ≤ y^3 - (⌊y⌋₊ : ℝ)^3 := sub_le_sub hb le_rfl
    _ = (y - ⌊y⌋₊) * (y^2 + y * ⌊y⌋₊ + (⌊y⌋₊ : ℝ)^2) := by ring
    _ ≤ 1 * (y^2 + y * y + y^2) :=
      mul_le_mul (by linarith [Nat.lt_floor_add_one y])
        (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ha hp))
          (pow_le_pow_left₀ (by positivity) ha _)) (by positivity) zero_le_one
    _ = 3*y^2 := by ring

/-- Uniform even when either power happens to be an integer. -/
theorem cubic_gap (hA : 1 < A) (n : ℕ) :
    |weight A n ^ 3 - weight A (n+1)| ≤ 48 / height A n ^ 4 := by
  have hy := height_one hA n
  have hp := zero_lt_one.trans_le hy
  have hw := weight_pos hA n
  have hw' := weight_pos hA (n+1)
  have hc : height A (n+1) = height A n ^ 3 := by
    simpa using height_shift A n 0
  have hm : weight A n ^ 3 - weight A (n+1) =
      weight A n ^ 3 * weight A (n+1) *
        ((⌊height A n ^ 3⌋₊ : ℝ) - (⌊height A n⌋₊ : ℝ)^3) := by
    have h0 : (0 : ℝ) < ⌊height A n⌋₊ := by exact_mod_cast denom_pos hA n
    have h1 : (0 : ℝ) < ⌊height A (n+1)⌋₊ := by exact_mod_cast denom_pos hA (n+1)
    rw [← hc]
    change (⌊height A n⌋₊ : ℝ)⁻¹ ^ 3 - (⌊height A (n+1)⌋₊ : ℝ)⁻¹ =
      (⌊height A n⌋₊ : ℝ)⁻¹ ^ 3 * (⌊height A (n+1)⌋₊ : ℝ)⁻¹ * _
    field_simp
  rw [hm,abs_mul,abs_of_pos (show 0 < weight A n ^ 3 * weight A (n+1) by positivity)]
  calc
    _ ≤ (2 / height A n) ^ 3 * (2 / height A (n+1)) * (3 * height A n ^ 2) := by
      have hp' := zero_lt_one.trans_le (height_one hA (n+1))
      exact mul_le_mul (mul_le_mul (pow_le_pow_left₀ hw.le (weights hA n).2 _)
        (weights hA (n+1)).2 hw'.le (by positivity)) (floor_gap hy) (abs_nonneg _) (by positivity)
    _ = 48 / height A n ^ 4 := by rw [hc]; field_simp; ring

/-- A word supported on two consecutive positions. -/
def pulse (u v : Fin r → ℚ) (n k : ℕ) :=
  if k = n then u else if k = n+1 then v else 0

theorem pulse_eval (A : ℝ) (u v : Fin r → ℚ) {m n : ℕ} (hm : n < m) (i : Fin r) :
    partialSums A (pulse u v n) m i =
      (u i : ℝ) * weight A n + if n+1 < m then (v i : ℝ) * weight A (n+1) else 0 := by
  have he (k : ℕ) : (pulse u v n k i : ℝ) * weight A k =
      (if k = n then (u i : ℝ) * weight A n else 0) +
      (if k = n+1 then (v i : ℝ) * weight A (n+1) else 0) := by
    by_cases h : k = n
    · simp [pulse,h]
    by_cases h' : k = n+1
    · simp [pulse,h']
    simp [pulse,h,h']
  simp only [partialSums,truncation,he,sum_add_distrib]
  simp [hm]

theorem reject (u v : Fin r → ℚ) {P : MvPolynomial (Fin r) ℚ} (hd : P.totalDegree ≤ D)
    {K : ℝ} (hk : 0 < K)
    (hne : ∀ n, aeval (partialSums A (pulse u v n) (n+1)) P ≠ 0)
    (hsmall : ∀ n, |aeval (partialSums A (pulse u v n) (n+1+L)) P| ≤ K / height A (n+1+L)) :
    ¬ SufficientDelay A r D L := by
  intro hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs {0,u,v} (by simp) P hd K hk)
  apply hne N
  apply hN (N+1) (by omega) (pulse u v N) _ (hsmall N)
  intro j _
  unfold pulse
  split_ifs <;> simp

theorem single (hA : 1 < A) (hr : 0 < r) (h : 3^(L+1) ≤ D) :
    ¬ SufficientDelay A r D L := by
  let i : Fin r := ⟨0,hr⟩
  refine reject 1 0 (P := X i ^ D) (by rw [totalDegree_X_pow])
    (K := 2^D) (by positivity) ?_ ?_
  · intro n
    simp [pulse_eval A 1 0 (Nat.lt_succ_self n), (weight_pos hA n).ne']
  intro n
  have hw := weight_pos hA n
  have hy := zero_lt_one.trans_le (height_one hA n)
  have hm : n < n+1+L := by omega
  simp only [map_pow,aeval_X,pulse_eval A 1 0 hm,Pi.one_apply,Pi.zero_apply,
    Rat.cast_one,Rat.cast_zero,zero_mul,ite_self,one_mul,add_zero,abs_pow,abs_of_pos hw]
  refine (pow_le_pow_left₀ hw.le (weights hA n).2 D).trans ?_
  rw [div_pow,height_shift]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_right₀ (height_one hA n) h)

theorem pair (hA : 1 < A) (hr : 2 ≤ r) (hL : 0 < L) (h : 3^(L+1) ≤ D + D/3) :
    ¬ SufficientDelay A r D L := by
  let i : Fin r := ⟨0,by omega⟩
  let j : Fin r := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let u : Fin r → ℚ := Pi.single i 1
  let v : Fin r → ℚ := Pi.single j 1
  have hui : u i = 1 := Pi.single_eq_same _ _
  have huj : u j = 0 := Pi.single_eq_of_ne hij.symm _
  have hvi : v i = 0 := Pi.single_eq_of_ne hij _
  have hvj : v j = 1 := Pi.single_eq_same _ _
  let m := D / 3
  let d := D - 3*m
  let P : MvPolynomial (Fin r) ℚ := X i ^ d * (X i ^ 3 - X j) ^ m
  have hd : P.totalDegree ≤ D := by
    have hc : (X i ^ 3 - X j : MvPolynomial (Fin r) ℚ).totalDegree ≤ 3 := by
      rw [sub_eq_add_neg,show (-X j : MvPolynomial (Fin r) ℚ) = C (-1) * X j by simp]
      apply (totalDegree_add _ _).trans
      rw [totalDegree_X_pow]
      exact max_le le_rfl ((totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X]; decide))
    refine (totalDegree_mul _ _).trans ?_
    apply (Nat.add_le_add le_rfl ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hc))).trans
    rw [totalDegree_X_pow]
    dsimp only [d,m]
    omega
  refine reject u v hd (K := 2^d * 48^m) (by positivity) ?_ ?_
  · intro n
    have hw := weight_pos hA n
    simp [P,pulse_eval A u v (Nat.lt_succ_self n),hui,huj,hw.ne']
  intro n
  have hw := weight_pos hA n
  have hy := zero_lt_one.trans_le (height_one hA n)
  have hm : n < n+1+L := by omega
  have hm' : n+1 < n+1+L := by omega
  simp only [P,map_mul,map_pow,map_sub,aeval_X,pulse_eval A u v hm,hui,huj,hvi,hvj,
    Rat.cast_one,Rat.cast_zero,zero_mul,ite_eq_left hm',one_mul,add_zero,zero_add,
    abs_mul,abs_pow,abs_of_pos hw]
  apply (mul_le_mul (pow_le_pow_left₀ hw.le (weights hA n).2 d)
    (pow_le_pow_left₀ (abs_nonneg _) (cubic_gap hA n) m) (by positivity) (by positivity)).trans
  rw [div_pow,div_pow,div_mul_div_comm,← pow_mul,← pow_add,height_shift]
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  apply pow_le_pow_right₀ (height_one hA n)
  dsimp only [d,m]
  omega

end DelayLower

/-- The degree threshold is necessary for every real base greater than one.
At equality the examples still satisfy the smallness test for a fixed constant. -/
theorem delay_lower {A : ℝ} (hA : 1 < A) {r D L : ℕ} (hr : 0 < r)
    (h : 3^(L+1) ≤ (if r=1 then D else D+D/3)) :
    ¬ SufficientDelay A r D L := by
  by_cases hd : 3^(L+1) ≤ D
  · exact DelayLower.single hA hr hd
  have hr' : 2 ≤ r := by split at h <;> omega
  rw [ite_eq_right (show r ≠ 1 by omega)] at h
  have hL : 0 < L := by
    by_contra! hz
    rw [show L=0 by omega] at hd h
    norm_num at hd h
    omega
  exact DelayLower.pair hA hr' hL h

end FloorAdelic
