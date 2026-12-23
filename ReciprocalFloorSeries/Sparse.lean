module

public import ReciprocalFloorSeries.Stability
public import ReciprocalFloorSeries.Upper

/-! Unconditional algebraic independence when the gaps between consecutive
nonzero rows tend to infinity. The base may be any real number greater than one. -/

@[expose] public section
noncomputable section
open Filter MvPolynomial

namespace ReciprocalFloorSeries.Family
open Bounds

variable {r : ℕ} {A : ℝ} {a : ℕ → Fin r → ℚ}

/-- After each sufficiently late nonzero row, at least L zero rows follow. -/
def Sparse (a : ℕ → Fin r → ℚ) : Prop :=
  ∀ L : ℕ, ∀ᶠ n in atTop, a n ≠ 0 → ∀ i < L, a (n+1+i) = 0

private def Controlled (A : ℝ) (f : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, ∃ q p : ℤ,
    q ≠ 0 ∧ |(q : ℝ)| ≤ height A n ^ k ∧ f n * q = p

private theorem Controlled.add {f g : ℕ → ℝ} (hf : Controlled A f) (hg : Controlled A g) :
    Controlled A (fun n => f n + g n) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l,?_⟩
  filter_upwards [hk,hl] with n hn hm
  obtain ⟨q,p,hq,hb,he⟩ := hn
  obtain ⟨d,z,hd,hb',he'⟩ := hm
  refine ⟨q*d,p*d+z*q,mul_ne_zero hq hd,?_,?_⟩
  · rw [Int.cast_mul, abs_mul, pow_add]
    exact mul_le_mul hb hb' (abs_nonneg _) ((abs_nonneg _).trans hb)
  · push_cast
    rw [← he, ← he']
    ring

private theorem Controlled.mul {f g : ℕ → ℝ} (hf : Controlled A f) (hg : Controlled A g) :
    Controlled A (fun n => f n * g n) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨l,hl⟩ := hg
  refine ⟨k+l,?_⟩
  filter_upwards [hk,hl] with n hn hm
  obtain ⟨q,p,hq,hb,he⟩ := hn
  obtain ⟨d,z,hd,hb',he'⟩ := hm
  refine ⟨q*d,p*z,mul_ne_zero hq hd,?_,?_⟩
  · rw [Int.cast_mul, abs_mul, pow_add]
    exact mul_le_mul hb hb' (abs_nonneg _) ((abs_nonneg _).trans hb)
  · push_cast
    rw [← he, ← he']
    ring

private theorem controlled_const (hA : 1 < A) (c : ℚ) :
    Controlled A (fun _ => (c : ℝ)) := by
  refine ⟨1,?_⟩
  filter_upwards [(height_tendsto hA).eventually (eventually_ge_atTop (c.den : ℝ))] with n hn
  refine ⟨c.den,c.num,by exact_mod_cast c.den_pos.ne',by simpa using hn,?_⟩
  rw [Int.cast_natCast]
  exact_mod_cast c.mul_den_eq_num

private theorem controlled_coord (hA : 1 < A) (hf : (Set.range a).Finite) (i : Fin r) :
    Controlled A (fun n => partialSums A a n i) := by
  have hi : (Set.range fun n => a n i).Finite :=
    (hf.image (fun v => v i)).subset (by rintro _ ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩)
  obtain ⟨d,hd,hz⟩ := clear_denominators hi
  have ht : Controlled A (fun n => truncation A (fun k => d * a k i) n) := by
    refine ⟨1,Eventually.of_forall fun n => ?_⟩
    obtain ⟨q,p,hq,hb,_,he⟩ := fraction hA hz n
    refine ⟨q,p,by exact_mod_cast hq.ne',?_,?_⟩
    · rw [Int.cast_natCast, abs_of_nonneg (by positivity : (0:ℝ) ≤ q), pow_one]
      apply hb.trans
      rw [height, ← Real.rpow_natCast]
      apply Real.rpow_le_rpow_of_exponent_le hA.le
      push_cast
      rw [pow_succ]
      linarith [mass_bound (fun k => d * a k i) n, mass_nonneg (fun k => d * a k i) n]
    · dsimp only
      rw [he, Int.cast_natCast, div_mul_cancel₀ _ (by positivity : (q : ℝ) ≠ 0)]
  have he : (fun n => (↑(d⁻¹) : ℝ) * truncation A (fun k => d * a k i) n) =
      fun n => partialSums A a n i := by
    funext n
    simp [partialSums, truncation, Rat.cast_mul, mul_assoc, ← Finset.mul_sum, hd]
  rw [← he]
  exact (controlled_const hA d⁻¹).mul ht

theorem polynomial_denominator (hA : 1 < A) (hf : (Set.range a).Finite)
    (P : MvPolynomial (Fin r) ℚ) :
    ∃ k : ℕ, ∀ᶠ n in atTop, ∃ q p : ℤ, q ≠ 0 ∧ |(q : ℝ)| ≤ height A n ^ k ∧
      aeval (partialSums A a n) P * q = p := by
  change Controlled A (fun n => aeval (partialSums A a n) P)
  induction P using MvPolynomial.induction_on with
  | C c => simpa using controlled_const hA c
  | add P Q hp hq => simpa only [map_add] using hp.add hq
  | mul_X P i hp => simpa only [map_mul, aeval_X] using hp.mul (controlled_coord hA hf i)

theorem stable_of_sparse (hA : 1 < A) (hf : (Set.range a).Finite) (hs : Sparse a) :
    Stable A a := by
  intro P hP
  obtain ⟨k,hk⟩ := polynomial_denominator hA hf P
  obtain ⟨B,hB,hb⟩ := prefix_error hA hf P
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt k (by decide : (1:ℕ) < 3)
  have step (n : ℕ) (h : a n = 0) : partialSums A a (n+1) = partialSums A a n := by
    funext i
    simp [partialSums, truncation, Finset.sum_range_succ, h]
  have small : ∀ᶠ n in atTop, a n ≠ 0 → aeval (partialSums A a (n+1)) P = 0 := by
    filter_upwards [hs L, (tendsto_add_atTop_nat 1).eventually hk,
      ((height_tendsto hA).comp (tendsto_add_atTop_nat 1)).eventually
        (eventually_gt_atTop B)] with n hg hden hbig
    intro hn
    obtain ⟨q,p,hq,hq',he⟩ := hden
    have hu (j : ℕ) (hj : j ≤ L) :
        partialSums A a (n+1+j) = partialSums A a (n+1) := by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [← Nat.add_assoc, step _ (hg hn j hj), ih (by omega)]
    have hbound := hb (n+1+L)
    rw [hP, sub_zero, hu L le_rfl, Window.height_add] at hbound
    have hx := height_one hA (n+1)
    have hx0 : 0 < height A (n+1) := zero_lt_one.trans_le hx
    have hxb : B < height A (n+1) := hbig
    have hlt : |(p : ℝ)| < 1 := by
      rw [← he, abs_mul]
      refine (mul_le_mul hbound hq' (abs_nonneg _) (by positivity)).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
      refine lt_of_lt_of_le ?_ (pow_le_pow_right₀ hx (show k+1 ≤ 3^L from hL))
      rw [pow_succ, mul_comm B]
      exact mul_lt_mul_of_pos_left hxb (by positivity)
    have hp : p = 0 := by
      by_contra hp
      exact hlt.not_ge (by exact_mod_cast Int.one_le_abs hp)
    rw [hp, Int.cast_zero] at he
    exact (mul_eq_zero.mp he).resolve_right (by exact_mod_cast hq)
  by_cases hinf : ∃ᶠ n in atTop, a n ≠ 0
  · obtain ⟨N,hN⟩ := eventually_atTop.mp small
    obtain ⟨i,hi,hi'⟩ := frequently_atTop.mp hinf N
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    induction n, hn using Nat.le_induction with
    | base => exact hN _ hi hi'
    | succ j hj ih =>
      by_cases he : a j = 0
      · rwa [step _ he]
      exact hN _ (by omega) he
  · obtain ⟨N,hN⟩ := eventually_atTop.mp (not_frequently.mp hinf)
    have he : partialSums A a N = sums A a := by
      refine tendsto_nhds_unique (tendsto_const_nhds (f := (atTop : Filter ℕ))) ?_
      apply (partial_tendsto hA hf).congr'
      filter_upwards [eventually_ge_atTop N] with n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ j hj ih => exact (step j (not_not.mp (hN j hj))).trans ih
    filter_upwards [eventually_ge_atTop N] with n hn
    induction n, hn using Nat.le_induction with
    | base => rwa [he]
    | succ j hj ih => rwa [step _ (not_not.mp (hN _ hj))]

/-- No rationality hypothesis on A and no external Diophantine input. -/
theorem independent_sparse (hA : 1 < A) (hf : (Set.range a).Finite)
    (ha : Detects a) (hs : Sparse a) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i => (sums A a i : ℂ)) :=
  independent_of_stable hA hf ha (stable_of_sparse hA hf hs)

end ReciprocalFloorSeries.Family
