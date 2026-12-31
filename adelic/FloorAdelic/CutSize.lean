module

public import FloorAdelic.CutSequence

/-! Uniform size estimates for the ordered products in Section 5. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Homogeneous

open Finset FloorRigidity Filter Real
open ReciprocalFloorSeries ReciprocalFloorSeries.Bounds ReciprocalFloorSeries.Family
open scoped Classical

variable {r D t : ℕ} {S : Set (Fin r → ℚ)} {d : ℚ}

theorem denominator_le (A : Base) (n : ℕ) :
    ((∏ m ∈ range n, floorAt A m : ℤ) : ℝ) ≤ √(height (base A) n) := by
  refine le_sqrt_of_sq_le ?_
  induction n with
  | zero => simpa using height_one (base_gt A) 0
  | succ n ih =>
    rw [prod_range_succ, Int.cast_mul, mul_pow, Window.height_add, pow_one]
    have hf : (0 : ℝ) ≤ floorAt A n := by exact_mod_cast (floor_pos A n).le
    have hx := (height_one (base_gt A) n).trans' zero_le_one
    exact (mul_le_mul ih (pow_le_pow_left₀ hf (floor_le A n) 2) (sq_nonneg _) hx).trans_eq
      (by ring)

/-- The bound is uniform in the word, including its length. -/
theorem uniform_partial (A : Base) (hS : S.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (a : ℕ → Fin r → ℚ), (∀ j < n, a j ∈ S) →
      ∀ i, |partialSums (base A) a n i| ≤ C := by
  let := hS.fintype
  let g (p : S × Fin r) := |(p.1.val p.2 : ℝ)|
  obtain ⟨B,hB⟩ := (Set.finite_range g).bddAbove
  let f := weight (base A)
  have hf (j) : 0 ≤ f j := by unfold f weight; positivity
  have hs : Summable f := weight_summable (base_gt A)
  refine ⟨|B| * ∑' j, f j, mul_nonneg (abs_nonneg _) (tsum_nonneg hf), ?_⟩
  intro n a ha i
  refine (abs_sum_le_sum_abs (fun j ↦ (a j i : ℝ) * f j) (range n)).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (range n) (fun j _ ↦ hf j))
    (abs_nonneg B))
  rw [mul_sum]
  apply sum_le_sum
  intro j hj
  rw [abs_mul, abs_of_nonneg (hf j)]
  exact mul_le_mul_of_nonneg_right
    ((hB (Set.mem_range_self (f := g) (⟨a j, ha j (mem_range.mp hj)⟩,i))).trans
      (le_abs_self B)) (hf j)

/-- Both q_n^D and the absolute value of every ordered product are
at most X_n^(D/2 + ε), eventually for all words simultaneously. -/
theorem half_growth (A : Base) (e : Fin t ≃ Word r D)
    (hS : S.Finite) (hd : Integral S d) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : ℕ → ℕ → Fin r → ℚ, (∀ j < n, a n j ∈ S) →
      ((∏ m ∈ range n, floorAt A m : ℤ) : ℝ)^D ≤
        height (base A) n ^ ((D:ℝ)/2 + ε) ∧
      ∀ i, |(coordinates A e d a n i : ℝ)| ≤ height (base A) n ^ ((D:ℝ)/2 + ε) := by
  obtain ⟨B,hB,hb⟩ := uniform_partial A hS
  let C := 1 + |(d : ℝ)| * B
  have hc : 1 ≤ C := le_add_of_nonneg_right (mul_nonneg (abs_nonneg _) hB)
  filter_upwards [((tendsto_rpow_atTop he).comp (height_tendsto (base_gt A))).eventually
    (eventually_ge_atTop (C^D))] with n hn
  intro a ha
  let x := height (base A) n
  let q : ℝ := ((∏ m ∈ range n, floorAt A m : ℤ) : ℝ)
  have hx : 0 < x := zero_lt_one.trans_le (height_one (base_gt A) n)
  have hq : 0 ≤ q := by
    unfold q
    exact_mod_cast (Finset.prod_nonneg fun i _ ↦ (floor_pos A i).le)
  have hqc : q ≤ √x * C := (denominator_le A n).trans (le_mul_of_one_le_right (sqrt_nonneg x) hc)
  have h : (√x * C)^D ≤ x ^ ((D:ℝ)/2 + ε) := by
    rw [mul_pow,Real.rpow_add hx,Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx.le,
      show (1:ℝ)/2*D = D/2 by ring]
    exact mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hx.le _)
  refine ⟨(pow_le_pow_left₀ hq hqc D).trans h,fun i ↦ ?_⟩
  rw [coordinates_eq hd ha,Finset.abs_prod]
  refine le_trans ?_ h
  rw [← show (∏ _ : Fin D, √x * C) = (√x * C)^D by simp]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) ?_
  intro j _
  rw [abs_mul, abs_of_nonneg hq]
  apply mul_le_mul (denominator_le A n) _ (abs_nonneg _) (sqrt_nonneg _)
  cases e i j with
  | none => simpa [point] using hc
  | some k =>
    rw [point,abs_mul]
    exact (mul_le_mul_of_nonneg_left (hb n (a n) ha k) (abs_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one)

end FloorAdelic.Homogeneous
