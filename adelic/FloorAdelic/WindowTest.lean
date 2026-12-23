module

public import FloorAdelic.Chain

/-! The test at the far end of a window excludes every nonzero
initial value in a fixed system of rational coordinates. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Projection MvPolynomial Finset FloorRigidity FloorRigidity.Relation Filter Real
open scoped Classical
attribute [local instance] cubicWeights

variable {r D t s J k L : ℕ} {e : Fin t ≃ Word r D} {A : Base}
  {T : Set ℕ} {c : ℕ → Fin r → ℤ} {v : ℕ → ℕ → Option (Fin r) → ℤ}
  {z : ℕ → Fin s → ℤ}

def cost (D k : ℕ) := ∑ i ∈ range k, D * 3^i

theorem top_fwd (e : Fin t ≃ Word r D) (c : ℕ → Fin r → ℤ)
    (M : Fin t → Fin s → ℤ) (hl : L ≤ J+1) (a j) :
    TopTerm none (cost D L) (shift J 1
      (fwd e c (fun a i ↦ C (M a i)) L a j)) (C (M a j)) := by
  induction L generalizing a j with
  | zero =>
    simp only [fwd,Relation.shift_C,cost,range_zero,sum_empty]
    exact TopTerm.self (by rw [degreeOf_C])
  | succ k ih =>
    let W := fwd e c (fun a i ↦ (C (M a i) : Form J)) k
    have he : shift J 1 (fwd e c (fun a i ↦ C (M a i)) (k+1) a j) =
        act e (shift J 1 (Y J k)) (c k) (fun b i ↦ shift J 1 (W b i)) a j := by
      have hentry (b l : Option (Fin r)) :
          shift J 1 (entry (Y J k) (c k) b l) =
            entry (shift J 1 (Y J k)) (c k) b l := by
        cases b <;> cases l <;> simp only [entry,entry.pointInt,map_add,apply_ite (shift J 1),
          map_zero,map_intCast]
      simp only [W,fwd,act,step,tensor,map_sum,map_mul,map_prod,hentry]
    have hp : TopTerm none (3^k) (shift J 1 (Y J k)) 1 := by
      rw [Y,dite_eq_left (show k < J+1 from hl),Relation.shift_X]
      change TopTerm none (3^k)
        (X (some ⟨k,hl⟩) + C 1 * (X none : Form J) ^ (3^k)) 1
      rw [map_one,one_mul,add_comm (X _)]
      have hx : Low none (3^k) (X (some ⟨k,hl⟩) : Form J) :=
        Or.inr (by rw [degreeOf_X_of_ne (by simp)]; positivity)
      simpa only [add_zero] using (TopTerm.power none (3^k)).add (TopTerm.small hx)
    rw [he,show cost D (k+1) = D*3^k + cost D k by rw [cost,sum_range_succ,add_comm]; rfl]
    exact top_act hp (by positivity) _ (fun b i ↦ ih (Nat.le_of_succ_le hl) b i) a j

def readRow (a : Fin t → ℤ) (W : Fin t → Fin s → Form J) (j : Fin s) : Form J :=
  ∑ i, C (a i) * W i j

theorem read_top (e : Fin t ≃ Word r D) (c : ℕ → Fin r → ℤ)
    (M : Fin t → Fin s → ℤ) (hl : L ≤ J+1) (a : Fin t → ℤ) (j : Fin s) :
    TopTerm none (cost D L) (shift J 1 (readRow a
      (fwd e c (fun a i ↦ C (M a i)) L) j)) (C (∑ i, a i * M i j)) := by
  simp only [readRow,map_sum,map_mul,Relation.shift_C]
  apply TopTerm.sum
  intro i _
  simpa only [zero_add] using
    (TopTerm.self (degreeOf_C (R := ℤ) (a i) (none : Option (Fin (J+1))))).mul
      (top_fwd e c M hl i j)

theorem read_value (A : Base) (a : Fin t → ℤ) (W : Fin t → Fin s → Form J)
    (z : ℕ → Fin s → ℤ) (m : ℕ) :
    value A (readRow a W) z m = ∑ i, (a i : ℚ) * value A (W i) z m := by
  simp only [value,weighted,readRow,map_sum,map_mul,evalZ,eval₂Hom_C,
    Int.coe_castRingHom,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

theorem window_test (hc : Chain A T L c v) (hl : L ≤ J+1) (ht : T.Infinite)
    (hz : IndependentOn A J T z) (hf : Fixed T (stage e v 0) z)
    {b : ℝ} (hb : Height A T z b) (a : Fin t → ℤ)
    (hn : ∀ m ∈ T, ∑ i, a i * stage e v 0 m i ≠ 0)
    {K : ℝ} (hs : ∀ m ∈ T, |((∑ i, a i * stage e v L m i : ℤ) : ℝ)| ≤
      K * exp (((cost D L:ℝ) + b - 3^L) * rate A * m)) :
    (3:ℝ)^L - 1 ≤ s * b := by
  obtain ⟨d,M,hd,hm⟩ := hf
  let W := fun a i ↦ (C (M a i) : Form J)
  have hw (m) (h : m ∈ T) (i) : (d:ℚ) * stage e v 0 m i = value A (W i) z m := by
    simp only [value,weighted,W,evalZ,eval₂Hom_C,Int.coe_castRingHom]
    exact_mod_cast hm m h i
  obtain ⟨j,hj⟩ : ∃ j, ∑ i, a i * M i j ≠ 0 := by
    by_contra! h
    obtain ⟨m,hmem⟩ := ht.nonempty
    apply mul_ne_zero hd (hn m hmem)
    rw [mul_sum]
    simp only [mul_left_comm d (a _),hm m hmem,mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro j _
    simp only [mul_left_comm (a _) (z m j),← mul_sum,h,mul_zero]
  let g := readRow a (fwd e c W L)
  have hg (m) (h : m ∈ T) : (value A g z m : ℝ) =
      d * ((∑ i, a i * stage e v L m i : ℤ) : ℝ) := by
    rw [show g = _ from rfl,read_value]
    simp only [← fwd_value hc hl h (hw m h) le_rfl]
    push_cast
    rw [mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  refine gain_bound (g := g) ht hz hb (i := j) hj (read_top e c M hl a j).low ?_
  have hx : Tendsto (fun m : ℕ ↦ exp (rate A * m)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop A.rate_pos)
  filter_upwards [hx.eventually (eventually_ge_atTop (|(d:ℝ)| * K))] with m h hmem
  rw [hg m hmem,abs_mul]
  refine (mul_le_mul_of_nonneg_left (hs m hmem) (abs_nonneg _)).trans ?_
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  exact le_of_eq (by ring)

end FloorAdelic.Homogeneous
