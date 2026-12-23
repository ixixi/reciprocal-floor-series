module

public import FloorRigidity.FixedBridge
public import FloorRigidity.Separation
public import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-! Algebraic independence of the moving power and floors in a fixed
ternary window. All coordinates are sequences, viewed up to eventual
equality. This statement concerns the denominators before summation. -/

@[expose] public section
noncomputable section

open Filter MvPolynomial FloorRigidity

namespace FloorAdelic

attribute [local instance] Base.germAlgebra

/-- The first coordinate is A^(3^(n+1)). The remaining coordinates are
the next L floor denominators, beginning with the floor of that power. -/
def window (A : Base) (L n : ℕ) : Option (Fin L) → ℚ :=
  point (A.X (3^(n+1))) (fun j => (A.P (3^(n+1+j.val)) : ℚ))

theorem window_ne (A : Base) {L : ℕ} (P : MvPolynomial (Option (Fin L)) ℚ)
    (hp : P ≠ 0) : ∀ᶠ n in atTop, eval (window A L n) P ≠ 0 := by
  let d : Fin L → ℕ := fun j => 3^j.val
  have hd : Function.Injective d := by
    intro i j he
    apply Fin.ext
    exact (pow_right_strictMono₀ (by decide : 1 < (3:ℕ))).injective he
  have he := ScaleBoxes.fixedNonvanishing A.scaleBoxes d hd (fun j => by
    dsimp [d]; positivity) P.totalDegree (fun _ => P) (fun _ => hp) (fun _ => le_rfl)
    (fun _ => tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have ht : Tendsto (fun n : ℕ => (3:ℕ)^(n+1)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 3)).comp
      (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually he] with n hn
  simpa only [window, d, Base.P, Base.X, pow_add (3:ℕ) (n+1), pow_mul] using hn

/-- A polynomial in sequence germs is evaluated pointwise. -/
private theorem eval_window (A : Base) {L : ℕ} (l : Filter ℕ)
    (P : MvPolynomial (Option (Fin L)) ℚ) :
    aeval (fun j => ((fun n => window A L n j) : Germ l ℚ)) P =
      ((fun n => eval (window A L n) P) : Germ l ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C, eval_C]
    rw [Algebra.algebraMap_eq_smul_one]
    change ((fun _ : ℕ => c * (1 : ℚ)) : Germ l ℚ) = _
    simp
  | add p q hp hq =>
    simp only [map_add, hp, hq]
    rfl
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, eval_X, hp]
    rfl

/-- Every filter tending to infinity is allowed, including restriction to
any infinite subsequence. No genericity hypothesis on the floors is needed. -/
theorem window_independent (A : Base) (L : ℕ) {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) :
    AlgebraicIndependent ℚ (fun j => ((fun n => window A L n j) : Germ l ℚ)) := by
  rw [algebraicIndependent_iff]
  intro P hP
  rw [eval_window] at hP
  by_contra hp
  have he : ∀ᶠ n in l, eval (window A L n) P = 0 :=
    Germ.coe_eq.mp (hP.trans Germ.coe_zero.symm)
  obtain ⟨_,hz,hn⟩ := (he.and ((window_ne A P hp).filter_mono hl)).exists
  exact hn hz

end FloorAdelic
