module

public import FloorAdelic.Ternary

/-! Corollary 2.2 with arbitrary distinct positive exponents,
including families without the exponent one. -/

@[expose] public section
noncomputable section
namespace FloorAdelic
open Filter MvPolynomial FloorRigidity
attribute [local instance] Base.germAlgebra

variable {k : ℕ} {d : Fin k → ℕ}

/-- Nonvanishing on the full sequence of powers indexed by m. -/
theorem powers_ne (A : Base) (hd : Function.Injective d) (hp : ∀ i, 0 < d i)
    (P : MvPolynomial (Option (Fin k)) ℚ) (hne : P ≠ 0) :
    ∀ᶠ m in atTop, eval (FixedBridge.values A d m) P ≠ 0 :=
  ScaleBoxes.fixedNonvanishing A.scaleBoxes d hd hp P.totalDegree
    (fun _ ↦ P) (fun _ ↦ hne) (fun _ ↦ le_rfl)
    (fun _ ↦ tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

theorem powers_eval (A : Base) (d : Fin k → ℕ) (l : Filter ℕ)
    (P : MvPolynomial (Option (Fin k)) ℚ) :
    aeval (fun i ↦ ((fun m ↦ FixedBridge.values A d m i) : Germ l ℚ)) P =
      ((fun m ↦ eval (FixedBridge.values A d m) P) : Germ l ℚ) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp only [aeval_C,eval_C]
    rw [Algebra.algebraMap_eq_smul_one]
    change ((fun _ : ℕ ↦ c * (1 : ℚ)) : Germ l ℚ) = _
    simp
  | add p q h₁ h₂ => simp only [map_add,h₁,h₂]; rfl
  | mul_X p i h => simp only [map_mul,aeval_X,eval_X,h]; rfl

/-- Any infinite subsequence is allowed, by taking the tail filter on it. -/
theorem powers_independent (A : Base) (hd : Function.Injective d) (hp : ∀ i, 0 < d i)
    {l : Filter ℕ} [l.NeBot] (hl : l ≤ atTop) :
    AlgebraicIndependent ℚ (fun i ↦ ((fun m ↦ FixedBridge.values A d m i) : Germ l ℚ)) := by
  rw [algebraicIndependent_iff]
  intro P he
  rw [powers_eval] at he
  by_contra hne
  have hz : ∀ᶠ m in l, eval (FixedBridge.values A d m) P = 0 :=
    Germ.coe_eq.mp (he.trans Germ.coe_zero.symm)
  obtain ⟨_,h₁,h₂⟩ := (hz.and ((powers_ne A hd hp P hne).filter_mono hl)).exists
  exact h₂ h₁

end FloorAdelic
