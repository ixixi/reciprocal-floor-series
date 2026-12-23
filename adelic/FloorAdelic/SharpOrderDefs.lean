module

public import FloorAdelic.WindowTest

/-! Denominator clearing in a finite window of reciprocal variables. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open FloorRigidity FloorRigidity.Relation MvPolynomial Finset

/-- Evaluation identity for clearing a common denominator of degree D
in each variable. The unused coordinates of the form are free. -/
def ClearsForm {M : ℕ} (D : ℕ) (H : MvPolynomial (Fin M) ℤ) (F : Form M) : Prop :=
  ∀ x : Option (Fin (M+1)) → ℚ, (∀ i : Fin M, x (some i.castSucc) ≠ 0) →
    evalZ x F = (∏ i : Fin M, x (some i.castSucc) ^ D) *
      evalZ (fun i : Fin M ↦ (x (some i.castSucc))⁻¹) H

end FloorAdelic.Homogeneous
