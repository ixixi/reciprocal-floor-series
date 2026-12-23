module

public import FloorAdelic.Span

/-! Passing constant coordinates forward through a fixed block. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Projection
open FloorRigidity FloorRigidity.Relation MvPolynomial Finset Filter
open scoped Classical

variable {A : Base} {J R t r s : ℕ} {T S : Set ℕ} {c : ℝ}
    {v : ℕ → Fin t → ℤ} {z : ℕ → Fin r → ℤ}
attribute [local instance] cubicWeights

def move (R m : ℕ) := m * 3^R

theorem move_inj (R : ℕ) : Function.Injective (move R) :=
  fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right (by positivity : 0 < (3:ℕ)^R) h

theorem lift_value (A : Base) (R : ℕ) (g : Fin t → Form J) (v : ℕ → Fin t → ℤ) (m : ℕ) :
    value A (fun i ↦ liftWindow J R (g i)) (v ∘ move R) m =
      value A g v (move R m) := by
  unfold value weighted
  exact sum_congr rfl fun i _ ↦ congrArg (fun x : ℚ ↦ (v (move R m) i : ℚ) * x)
    (eval_lift A R m (g i))

theorem forward_fixed {W : Fin t → Fin r → Form (J+R)}
    (ht : T.Infinite) (hz : IndependentOn A (J+R) T z)
    (hv : Represents A T W (v ∘ move R) z)
    (hw : ∀ i, ¬past R i → ∀ a j, pderiv i (W a j) = 0)
    {e : Fin s → Fin t}
    (he : IndependentOn A J (move R '' T) (fun m ↦ v m ∘ e))
    {H : Form J} {M : Fin t → Fin s → Form J}
    (hm : Expansion A (move R '' T) H M v (fun m ↦ v m ∘ e)) :
    Fixed (move R '' T) v (fun m ↦ v m ∘ e) := by
  have hi := ht.image (move_inj R).injOn
  apply Fixed.of_relations hi he
  intro a
  let b := extendRow e a
  have hd := (hm.represents.rows b).dependent hi (Nat.lt_succ_self s)
  unfold IndependentOn at hd
  push Not at hd
  obtain ⟨g,hg,hg'⟩ := hd
  let U := {m ∈ T | value A g (fun n ↦ v n ∘ b) (move R m) = 0}
  have hu : U.Infinite := by
    intro h
    apply hg'
    refine (h.image (move R)).subset ?_
    rintro _ ⟨⟨m,hmem,rfl⟩,hw⟩
    exact ⟨m,⟨hmem,hw⟩,rfl⟩
  let f := fun i ↦ liftWindow J R (g i)
  have hf : f ≠ 0 := by
    intro h
    exact hg (funext fun i ↦ Classical.byContradiction fun hi ↦ lift_ne A hi R (congrFun h i))
  have hv' := hv.rows b
  have hrel : ∀ j, ∑ i, W (b i) j * f i = 0 := by
    apply hv'.elim hz hu (fun _ h ↦ h.1)
    intro m hh
    exact (lift_value A R g (fun n ↦ v n ∘ b) m).trans hh.2
  obtain ⟨d,hd,hd'⟩ := disjoint_row
    (W := W ∘ b) (U := past R) (fun i h k ↦ hw i h (b k))
    (fun i h k ↦ lift_clear (g k) R i h) hf hrel
  refine ⟨d,hd,?_⟩
  rintro _ ⟨m,hmem,rfl⟩
  rw [← lift_value A R _ _ m]
  have hC (i) : liftWindow J R (C (d i)) = C (d i) :=
    DFunLike.congr_fun (RingHom.ext_int ((liftWindow J R).comp C) C) (d i)
  simp only [hC]
  exact hv'.vanish (g := fun i ↦ C (d i)) hd' m hmem

theorem forward_basis {W : Fin t → Fin r → Form (J+R)}
    (ht : T.Infinite) (hz : IndependentOn A (J+R) T z)
    (hv : Represents A T W (v ∘ move R) z)
    (hw : ∀ i, ¬past R i → ∀ a j, pderiv i (W a j) = 0) :
    ∃ (S : Set ℕ) (s : ℕ) (e : Fin s → Fin t), S ⊆ move R '' T ∧ S.Infinite ∧ s ≤ t ∧
      IndependentOn A J S (fun m ↦ v m ∘ e) ∧ Fixed S v (fun m ↦ v m ∘ e) := by
  obtain ⟨S,s,e,H,M,hs,hi,hle,he,hm⟩ := compress A J (ht.image (move_inj R).injOn) v
  let U := {m ∈ T | move R m ∈ S}
  have hu : move R '' U = S := by
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨m,h,rfl⟩
      exact h.2
    intro m h
    obtain ⟨n,hn,rfl⟩ := hs h
    exact ⟨n,⟨hn,h⟩,rfl⟩
  have hti : U.Infinite := fun h ↦ hi (hu ▸ h.image (move R))
  have hsub : U ⊆ T := fun _ h ↦ h.1
  refine ⟨S,s,e,hs,hi,hle,he,?_⟩
  rw [← hu] at he hm ⊢
  exact forward_fixed hti (hz.mono hsub) (hv.mono hsub) hw he hm

end FloorAdelic.Projection
