module

public import FloorAdelic.Steps
public import ReciprocalFloorSeries.Upper

/-! A polynomial approximation for every positive signed digit sum.
The order of the variables agrees with the order in the finite block. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Approx

open Polynomial ReciprocalFloorSeries.Window

abbrev Coeff (L : ℕ) := MvPolynomial (Fin L) ℤ

def split (L : ℕ) : Coeff (L+1) ≃ₐ[ℤ] (Coeff L)[X] :=
  MvPolynomial.finSuccEquiv ℤ L

def up (L : ℕ) : Coeff L →+* Coeff (L+1) := (split L).symm.toRingHom.comp C

theorem split_up (L : ℕ) (p : Coeff L) : split L (up L p) = C p :=
  (split L).apply_symm_apply _

theorem up_X (L : ℕ) (j : Fin L) :
    up L (MvPolynomial.X j) = MvPolynomial.X j.succ := by
  apply (split L).injective
  rw [split_up,split,MvPolynomial.finSuccEquiv_X_succ]

def extn (L : ℕ) : Extension (Coeff L) (Coeff (L+1)) where
  e := up L
  π := (evalRingHom 0).comp (split L).toRingHom
  u := -MvPolynomial.X 0
  retract := by
    intro p
    change eval 0 (split L (up L p)) = _
    rw [split_up,eval_C]
  at_zero := by
    change eval 0 (split L (-MvPolynomial.X 0)) = _
    rw [map_neg, split,MvPolynomial.finSuccEquiv_X_zero,eval_neg,eval_X,neg_zero]
  fresh := by
    intro p hp he
    have e : (split L).toRingHom.comp (up L) = C := RingHom.ext (split_up L)
    have h := congrArg (split L).toRingHom he
    rw [map_zero,← eval_map_apply,cube_apply,Polynomial.map_map,e,map_neg,
      show (split L).toRingHom (MvPolynomial.X 0) = X from MvPolynomial.finSuccEquiv_X_zero,
      eval_map] at h
    change (expand (Coeff L) 3 p).comp (-X) = 0 at h
    exact hp ((expand_eq_zero (by decide : 0 < 3)).mp (comp_neg_X_eq_zero_iff.mp h))

def size : ℕ → ℕ
  | 0 => 0
  | L+1 => 3*size L + 1

def den : (L : ℕ) → (Coeff L)[X]
  | 0 => 1
  | L+1 => bot (cube (up L) (den L)) (extn L).u

def num : (L : ℕ) → (ℕ → ℤ) → (Coeff L)[X]
  | 0, _ => 0
  | L+1, a => top (cube (up L) (num L (fun j ↦ a (j+1)))) (cube (up L) (den L))
      (extn L).u (a 0)

theorem den_info (L : ℕ) : den L ≠ 0 ∧ (den L).natDegree = size L := by
  induction L with
  | zero => simp [den,size]
  | succ L ih =>
    have hi : Function.Injective (up L) := (extn L).inj
    have hn : cube (up L) (den L) ≠ 0 := by
      rw [cube_apply]
      exact (map_ne_zero_iff (mapRingHom (up L)) (Polynomial.map_injective _ hi)).mpr
        ((expand_ne_zero (by decide : 0 < 3)).mpr ih.1)
    rw [den,bot,size]
    exact ⟨mul_ne_zero (pole_ne _) hn,by
      rw [natDegree_mul (pole_ne _) hn, pole,natDegree_X_sub_C,cube_apply,
        natDegree_map_eq_of_injective hi,natDegree_expand,ih.2]
      omega⟩

theorem num_low (L : ℕ) (a : ℕ → ℤ) : Low (num L a) 1 (size L) := by
  induction L generalizing a with
  | zero => exact Low.zero
  | succ L ih =>
    have hw : Low (den L) 0 (size L) := fun _ ↦ (den_info L).2.le
    rw [num,size,top]
    exact ((((ih _).cube_bound (up L)).pole_mul _).weaken (by omega)).add
      (((hw.cube_bound _).const _).weaken (by omega))

/-- Remove the lowest digit first, reversing the direction used by
the set-valued recursion in the series library. -/
theorem peel {a : ℕ → ℚ} {L : ℕ} {b : ℝ} (hb : b ∈ digits a (L+1)) :
    ∃ z ∈ digits (fun j ↦ a (j+1)) L,
      b = 3*z ∨ (a 0 ≠ 0 ∧ (b = 3*z+1 ∨ b = 3*z-1)) := by
  induction L generalizing b with
  | zero =>
    simp only [digits,Set.mem_union,Set.mem_singleton_iff,Set.mem_ofPred_eq,pow_zero] at hb
    refine ⟨0,rfl,?_⟩
    rcases hb with h | ⟨ha,h|h⟩
    · left; linarith
    · exact Or.inr ⟨ha,Or.inl (by linarith)⟩
    · exact Or.inr ⟨ha,Or.inr (by linarith)⟩
  | succ L ih =>
    rw [digits] at hb
    rcases hb with hb|⟨ha,hb|hb⟩
    · obtain ⟨z,hz,he⟩ := ih hb
      exact ⟨z,Or.inl hz,he⟩
    · obtain ⟨z,hz,he⟩ := ih hb
      refine ⟨z+3^L,Or.inr ⟨ha,Or.inl (by simpa using hz)⟩,?_⟩
      rw [pow_succ] at he
      rcases he with he|⟨ha,he|he⟩
      · left; linarith
      · exact Or.inr ⟨ha,Or.inl (by linarith)⟩
      · exact Or.inr ⟨ha,Or.inr (by linarith)⟩
    · obtain ⟨z,hz,he⟩ := ih hb
      refine ⟨z-3^L,Or.inr ⟨ha,Or.inr (by simpa using hz)⟩,?_⟩
      rw [pow_succ] at he
      rcases he with he|⟨ha,he|he⟩
      · left; linarith
      · exact Or.inr ⟨ha,Or.inl (by linarith)⟩
      · exact Or.inr ⟨ha,Or.inr (by linarith)⟩


theorem signed_abs {b z : ℝ} {h : ℕ} (hz : |z| = (h:ℝ))
    (he : b = 3*z+1 ∨ b = 3*z-1) :
    |b| = (↑(3*h+1 : ℕ) : ℝ) ∨ (0 < h ∧ |b| = (↑(3*h-1 : ℕ) : ℝ)) := by
  by_cases hh : h = 0
  · subst h
    simp at hz
    rcases he with rfl|rfl <;> simp [hz]
  have hp : 0 < h := Nat.pos_of_ne_zero hh
  have hp' : (1 : ℝ) ≤ h := by exact_mod_cast hp
  rw [Nat.cast_sub (by omega : 1 ≤ 3*h)]
  push_cast
  rcases le_total 0 z with h0|h0
  · rw [abs_of_nonneg h0] at hz
    rcases he with rfl|rfl
    · left; rw [abs_of_nonneg (by linarith),hz]
    · right; exact ⟨hp, by rw [abs_of_nonneg (by linarith),hz]⟩
  · rw [abs_of_nonpos h0] at hz
    rcases he with rfl|rfl
    · right; exact ⟨hp, by rw [abs_of_nonpos (by linarith)]; linarith⟩
    · left; rw [abs_of_nonpos (by linarith)]; linarith

theorem normal {a : ℕ → ℤ} {L : ℕ} {b : ℝ}
    (hb : b ∈ digits (fun j ↦ (a j : ℚ)) L) :
    ∃ h : ℕ, |b| = (h:ℝ) ∧ Nonempty (Frame (num L a) (den L) (size L) h) := by
  induction L generalizing b a with
  | zero =>
    have he : b = 0 := hb
    exact ⟨0,by simp [he],⟨start (num_low _ _) (fun _ ↦ (den_info _).2.le)⟩⟩
  | succ L ih =>
    obtain ⟨z,hz,he⟩ := peel hb
    obtain ⟨h,hh,⟨g⟩⟩ := ih (a := fun j ↦ a (j+1)) hz
    have step (j : ℕ) (hj : Advance h j (a 0 : Coeff (L+1))) :
        Nonempty (Frame (num (L+1) a) (den (L+1)) (size (L+1)) j) :=
      advance (extn L) g (den_info L).1 (den_info L).2 (num_low L _) hj
    rcases he with rfl|⟨ha,he⟩
    · exact ⟨3*h,by rw [abs_mul,hh]; norm_num, step _ (Or.inl rfl)⟩
    have hc : (a 0 : Coeff (L+1)) ≠ 0 := by
      intro h0
      have e := congrArg (MvPolynomial.eval (fun _ ↦ (0:ℤ))) h0
      simp only [map_intCast,Int.cast_id,map_zero] at e
      exact ha (by simp [e])
    rcases signed_abs hh he with ht|⟨hp,ht⟩
    · exact ⟨3*h+1,ht,step _ (Or.inr ⟨hc,Or.inl rfl⟩)⟩
    · exact ⟨3*h-1,ht,step _ (Or.inr ⟨hc,Or.inr (by omega)⟩)⟩

end FloorAdelic.Approx
