module

public import FloorAdelic.Digits

/-! Lemma 3.1 over ℚ[u₀,…,u_{L-1}] with the poles X^(3^j) - u_j.
This version keeps the original rational letters and the signs of the paper. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Approx.Rational
open Polynomial ReciprocalFloorSeries.Window

abbrev Coeff (L : ℕ) := MvPolynomial (Fin L) ℚ

def split (L : ℕ) : Coeff (L+1) ≃ₐ[ℚ] (Coeff L)[X] :=
  MvPolynomial.finSuccEquiv ℚ L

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
  u := MvPolynomial.X 0
  retract := by
    intro p
    change eval 0 (split L (up L p)) = _
    rw [split_up,eval_C]
  at_zero := by
    change eval 0 (split L (MvPolynomial.X 0)) = _
    rw [split,MvPolynomial.finSuccEquiv_X_zero,eval_X]
  fresh := by
    intro p hp he
    have e : (split L).toRingHom.comp (up L) = C := RingHom.ext (split_up L)
    have h := congrArg (split L).toRingHom he
    rw [map_zero,← eval_map_apply,cube_apply,Polynomial.map_map,e,
      show (split L).toRingHom (MvPolynomial.X 0) = X from MvPolynomial.finSuccEquiv_X_zero,
      eval_map] at h
    change (expand (Coeff L) 3 p).comp X = 0 at h
    exact hp ((expand_eq_zero (by decide : 0 < 3)).mp (comp_X.symm.trans h))

def den : (L : ℕ) → (Coeff L)[X]
  | 0 => 1
  | L+1 => bot (cube (up L) (den L)) (extn L).u

def num : (L : ℕ) → (ℕ → ℚ) → (Coeff L)[X]
  | 0, _ => 0
  | L+1, a => top (cube (up L) (num L (fun j ↦ a (j+1)))) (cube (up L) (den L))
      (extn L).u (MvPolynomial.C (a 0))

def factor {L : ℕ} (i : Fin L) : (Coeff L)[X] :=
  X ^ (3 ^ i.val : ℕ) - C (MvPolynomial.X i)

theorem factor_zero (L : ℕ) : factor (0 : Fin (L+1)) = pole (extn L).u := by
  simp [factor,pole,extn]

theorem factor_succ {L : ℕ} (i : Fin L) :
    factor i.succ = cube (up L) (factor i) := by
  rw [factor,factor,map_sub,map_pow,cube_X,cube_C,up_X,Fin.val_succ,pow_succ',pow_mul]

theorem den_eq (L : ℕ) : den L = ∏ i : Fin L, factor i := by
  induction L with
  | zero => simp [den]
  | succ L ih =>
    rw [den,bot,ih,map_prod,Fin.prod_univ_succ,factor_zero]
    simp only [factor_succ]

theorem up_C (L : ℕ) (a : ℚ) : up L (MvPolynomial.C a) = MvPolynomial.C a := by
  apply (split L).injective
  rw [split_up]
  exact ((split L).commutes a).symm

/-- The cleared numerator retains every pole, including at zero letters. -/
theorem num_eq (L : ℕ) (a : ℕ → ℚ) :
    num L a = ∑ i : Fin L, C (MvPolynomial.C (a i.val)) *
      ∏ j : Fin L, if j = i then 1 else factor j := by
  induction L generalizing a with
  | zero => simp [num]
  | succ L ih =>
    rw [num,top,ih,den_eq,map_prod,map_sum,Fin.sum_univ_succ,Fin.prod_univ_succ,add_comm (pole _ * _)]
    simp only [ite_true,Fin.succ_ne_zero,ite_false,one_mul,factor_succ,Fin.val_zero]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fin.prod_univ_succ,map_mul,cube_C,up_C,map_prod,factor_zero]
    simp only [(Fin.succ_ne_zero i).symm,ite_false,Fin.succ_inj,Fin.val_succ,apply_ite (cube _),
      map_one,factor_succ]
    ring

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

theorem num_low (L : ℕ) (a : ℕ → ℚ) : Low (num L a) 1 (size L) := by
  induction L generalizing a with
  | zero => exact Low.zero
  | succ L ih =>
    have hw : Low (den L) 0 (size L) := fun _ ↦ (den_info L).2.le
    rw [num,size,top]
    exact ((((ih _).cube_bound (up L)).pole_mul _).weaken (by omega)).add
      (((hw.cube_bound _).const _).weaken (by omega))

theorem normal {a : ℕ → ℚ} {L : ℕ} {b : ℝ}
    (hb : b ∈ digits a L) :
    ∃ h : ℕ, |b| = (h:ℝ) ∧ Nonempty (Frame (num L a) (den L) (size L) h) := by
  induction L generalizing b a with
  | zero =>
    have he : b = 0 := hb
    exact ⟨0,by simp [he],⟨start (num_low _ _) (fun _ ↦ (den_info _).2.le)⟩⟩
  | succ L ih =>
    obtain ⟨z,hz,he⟩ := peel hb
    obtain ⟨h,hh,⟨g⟩⟩ := ih (a := fun j ↦ a (j+1)) hz
    have step (j : ℕ) (hj : Advance h j (MvPolynomial.C (a 0) : Coeff (L+1))) :
        Nonempty (Frame (num (L+1) a) (den (L+1)) (size (L+1)) j) :=
      advance (extn L) g (den_info L).1 (den_info L).2 (num_low L _) hj
    rcases he with rfl|⟨ha,he⟩
    · exact ⟨3*h,by rw [abs_mul,hh]; norm_num, step _ (Or.inl rfl)⟩
    have hc : (MvPolynomial.C (a 0) : Coeff (L+1)) ≠ 0 := by
      exact fun he ↦ ha (MvPolynomial.C_injective _ _ (by rw [he,map_zero]))
    rcases signed_abs hh he with ht|⟨hp,ht⟩
    · exact ⟨3*h+1,ht,step _ (Or.inr ⟨hc,Or.inl rfl⟩)⟩
    · exact ⟨3*h-1,ht,step _ (Or.inr ⟨hc,Or.inr (by omega)⟩)⟩

/-- Both degree conclusions, together with the full frame at h. -/
theorem rows {a : ℕ → ℚ} {L h : ℕ} (hb : (h : ℝ) ∈ digits a L) :
    ∃ f : Frame (num L a) (den L) (size L) h,
      f.q ≠ 0 ∧ f.q.natDegree = h ∧ (0 < h → f.r ≠ 0) := by
  obtain ⟨j,hj,⟨f⟩⟩ := normal hb
  rw [abs_of_nonneg (Nat.cast_nonneg _)] at hj
  obtain rfl : h = j := by exact_mod_cast hj
  obtain ⟨hn,hd⟩ := f.exact_degree (den_info L).1 (den_info L).2
  exact ⟨f,hn,hd,f.second_ne (den_info L).1 (den_info L).2⟩

end FloorAdelic.Approx.Rational
