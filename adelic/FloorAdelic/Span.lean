module

public import FloorAdelic.Cuts

/-! Constant rational coordinates in a basis that remains independent
when the window is enlarged. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Projection
open FloorRigidity FloorRigidity.Relation MvPolynomial Finset Filter
open scoped Classical

variable {A : Base} {J R s t r : ℕ} {T S : Set ℕ} {c : ℝ}
    {u v : ℕ → Fin t → ℤ} {z : ℕ → Fin r → ℤ}
attribute [local instance] cubicWeights

def Fixed (T : Set ℕ) (v : ℕ → Fin t → ℤ) (z : ℕ → Fin r → ℤ) :=
  ∃ (h : ℤ) (M : Fin t → Fin r → ℤ), h ≠ 0 ∧
    ∀ m ∈ T, ∀ a, h * v m a = ∑ j, z m j * M a j

def extendRow (e : Fin r → Fin t) (a : Fin t) : Fin (r+1) → Fin t := Fin.cons a e

theorem Fixed.of_relations {e : Fin r → Fin t} (ht : T.Infinite)
    (hz : IndependentOn A J T (fun m ↦ v m ∘ e))
    (h : ∀ a, ∃ d : Fin (r+1) → ℤ, d ≠ 0 ∧ ∀ m ∈ T,
      value A (J := J) (fun i ↦ C (d i)) (fun n ↦ v n ∘ extendRow e a) m = 0) :
    Fixed T v (fun m ↦ v m ∘ e) := by
  choose d hn he using h
  have h0 (a) : d a 0 ≠ 0 := by
    intro hh
    have hne : (fun i : Fin r ↦ (C (d a i.succ) : Form J)) ≠ 0 := by
      intro h
      apply hn a
      refine funext (Fin.cases hh fun i ↦ ?_)
      exact MvPolynomial.C_injective _ _ (by simpa using congrFun h i : (C (d a i.succ) : Form J) = C 0)
    apply ht
    refine (hz _ hne).subset fun m hm ↦ ⟨hm,?_⟩
    simpa only [value,weighted,extendRow,Fin.sum_univ_succ,Function.comp_apply,
      Fin.cons_succ,hh,map_zero,mul_zero,zero_add] using he a m hm
  let q (a) := ∏ b ∈ univ.erase a, d b 0
  refine ⟨∏ a, d a 0,fun a i ↦ q a * (-d a i.succ),prod_ne_zero_iff.mpr
    (fun a _ ↦ h0 a),?_⟩
  intro m hm a
  have ha : v m a * d a 0 + ∑ i, v m (e i) * d a i.succ = 0 := by
    have he' := he a m hm
    simp only [value,weighted,extendRow,Fin.sum_univ_succ,Function.comp_apply,
      Fin.cons_zero,Fin.cons_succ,evalZ,eval₂Hom_C,Int.coe_castRingHom] at he'
    exact_mod_cast he'
  rw [← prod_erase_mul _ _ (mem_univ a)]
  change q a * d a 0 * v m a = _
  rw [mul_assoc,mul_comm (d a 0),eq_neg_of_add_eq_zero_left ha,mul_neg,mul_sum,
    ← sum_neg_distrib]
  exact sum_congr rfl fun i _ ↦ by simp only [Function.comp_apply]; ring

theorem Fixed.represents (h : Fixed T v z) (A : Base) (J : ℕ) :
    ∃ (H : ℤ) (M : Fin t → Fin r → ℤ), H ≠ 0 ∧
      Expansion A T (C H : Form J) (fun a i ↦ C (M a i)) v z := by
  obtain ⟨H,M,hn,he⟩ := h
  refine ⟨H,M,hn,fun m hm ↦ ?_⟩
  simp only [atPower,value,weighted,evalZ,eval₂Hom_C,Int.coe_castRingHom]
  exact ⟨by exact_mod_cast hn,fun a ↦ by exact_mod_cast he m hm a⟩

set_option maxHeartbeats 800000 in
theorem fixed_after_gap {e : Fin r → Fin t} {W : ℕ → Fin t → Fin r → Form J}
    (ht : T.Infinite) (hc : Gap A (r+1) c R) (hb : Height A T u c)
    (hz : IndependentOn A J T (fun m ↦ v m ∘ e))
    (hu : Represents A T (W 0) u (fun m ↦ v m ∘ e))
    (hv : Represents A T (W R) v (fun m ↦ v m ∘ e))
    (hw : Steps R W) (hm : ∀ a j, Multiple R (W R a j)) :
    Fixed T v (fun m ↦ v m ∘ e) := by
  apply Fixed.of_relations ht hz
  intro a
  let b := extendRow e a
  let V := fun k ↦ W k ∘ b
  have hs : Steps R V := by
    intro k hk
    obtain ⟨i,d,hi,hz,hl⟩ := hw k hk
    exact ⟨i,d,hi,fun a ↦ hz (b a),fun a ↦ hl (b a)⟩
  have hh : Height A T (fun m ↦ u m ∘ b) c :=
    fun ε he ↦ (hb ε he).mono fun _ h hm i ↦ h hm (b i)
  obtain ⟨d,hd,he⟩ := descend_relation (W := V) ht hc hh hz (hu.rows b) hs
    (fun i ↦ hm (b i)) ((hu.rows b).dependent ht (Nat.lt_succ_self _))
  exact ⟨d,hd,(hv.rows b).vanish (g := fun i ↦ C (d i)) he⟩

end FloorAdelic.Projection
