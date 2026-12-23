module

public import FloorAdelic.Action

/-! The two directions of a fixed word of translations. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Projection MvPolynomial Finset FloorRigidity FloorRigidity.Relation
open scoped Classical
attribute [local instance] cubicWeights

variable {r D t s J k L : ℕ} {e : Fin t ≃ Word r D} {A : Base}
  {T : Set ℕ} {c : ℕ → Fin r → ℤ} {v : ℕ → ℕ → Option (Fin r) → ℤ}
  {z : ℕ → Fin s → ℤ}

def stage (e : Fin t ≃ Word r D) (v : ℕ → ℕ → Option (Fin r) → ℤ)
    (k m : ℕ) := state e (v k m)

def denom (A : Base) (k m : ℕ) := ⌊A.X (move k m)⌋

def Chain (A : Base) (T : Set ℕ) (L : ℕ) (c : ℕ → Fin r → ℤ)
    (v : ℕ → ℕ → Option (Fin r) → ℤ) :=
  ∀ k < L, ∀ m ∈ T, denom A k m ≠ 0 ∧
    ∀ i, v (k+1) m i = denom A k m * v k m i + entry.pointInt (c k) i * v k m none

def fwd (e : Fin t ≃ Word r D) (c : ℕ → Fin r → ℤ)
    (W : Fin t → Fin s → Form J) : ℕ → Fin t → Fin s → Form J
  | 0 => W
  | k+1 => act e (Y J k) (c k) (fwd e c W k)

theorem fwd_value (hc : Chain A T L c v) (hl : L ≤ J+1)
    {W : Fin t → Fin s → Form J} {m : ℕ} (hm : m ∈ T) {h : ℚ}
    (he : ∀ a, h * stage e v 0 m a = value A (W a) z m) (hk : k ≤ L) (a) :
    h * stage e v k m a = value A (fwd e c W k a) z m := by
  induction k generalizing a with
  | zero => exact he a
  | succ k ih =>
    rw [fwd,value_act,Y_value A m k (hk.trans hl)]
    simp only [← ih (Nat.le_of_succ_le hk),mul_assoc,← mul_sum]
    unfold stage
    rw [step_state]
    congr 2
    exact congrArg (fun x ↦ state e x a) (funext (hc k hk m hm).2)

theorem fwd_represents (hc : Chain A T L c v) (hl : L ≤ J+1)
    {W : Fin t → Fin s → Form J} (he : Represents A T W (stage e v 0) z) :
    Represents A T (fwd e c W L) (stage e v L) z := by
  intro m hm
  obtain ⟨h,hn,he⟩ := he m hm
  exact ⟨h,hn,fwd_value hc hl hm he le_rfl⟩

theorem fwd_past (e : Fin t ≃ Word r D) (c : ℕ → Fin r → ℤ)
    (W : Fin t → Fin s → ℤ) (i : Option (Fin (J+1))) (hi : ¬past L i)
    (a j) : pderiv i (fwd e c (fun a j ↦ C (W a j) : Fin t → Fin s → Form J) L a j) = 0 := by
  induction L generalizing a j with
  | zero => rw [fwd,pderiv_C]
  | succ k ih =>
    rw [fwd]
    apply clear_act
    · unfold Y
      split
      · apply pderiv_X_of_ne
        exact fun h ↦ hi ⟨_,h.symm,Nat.lt_succ_self k⟩
      · rw [map_zero]
    exact ih (fun ⟨l,h,hl⟩ ↦ hi ⟨l,h,by omega⟩)

def back (e : Fin t ≃ Word r D) (L : ℕ) (c : ℕ → Fin r → ℤ)
    (W : Fin t → Fin s → Form J) : ℕ → Fin t → Fin s → Form J
  | 0 => W
  | k+1 => act e (Y J (L-(k+1))) (-(c (L-(k+1)))) (back e L c W k)

def rev (e : Fin t ≃ Word r D) (L : ℕ) (c : ℕ → Fin r → ℤ)
    (W : Fin t → Fin s → Form J) (k : ℕ) := back e L c W (L-k)

@[simp] theorem rev_end (e : Fin t ≃ Word r D) (L : ℕ) (c : ℕ → Fin r → ℤ)
    (W : Fin t → Fin s → Form J) : rev e L c W L = W := by simp [rev,back]

theorem rev_step (e : Fin t ≃ Word r D) (c : ℕ → Fin r → ℤ)
    (W : Fin t → Fin s → Form J) (hk : k < L) :
    rev e L c W k = act e (Y J k) (-(c k)) (rev e L c W (k+1)) := by
  unfold rev
  rw [show L-k = L-(k+1)+1 by omega,back,show L-(L-(k+1)+1) = k by omega]

theorem rev_steps (e : Fin t ≃ Word r D) (c : ℕ → Fin r → ℤ)
    {W : Fin t → Fin s → Form J} (hl : L ≤ J+1)
    (hw : ∀ i : Fin (J+1), i.val < L → ∀ a j, pderiv (some i) (W a j) = 0) :
    Steps L (rev e L c W) := by
  intro k hk
  let i : Fin (J+1) := ⟨k,hk.trans_le hl⟩
  have hq (l : ℕ) (h : l ≤ L-(k+1)) (a j) :
      pderiv (some i) (back e L c W l a j) = 0 := by
    induction l generalizing a j with
    | zero => rw [back]; exact hw i hk _ _
    | succ l ih =>
      rw [back]
      apply clear_act
      · unfold Y
        split
        · apply pderiv_X_of_ne
          intro h
          have hx := congrArg Fin.val (Option.some.inj h)
          simp only [i] at hx
          omega
        · rw [map_zero]
      exact ih (by omega)
  have h := hq (L-(k+1)) le_rfl
  refine ⟨i,D,rfl,h,?_⟩
  rw [rev_step e c W hk, show Y J k = X (some i) from Y_eq i]
  exact leading_act e _ _ h

theorem reverse_value (hc : Chain A T L c v) (hk : k < L) {m : ℕ} (hm : m ∈ T) :
    (fun i ↦ denom A k m * v (k+1) m i + entry.pointInt (-(c k)) i * v (k+1) m none) =
    fun i ↦ (denom A k m)^2 * v k m i := by
  funext i
  simp only [(hc k hk m hm).2]
  cases i <;> simp [entry.pointInt] <;> ring

theorem rev_represents (hc : Chain A T L c v) (hl : L ≤ J+1)
    {W : Fin t → Fin s → Form J} (he : Represents A T W (stage e v L) z) :
    Represents A T (rev e L c W 0) (stage e v 0) z := by
  suffices h : ∀ k ≤ L, Represents A T (rev e L c W k) (stage e v k) z from h 0 (Nat.zero_le _)
  intro k hk
  induction hk using Nat.decreasingInduction with
  | self => rwa [rev_end]
  | of_succ k hk ih =>
    intro m hm
    obtain ⟨h,hn,hh⟩ := ih m hm
    have hy := (hc k hk m hm).1
    refine ⟨h * ((denom A k m : ℚ)^2)^D,mul_ne_zero hn (by exact_mod_cast pow_ne_zero D (pow_ne_zero 2 hy)),fun a ↦ ?_⟩
    rw [rev_step e c W hk,value_act,Y_value A m k (hk.trans_le hl)]
    simp only [← hh,mul_assoc,← mul_sum]
    unfold stage
    rw [step_state]
    change h * (_ * _) = h * (state e
      (fun i ↦ denom A k m * v (k+1) m i + entry.pointInt (-(c k)) i * v (k+1) m none) a : ℚ)
    rw [reverse_value hc hk hm]
    simp [state,prod_mul_distrib]

end FloorAdelic.Homogeneous
