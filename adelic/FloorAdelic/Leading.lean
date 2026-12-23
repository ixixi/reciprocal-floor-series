module

public import FloorAdelic.LastWindow
public import FloorAdelic.Homogeneous

/-! Leading terms of the translation matrices in the floor variable and
in the power variable after substitution. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Projection
open FloorRigidity FloorRigidity.Relation MvPolynomial Finset
open scoped Classical

variable {σ ι : Type} {i : σ} {p q a b : MvPolynomial σ ℤ} {d e : ℕ}

structure TopTerm (i : σ) (d : ℕ) (p a : MvPolynomial σ ℤ) : Prop where
  const : a.degreeOf i = 0
  low : Low i d (X i ^ d * a - p)

theorem TopTerm.self (h : a.degreeOf i = 0) : TopTerm i 0 a a :=
  ⟨h,Or.inl (by simp)⟩

theorem TopTerm.zero (i : σ) (d : ℕ) : TopTerm i d 0 0 :=
  ⟨by simp,Or.inl (by simp)⟩

theorem TopTerm.small (hp : Low i d p) : TopTerm i d p 0 := by
  refine ⟨by simp,?_⟩
  rcases hp with rfl|hp
  · exact Or.inl (by simp)
  exact Or.inr (by simpa [degreeOf_neg])

theorem TopTerm.power (i : σ) (d : ℕ) : TopTerm i d (X i ^ d) 1 :=
  ⟨by simp,Or.inl (by simp)⟩

theorem TopTerm.degree (hp : TopTerm i d p a) : p.degreeOf i ≤ d := by
  have ha : (X i ^ d * a).degreeOf i ≤ d :=
    (degreeOf_mul_le _ _ _).trans (by rw [hp.const,degreeOf_X_self_pow,add_zero])
  have hb : (X i ^ d * a - p).degreeOf i ≤ d := by
    rcases hp.low with h|h
    · rw [h,degreeOf_zero]; exact Nat.zero_le _
    exact h.le
  have := (degreeOf_sub_le i _ _).trans (max_le ha hb)
  simpa using this

theorem TopTerm.add (hp : TopTerm i d p a) (hq : TopTerm i d q b) :
    TopTerm i d (p+q) (a+b) := by
  refine ⟨Nat.eq_zero_of_le_zero ((degreeOf_add_le _ _ _).trans (by simp [hp.const,hq.const])),?_⟩
  rw [mul_add,add_sub_add_comm]
  exact hp.low.add hq.low

theorem TopTerm.mul (hp : TopTerm i d p a) (hq : TopTerm i e q b) :
    TopTerm i (d+e) (p*q) (a*b) := by
  refine ⟨Nat.eq_zero_of_le_zero ((degreeOf_mul_le _ _ _).trans (by simp [hp.const,hq.const])),?_⟩
  have h := hq.low.mul (show (X i ^ d * a).degreeOf i ≤ d from
    (degreeOf_mul_le _ _ _).trans (by simp [hp.const]))
  rw [Nat.add_comm e] at h
  rw [show X i ^ (d+e) * (a*b) - p*q =
    (X i ^ e * b - q) * (X i ^ d * a) + (X i ^ d * a - p) * q by rw [pow_add]; ring]
  exact h.add (hp.low.mul hq.degree)

theorem TopTerm.sum (s : Finset ι) (f g : ι → MvPolynomial σ ℤ)
    (h : ∀ k ∈ s, TopTerm i d (f k) (g k)) : TopTerm i d (∑ k ∈ s, f k) (∑ k ∈ s, g k) := by
  induction s using Finset.induction_on with
  | empty => simpa using TopTerm.zero i d
  | insert k s hk ih =>
    rw [sum_insert hk,sum_insert hk]
    exact (h _ (mem_insert_self _ _)).add (ih fun j hj ↦ h _ (mem_insert_of_mem hj))

theorem TopTerm.prod (s : Finset ι) (f g : ι → MvPolynomial σ ℤ)
    (h : ∀ k ∈ s, TopTerm i d (f k) (g k)) :
    TopTerm i (s.card*d) (∏ k ∈ s, f k) (∏ k ∈ s, g k) := by
  induction s using Finset.induction_on with
  | empty => simp only [card_empty,zero_mul,prod_empty]; exact TopTerm.self (by simp)
  | insert k s hk ih =>
    rw [prod_insert hk,prod_insert hk,card_insert_of_notMem hk,add_mul,one_mul,add_comm]
    exact (h _ (mem_insert_self _ _)).mul (ih fun j hj ↦ h _ (mem_insert_of_mem hj))

end FloorAdelic.Projection

namespace FloorAdelic.Homogeneous
open FloorAdelic.Projection MvPolynomial Finset
open scoped Classical

variable {σ : Type} {i : σ} {p : MvPolynomial σ ℤ} {d r D t : ℕ}

theorem top_entry (h : TopTerm i d p 1) (hd : 0 < d) (c : Fin r → ℤ)
    (a b : Option (Fin r)) : TopTerm i d (entry p c a b) (if a = b then 1 else 0) := by
  have hc : TopTerm i d (if b = none then entry.pointInt c a else 0) 0 := by
    apply TopTerm.small
    right
    have h0 (z : ℤ) : degreeOf i (z : MvPolynomial σ ℤ) = 0 := by
      rw [show (z : MvPolynomial σ ℤ) = C z by simp,degreeOf_C]
    cases a <;> cases b <;> simp [entry.pointInt,hd,h0]
  have he : TopTerm i d (if a = b then p else 0) (if a = b then 1 else 0) := by
    by_cases ha : a = b
    · simpa [ha] using h
    · simpa [ha] using TopTerm.zero i d
  simpa only [entry,add_zero] using he.add hc

theorem top_tensor (h : TopTerm i d p 1) (hd : 0 < d) (c : Fin r → ℤ)
    (a b : Word r D) :
    TopTerm i (D*d) (tensor D (entry p c) a b) (if a = b then 1 else 0) := by
  have hprod := TopTerm.prod univ _ _ (fun k _ ↦ top_entry h hd c (a k) (b k))
  rw [card_univ,Fintype.card_fin] at hprod
  by_cases he : a = b
  · simpa [he,tensor] using hprod
  obtain ⟨k,hk⟩ := Function.ne_iff.mp he
  have hz : (∏ j, if a j = b j then (1 : MvPolynomial σ ℤ) else 0) = 0 :=
    prod_eq_zero (mem_univ k) (by simp [hk])
  rw [hz] at hprod
  simpa [tensor,he] using hprod

def step (e : Fin t ≃ Word r D) {K : Type} [CommRing K] (p : K) (c : Fin r → ℤ)
    (a b : Fin t) := tensor D (entry p c) (e a) (e b)

theorem top_step (e : Fin t ≃ Word r D) (h : TopTerm i d p 1) (hd : 0 < d)
    (c : Fin r → ℤ) (a b : Fin t) :
    TopTerm i (D*d) (step e p c a b) (if a = b then 1 else 0) := by
  simpa only [step,EmbeddingLike.apply_eq_iff_eq] using top_tensor h hd c (e a) (e b)

end FloorAdelic.Homogeneous
