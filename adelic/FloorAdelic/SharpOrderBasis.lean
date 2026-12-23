module

public import FloorAdelic.SharpOrderTop

/-! Triangular reduction by cubic carries. Only the final digit may
exceed two, and the carry vector is recorded in the leading monomial. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous.Order
open Projection MvPolynomial Finset FloorRigidity FloorRigidity.Relation
open scoped Classical

variable {M D B : ℕ}

def carry (i : Fin M) : MvPolynomial (Fin M) ℤ :=
  if h : i.val + 1 < M then X i ^ 3 - X ⟨i.val + 1, h⟩ else 0

def block (b c : Fin M → ℕ) : MvPolynomial (Fin M) ℤ :=
  (∏ i, X i ^ b i) * ∏ i, carry i ^ c i

/-- A reduced product of cost at most D. -/
structure Index (M D : ℕ) where
  b : Fin M → ℕ
  c : Fin M → ℕ
  small : ∀ i, i.val + 1 < M → b i < 3
  last : ∀ i, ¬ i.val + 1 < M → c i = 0
  budget : (∑ i, b i) + (∑ i, c i * 3) ≤ D

def Index.poly (k : Index M D) := block k.b k.c

def digit (i : Fin M) (n : ℕ) (j : Fin M) := if j = i then n else 0

theorem prod_digit (f : Fin M → MvPolynomial (Fin M) ℤ) (b : Fin M → ℕ)
    (i : Fin M) (n : ℕ) :
    (∏ j, f j ^ (b + digit i n) j) = (∏ j, f j ^ b j) * f i ^ n := by
  simp only [Pi.add_apply, pow_add, prod_mul_distrib]
  congr 1
  rw [Fintype.prod_eq_single i]
  · simp [digit]
  · intro j hj
    simp [digit, hj]

theorem sum_digit (b : Fin M → ℕ) (i : Fin M) (n : ℕ) :
    (∑ j, (b + digit i n) j) = ∑ j, b j + n := by
  simp [Pi.add_apply,sum_add_distrib,digit]

theorem block_step (b c : Fin M → ℕ) (i : Fin M) (hi : i.val+1 < M) :
    block (b + digit i 3) c =
      block b (c + digit i 1) + block (b + digit ⟨i.val+1,hi⟩ 1) c := by
  simp only [block, prod_digit, pow_one]
  rw [show carry i = X i ^ 3 - X ⟨i.val+1,hi⟩ by simp [carry,hi]]
  ring

/-- Replacing three factors by the next digit or by the difference
strictly reduces the number of remaining ordinary factors. -/
theorem block_mem (b c : Fin M → ℕ)
    (hl : ∀ i, ¬ i.val + 1 < M → c i = 0)
    (hd : (∑ i, b i) + (∑ i, c i * 3) ≤ D) :
    block b c ∈ Submodule.span ℤ (Set.range (Index.poly (M := M) (D := D))) := by
  induction hn : (∑ i, b i) using Nat.strong_induction_on generalizing b c with
  | h n ih =>
    by_cases hb : ∀ i, i.val + 1 < M → b i < 3
    · exact Submodule.subset_span ⟨⟨b,c,hb,hl,hd⟩,rfl⟩
    push Not at hb
    obtain ⟨i,hi,hb⟩ := hb
    let u := b - digit i 3
    have he : b = u + digit i 3 := by
      funext j
      have hj : digit i 3 j ≤ b j := by
        by_cases h : j = i
        · simpa [digit,h] using hb
        simp [digit,h]
      exact (Nat.sub_add_cancel hj).symm
    rw [he, sum_digit] at hd hn
    rw [he, block_step u c i hi]
    apply Submodule.add_mem
    · refine ih _ (by omega) u (c + digit i 1) ?_ ?_ rfl
      · intro j hj
        have hjn : j ≠ i := fun e ↦ hj (e.symm ▸ hi)
        simp [digit, hl j hj, hjn]
      · rw [← sum_mul, sum_digit]
        rw [← sum_mul] at hd
        omega
    · refine ih _ ?_ _ c hl ?_ rfl <;> rw [sum_digit] <;> omega

theorem span_polynomial {H : MvPolynomial (Fin M) ℤ} (hD : H.totalDegree ≤ D) :
    H ∈ Submodule.span ℤ (Set.range (Index.poly (M := M) (D := D))) := by
  rw [H.as_sum]
  apply Submodule.sum_mem
  intro b hb
  have hd := (le_totalDegree hb).trans hD
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hd
  have h := block_mem (D := D) (fun i ↦ b i) 0 (by simp) (by simpa using hd)
  have h' := Submodule.smul_mem _ (H.coeff b) h
  rw [monomial_eq,Finsupp.prod_fintype _ _ (by simp)]
  simpa [block,zsmul_eq_mul] using h'

def Index.weight (k : Index M D) :=
  (∑ i, k.b i * 3^i.val) + (∑ i, k.c i * (4 * 3^i.val))

def Index.exps (k : Index M D) : Option (Fin (M+1)) →₀ ℕ :=
  ∑ i, Finsupp.single (some i.castSucc) (k.c i)

def Index.lead (k : Index M D) : ℤ := ∏ i, (-3:ℤ)^k.c i

theorem Index.exps_apply (k : Index M D) (i : Fin M) :
    k.exps (some i.castSucc) = k.c i := by
  rw [Index.exps,Finsupp.finsetSum_apply,Fintype.sum_eq_single i,Finsupp.single_eq_same]
  intro j hj
  rw [Finsupp.single_eq_of_ne]
  simpa using Ne.symm hj

theorem Index.top (k : Index M D) :
    AtOrder D k.weight k.poly (monomial k.exps k.lead) := by
  have hb (i : Fin M) :
      AtOrder (k.b i) (k.b i * 3^i.val) (X i ^ k.b i) 1 := by
    simpa using (atOrder_X i).pow (k.b i)
  have hc (i : Fin M) :
      AtOrder (k.c i * 3) (k.c i * (4 * 3^i.val)) (carry i ^ k.c i)
        (monomial (Finsupp.single (some i.castSucc) (k.c i)) ((-3:ℤ)^k.c i)) := by
    by_cases hi : i.val + 1 < M
    · have h := (atOrder_carry i ⟨i.val+1,hi⟩ rfl).pow (k.c i)
      rw [mul_pow,← C_pow,Yf,C_mul_X_pow_eq_monomial] at h
      simpa only [carry,dite_eq_left hi] using h
    · simpa [k.last i hi] using (AtOrder.one (M := M))
  have h₁ := AtOrder.prod univ _ _ _ _ (fun i _ ↦ hb i)
  have h₂ := AtOrder.prod univ _ _ _ _ (fun i _ ↦ hc i)
  simpa only [Index.exps,Index.lead,Index.weight,Index.poly,block,prod_const_one,one_mul,
    monomial_sum_prod] using (h₁.mul h₂).pad k.budget

theorem digit_unique (b c : Fin M → ℕ)
    (hb : ∀ i, i.val+1 < M → b i < 3) (hc : ∀ i, i.val+1 < M → c i < 3)
    (he : (∑ i, b i * 3^i.val) = ∑ i, c i * 3^i.val) : b = c := by
  induction M with
  | zero => exact Subsingleton.elim _ _
  | succ M ih =>
    simp only [Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ,
      ← mul_assoc,← sum_mul] at he
    by_cases hm : M = 0
    · subst M
      funext i
      rw [show i = 0 by omega]
      simpa using he
    have h0 : b 0 = c 0 := by
      have h1 := hb 0 (by simp; omega)
      have h2 := hc 0 (by simp; omega)
      omega
    have hs : (fun i : Fin M ↦ b i.succ) = fun i : Fin M ↦ c i.succ := by
      apply ih
      · exact fun i h ↦ hb _ (by simp; omega)
      · exact fun i h ↦ hc _ (by simp; omega)
      omega
    funext i
    exact Fin.cases h0 (fun j ↦ congrFun hs j) i

theorem Index.unique (k l : Index M D) (hw : k.weight = l.weight)
    (he : k.exps = l.exps) : k = l := by
  have hc : k.c = l.c := by
    funext i
    rw [← k.exps_apply,he,l.exps_apply]
  rw [Index.weight,Index.weight,hc,add_left_inj] at hw
  have hb := digit_unique _ _ k.small l.small hw
  cases k
  cases l
  simp_all

theorem Index.weight_bound (k : Index M D) (x : Fin M → ℚ)
    (hx : ∀ i, B ≤ i.val → x i = 0) (hn : evalZ x k.poly ≠ 0) :
    k.weight ≤ (3:ℕ)^(B-1) * (D + D/3) := by
  have hb (i : Fin M) (hi : B ≤ i.val) : k.b i = 0 := by
    by_contra he
    apply hn
    rw [Index.poly,block,map_mul,map_prod,prod_eq_zero (mem_univ i),zero_mul]
    rw [map_pow,evalZ_X,hx i hi,zero_pow he]
  have hc (i : Fin M) (hi : B ≤ i.val) : k.c i = 0 := by
    by_contra he
    apply hn
    rw [Index.poly,block,map_mul,map_prod (evalZ x) (fun j ↦ carry j ^ k.c j),
      prod_eq_zero (f := fun j ↦ evalZ x (carry j ^ k.c j)) (mem_univ i),mul_zero]
    rw [map_pow,carry]
    split
    · rename_i h
      simp [hx i hi,hx ⟨i.val + 1,h⟩ (show B ≤ i.val + 1 by omega),he]
    simp [he]
  calc
    k.weight ≤ (∑ i, k.b i * 3^(B-1)) + ∑ i, (k.c i * 4) * 3^(B-1) := by
      apply add_le_add
      · apply sum_le_sum
        intro i _
        by_cases h : B ≤ i.val
        · simp [hb i h]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
      · apply sum_le_sum
        intro i _
        rw [← mul_assoc]
        by_cases h : B ≤ i.val
        · simp [hc i h]
        exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul, ← sum_mul, ← add_mul, mul_comm (3^(B-1))]
      apply Nat.mul_le_mul_right
      have := k.budget
      rw [← sum_mul] at this
      omega

end FloorAdelic.Homogeneous.Order
