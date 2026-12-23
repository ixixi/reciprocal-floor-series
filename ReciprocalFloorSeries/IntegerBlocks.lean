module

public import ReciprocalFloorSeries.IntegerDigits
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Set.Finite.Lattice

/-! Evaluating a multivariate polynomial on truncated lacunary series. -/

@[expose] public noncomputable section
namespace ReciprocalFloorSeries.Lacunary
open MvPolynomial Finset

variable {r d : ℕ} {a : ℕ → Fin r → ℚ}

def mass (m : Fin r →₀ ℕ) : ℕ := ∑ i, m i

theorem mass_add (m : Fin r →₀ ℕ) (i : Fin r) :
    mass (m + Finsupp.single i 1) = mass m + 1 := by
  simp [mass, Finsupp.single_apply, Finset.sum_add_distrib]

def Degree (p : MvPolynomial (Fin r) ℚ) (k : ℕ) : Prop :=
  ∀ m, p.coeff m ≠ 0 → mass m ≤ k

theorem max_degree {p : MvPolynomial (Fin r) ℚ} (hp : p ≠ 0) :
    ∃ m, p.coeff m ≠ 0 ∧ Degree p (mass m) := by
  obtain ⟨m,hm,h⟩ := p.support.exists_max_image mass (by
    by_contra! hs
    exact hp (by ext n; exact MvPolynomial.notMem_support_iff.mp (by simp [hs])))
  exact ⟨m,MvPolynomial.mem_support_iff.mp hm,
    fun n hn => h n (MvPolynomial.mem_support_iff.mpr hn)⟩

def block (d : ℕ) (a : ℕ → Fin r → ℚ) (N : ℕ) (i : Fin r) : Polynomial ℚ :=
  ∑ j ∈ range N, Polynomial.C (a j i) * Polynomial.X ^ (d^(j+1))

def word (d : ℕ) (a : ℕ → Fin r → ℚ) (N : ℕ) : MvPolynomial (Fin r) ℚ →ₐ[ℚ] Polynomial ℚ := aeval (block d a N)

theorem word_const (N : ℕ) (b : ℚ) :
    word d a N (C b) = Polynomial.C b := by
  simp [word, Polynomial.algebraMap_eq]

theorem word_mul_X (N m : ℕ) (p : MvPolynomial (Fin r) ℚ) (i : Fin r) :
    (word d a N (p * X i)).coeff m =
      ∑ j ∈ range N, if d^(j+1) ≤ m then
        (word d a N p).coeff (m-d^(j+1)) * a j i else 0 := by
  rw [map_mul, show word d a N (X i) = block d a N i from aeval_X _ _, block, Finset.mul_sum,
    Polynomial.finsetSum_coeff]
  simp_rw [← mul_assoc,Polynomial.coeff_mul_X_pow',Polynomial.coeff_mul_C]

/-- A monomial supported at maximal digit sum cannot have carried across the next level. -/
theorem word_support (hd : 1 < d) (a : ℕ → Fin r → ℚ) (N m : ℕ)
    (p : MvPolynomial (Fin r) ℚ) {k : ℕ} (hk : Degree p k)
    (hm : (word d a N p).coeff m ≠ 0) :
    Digit.cost d m ≤ k ∧ (Digit.cost d m = k → m < d^(N+1)) := by
  induction p using MvPolynomial.induction_on'' generalizing m k with
  | C b =>
    rw [word_const,Polynomial.coeff_C] at hm
    have he : m = 0 := by by_contra h; simp [h] at hm
    subst m
    simp [pow_pos (show 0 < d by omega)]
  | monomial_add w b p hw hb ihp ihm =>
    rw [map_add,Polynomial.coeff_add] at hm
    by_cases h : (word d a N (monomial w b)).coeff m = 0
    · rw [h,zero_add] at hm
      refine ihp _ (fun u hu => hk u ?_) hm
      have hne : w ≠ u := by
        rintro rfl
        exact hw (Finsupp.mem_support_iff.mpr hu)
      simpa [AddMonoidAlgebra.coeff_add,hne] using hu
    · refine ihm _ (fun u hu => hk u ?_) h
      have he : w = u := by by_contra he; simp [he] at hu
      subst u
      rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,show p.coeff w = 0 from Finsupp.notMem_support_iff.mp hw,add_zero]
      exact hu
  | mul_X p i ih =>
    rw [word_mul_X] at hm
    obtain ⟨j,hj,h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    split_ifs at h with hle
    · have hp := left_ne_zero_of_mul h
      have he (u : Fin r →₀ ℕ) (hu : p.coeff u ≠ 0) : mass u + 1 ≤ k :=
        (mass_add u i).symm.le.trans (hk _ (by rwa [coeff_mul_X]))
      have hp' : p ≠ 0 := by rintro rfl; simp at hp
      obtain ⟨u,hu,_⟩ := max_degree hp'
      have := he u hu
      have hdeg : Degree p (k-1) := fun w hw => by have := he w hw; omega
      obtain ⟨hl,ht⟩ := ih _ hdeg hp
      have heq := Nat.sub_add_cancel hle
      have hpw := Digit.power hd (m-d^(j+1)) (j+1)
      rw [heq] at hpw
      refine ⟨by omega,fun he' => ?_⟩
      by_contra! hge
      have hj' := mem_range.mp hj
      have hc := Digit.crossing hd (show j+1 < N+1 by omega) (ht (by omega))
        (heq.symm ▸ hge)
      rw [heq] at hc
      omega
    · exact (h rfl).elim

private theorem finite_sums {s : Set ℚ} (hs : s.Finite) (k : ℕ) :
    ∃ t : Set ℚ, t.Finite ∧ ∀ (u : Finset ℕ) (g : ℕ → ℚ),
      u.card ≤ k → (∀ i ∈ u, g i ∈ s) → ∑ i ∈ u, g i ∈ t := by
  induction k with
  | zero =>
    refine ⟨{0}, Set.finite_singleton _, fun u g hu _ => ?_⟩
    simp [Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hu)]
  | succ k ih =>
    obtain ⟨t,ht,h⟩ := ih
    refine ⟨insert 0 (Set.image2 (· + ·) s t),
      (Set.Finite.image2 _ hs ht).insert _, fun u g hu hg => ?_⟩
    rcases u.eq_empty_or_nonempty with he|⟨i,hi⟩
    · simp [he]
    rw [← add_sum_erase _ _ hi]
    have := Finset.card_erase_add_one hi
    exact Set.mem_insert_of_mem _ (Set.mem_image2_of_mem (hg i hi)
      (h _ g (by omega) (fun j hj => hg j (mem_of_mem_erase hj))))

/-- Coefficients of all truncations belong to a single finite alphabet. -/
theorem finite_coeffs (hd : 1 < d) (ha : (Set.range a).Finite)
    (p : MvPolynomial (Fin r) ℚ) :
    ∃ s : Set ℚ, s.Finite ∧ ∀ N m, (word d a N p).coeff m ∈ s := by
  induction p using MvPolynomial.induction_on with
  | C b =>
    refine ⟨insert b {0},(Set.finite_singleton _).insert _,fun N m => ?_⟩
    rw [word_const,Polynomial.coeff_C]
    split_ifs <;> simp
  | add p q ihp ihq =>
    obtain ⟨s,hs,hp⟩ := ihp
    obtain ⟨t,ht,hq⟩ := ihq
    refine ⟨Set.image2 (· + ·) s t,Set.Finite.image2 _ hs ht,fun N m => ?_⟩
    rw [map_add,Polynomial.coeff_add]
    exact Set.mem_image2_of_mem (hp N m) (hq N m)
  | mul_X p i ih =>
    by_cases hp : p = 0
    · exact ⟨{0}, Set.finite_singleton _, by simp [hp]⟩
    obtain ⟨s,hs,h⟩ := ih
    obtain ⟨w,_,hw⟩ := max_degree hp
    let k := mass w
    obtain ⟨t,ht,hsum⟩ := finite_sums
      (Set.Finite.image2 (fun x v => x * v i) hs ha) ((k+2)*(k+1))
    refine ⟨t,ht,fun N m => ?_⟩
    let g := fun j => if d^(j+1) ≤ m then
        (word d a N p).coeff (m-d^(j+1)) * a j i else 0
    let u := (range N).filter fun j => g j ≠ 0
    have hh (j : ℕ) (hj : j ∈ u) :
        d^(j+1) ≤ m ∧ (word d a N p).coeff (m-d^(j+1)) ≠ 0 := by
      have hne := (mem_filter.mp hj).2
      unfold g at hne
      split_ifs at hne with hle
      · exact ⟨hle,left_ne_zero_of_mul hne⟩
      · contradiction
    rw [word_mul_X, ← Finset.sum_filter_ne_zero (f := g)]
    refine hsum u g ?_ (fun j hj => ?_)
    · rw [← card_image_of_injective u Nat.succ_injective]
      apply Digit.choices hd m k
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact ⟨(hh i hi).1,(word_support hd a N _ p hw (hh i hi).2).1⟩
    · rw [show g j = _ from ite_eq_left (hh j hj).1]
      exact Set.mem_image2_of_mem (h N _) (Set.mem_range_self j)

end ReciprocalFloorSeries.Lacunary
