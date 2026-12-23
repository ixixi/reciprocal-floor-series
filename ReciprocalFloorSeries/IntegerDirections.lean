module

public import ReciprocalFloorSeries.IntegerBlocks
public import ReciprocalFloorSeries.Family

/-! Recurrent directions allow us to construct isolated nonzero coefficients. -/

@[expose] public noncomputable section
namespace ReciprocalFloorSeries.Lacunary
open MvPolynomial Finset Filter

variable {r d : ℕ} {a : ℕ → Fin r → ℚ}

def direction (v : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) :=
  ∑ i, C (v i) * pderiv i p

theorem direction_coeff (v : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) (m : Fin r →₀ ℕ) :
    (direction v p).coeff m =
      ∑ i, (p.coeff (m + Finsupp.single i 1) * ((m i : ℚ) + 1)) * v i := by
  simp only [direction,MvPolynomial.coeff_sum,coeff_C_mul,coeff_pderiv]
  exact sum_congr rfl (fun i _ => mul_comm _ _)

theorem direction_degree (v : Fin r → ℚ) {p : MvPolynomial (Fin r) ℚ}
    {k : ℕ} (h : Degree p (k+1)) : Degree (direction v p) k := by
  intro m hm
  rw [direction_coeff] at hm
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hm
  have := h _ (left_ne_zero_of_mul (left_ne_zero_of_mul hi))
  rw [mass_add] at this
  omega

theorem direction_mul_X (v : Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ) (i : Fin r) :
    direction v (p * X i) = direction v p * X i + p * C (v i) := by
  simp only [direction,pderiv_mul,mul_add,sum_add_distrib,sum_mul]
  congr 1
  · exact sum_congr rfl (fun j _ => (mul_assoc _ _ _).symm)
  · rw [sum_eq_single i]
    · simp [mul_comm]
    · intro j _ h
      simp [pderiv_X_of_ne (Ne.symm h)]
    · simp

theorem expansion (d : ℕ) (a : ℕ → Fin r → ℚ) (N : ℕ) (p : MvPolynomial (Fin r) ℚ) :
    ∃ q : Polynomial ℚ,
      word d a (N+1) p = word d a N p +
        word d a N (direction (a N) p) * Polynomial.X ^ (d^(N+1)) +
        q * Polynomial.X ^ (2*d^(N+1)) := by
  induction p using MvPolynomial.induction_on with
  | C b => exact ⟨0,by simp [direction]⟩
  | add p q ihp ihq =>
    obtain ⟨u,hu⟩ := ihp
    obtain ⟨v,hv⟩ := ihq
    refine ⟨u+v,?_⟩
    have he : direction (a N) (p + q) = direction (a N) p + direction (a N) q := by
      simp [direction,mul_add,sum_add_distrib]
    rw [he,map_add,map_add,map_add,hu,hv]
    ring
  | mul_X p i ih =>
    obtain ⟨u,hu⟩ := ih
    refine ⟨u * word d a N (X i) + word d a N (direction (a N) p) * Polynomial.C (a N i) +
      u * Polynomial.C (a N i) * Polynomial.X ^ (d^(N+1)),?_⟩
    have he : word d a (N+1) (X i) =
        word d a N (X i) + Polynomial.C (a N i) * Polynomial.X ^ (d^(N+1)) := by
      simp [word,block,sum_range_succ]
    rw [direction_mul_X,map_mul,map_mul,map_add,map_mul,map_mul,hu,he,word_const,
      two_mul,pow_add]
    ring

theorem stable (hd : 1 < d) (a : ℕ → Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ)
    {m N n : ℕ} (hm : m < d^(N+1)) (hn : N ≤ n) :
    (word d a n p).coeff m = (word d a N p).coeff m := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    obtain ⟨q,hq⟩ := expansion d a n p
    have h : m < d^(n+1) := hm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    rw [hq,Polynomial.coeff_add,Polynomial.coeff_add,Polynomial.coeff_mul_X_pow',
      Polynomial.coeff_mul_X_pow',ite_eq_right (by omega),ite_eq_right (by omega),
      add_zero,add_zero,ih]

theorem direction_target (hd : 1 < d) (a : ℕ → Fin r → ℚ) (p : MvPolynomial (Fin r) ℚ)
    {k t N : ℕ} (hk : Degree p (k+1)) (ht : t < d^(N+1)) (hc : Digit.cost d t = k) :
    (word d a (N+1) p).coeff (t + d^(N+1)) = (word d a N (direction (a N) p)).coeff t := by
  have hz : (word d a N p).coeff (t + d^(N+1)) = 0 := by
    by_contra h
    have := (word_support hd a N _ p hk h).2 (by rw [Digit.append hd ht,hc])
    omega
  obtain ⟨q,hq⟩ := expansion d a N p
  rw [hq,Polynomial.coeff_add,Polynomial.coeff_add,hz,Polynomial.coeff_mul_X_pow,
    Polynomial.coeff_mul_X_pow',ite_eq_right (by omega),zero_add,add_zero]

private theorem recurrent_direction (hf : (Set.range a).Finite) (ha : Family.Detects a)
    (p : MvPolynomial (Fin r) ℚ) {m : Fin r →₀ ℕ} {k : ℕ}
    (hm : p.coeff m ≠ 0) (he : mass m = k+1) :
    ∃ v : Fin r → ℚ, (∃ᶠ n in atTop, a n = v) ∧
      ∃ u, (direction v p).coeff u ≠ 0 ∧ mass u = k := by
  have hm' : ∑ i, m i ≠ 0 := by change mass m ≠ 0; omega
  obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hm'
  let u := m - Finsupp.single i 1
  have hu : u + Finsupp.single i 1 = m :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))
  have hk : mass u = k := by
    have := mass_add u i
    rw [hu] at this
    omega
  let c (j : Fin r) := p.coeff (u + Finsupp.single j 1) * ((u j : ℚ) + 1)
  have hc : c ≠ 0 := by
    intro h
    have hz := congrFun h i
    change p.coeff (u + Finsupp.single i 1) * ((u i : ℚ) + 1) = 0 at hz
    rw [hu] at hz
    exact mul_ne_zero hm (by positivity) hz
  have hrec : ∀ᶠ n in atTop, ∀ v ∈ Set.range a, a n = v → ∃ᶠ j in atTop, a j = v := by
    rw [hf.eventually_all]
    intro v _
    by_cases h : ∃ᶠ j in atTop, a j = v
    · exact Eventually.of_forall fun _ _ => h
    · exact (not_frequently.mp h).mono fun _ hne he' => (hne he').elim
  obtain ⟨n,hn,h⟩ := ((ha c hc).and_eventually hrec).exists
  exact ⟨a n,h _ (Set.mem_range_self n) rfl,u,by rwa [direction_coeff],hk⟩

theorem target (hd : 1 < d) (hf : (Set.range a).Finite) (ha : Family.Detects a)
    (l : ℕ) (p : MvPolynomial (Fin r) ℚ) {k : ℕ} (hk : Degree p k)
    {m : Fin r →₀ ℕ} (hm : p.coeff m ≠ 0) (he : mass m = k) :
    ∃ t, d^(l+1) ∣ t ∧ Digit.cost d t = k ∧
      ∀ᶠ n in atTop, (word d a n p).coeff t ≠ 0 := by
  induction k generalizing p m with
  | zero =>
    have hz (u : Fin r →₀ ℕ) (hu : p.coeff u ≠ 0) : u = 0 := by
      have h : ∑ i, u i = 0 := Nat.eq_zero_of_le_zero (hk _ hu)
      ext i
      exact Finset.sum_eq_zero_iff.mp h i (mem_univ i)
    have hp : p = C (p.coeff 0) := eq_monomial_of_support_subset_singleton
      (fun u hu => hz u (MvPolynomial.mem_support_iff.mp hu))
    rw [hz m hm] at hm
    refine ⟨0,dvd_zero _,Digit.zero _,Eventually.of_forall fun n => ?_⟩
    rw [hp,word_const,Polynomial.coeff_C,ite_eq_left rfl]
    exact hm
  | succ k ih =>
    obtain ⟨v,hv,u,hu,heu⟩ := recurrent_direction hf ha p hm he
    obtain ⟨t,ht,hc,hs⟩ := ih _ (direction_degree v hk) hu heu
    obtain ⟨N,hN,h₁,h₂,h₃⟩ := (hv.and_eventually
      (hs.and ((eventually_ge_atTop l).and (eventually_ge_atTop t)))).exists
    have hlt : t < d^(N+1) := (show t ≤ N+1 by omega).trans_lt (Nat.lt_pow_self hd)
    have hbig : t + d^(N+1) < d^(N+1+1) := by
      rw [pow_succ _ (N+1)]
      have := Nat.mul_le_mul_left (d^(N+1)) hd
      omega
    refine ⟨t + d^(N+1),dvd_add ht (pow_dvd_pow d (by omega)),by rw [Digit.append hd hlt,hc],
      (eventually_ge_atTop (N+1)).mono fun n hn => ?_⟩
    rw [stable hd _ _ hbig hn,direction_target hd _ _ hk hlt hc,hN]
    exact h₁

end ReciprocalFloorSeries.Lacunary
