module

public import FloorAdelic.Residues

/-! The rational forms of Lemmas 5.1 and 5.2. One common denominator
works for every entry of every matrix at the finitely many cuts. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Projection.Rational

open FloorRigidity FloorRigidity.Relation MvPolynomial Finset
open scoped Classical
attribute [local instance] cubicWeights

variable {σ ι κ : Type} {J L R : ℕ}

abbrev Poly (L : ℕ) := MvPolynomial (Option (Fin L)) ℚ

def shiftQ (L : ℕ) : Poly L →ₐ[ℚ] Poly L :=
  aeval (point (X none) (fun i ↦ X (some i) + X none ^ (3 ^ i.val : ℕ)))

abbrev cast : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ := MvPolynomial.map (Int.castRingHom ℚ)

theorem cast_inj : Function.Injective (cast (σ := σ)) :=
  MvPolynomial.map_injective _ (by intro a b e; change (a : ℚ) = b at e; exact_mod_cast e)

theorem clear_one (p : MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ q, cast q = C (n : ℚ) * p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    exact ⟨c.den,c.den_ne_zero,C c.num,by rw [← map_mul,Rat.den_mul_eq_num,map_C]; rfl⟩
  | add p q hp hq =>
    obtain ⟨m,hm,u,hu⟩ := hp
    obtain ⟨n,hn,v,hv⟩ := hq
    refine ⟨m*n,mul_ne_zero hm hn,C (n : ℤ)*u + C (m : ℤ)*v,?_⟩
    rw [map_add,map_mul,map_mul,hu,hv,map_C,map_C,Nat.cast_mul,map_mul]
    simp only [Int.coe_castRingHom,Int.cast_natCast]
    ring
  | mul_X p i ih =>
    obtain ⟨n,hn,q,hq⟩ := ih
    exact ⟨n,hn,q * X i,by rw [map_mul,hq,map_X,mul_assoc]⟩

theorem clear_all [Fintype ι] (p : ι → MvPolynomial σ ℚ) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ q : ι → MvPolynomial σ ℤ, ∀ i, cast (q i) = C (n : ℚ) * p i := by
  choose d hd v hv using fun i ↦ clear_one (p i)
  refine ⟨∏ i, d i,prod_ne_zero_iff.mpr (fun i _ ↦ hd i),
    fun i ↦ C ((∏ j ∈ univ.erase i, d j : ℕ) : ℤ) * v i,fun i ↦ ?_⟩
  simp only [map_mul,hv,map_C,Int.coe_castRingHom,Int.cast_natCast]
  rw [← mul_assoc,
    ← map_mul,← Nat.cast_mul,prod_erase_mul _ _ (mem_univ i)]

theorem cast_shift (q : Form J) : cast (shift J 1 q) = shiftQ (J+1) (cast q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simp [shiftQ,cast]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,map_mul,hp,map_mul,Relation.shift_X,map_X,shiftQ,map_mul,aeval_X]
    cases i <;> simp [point,cast]
    exact .inl rfl

theorem degree_le {q : MvPolynomial σ ℤ} {p : MvPolynomial σ ℚ}
    {n : ℕ} (he : cast q = C (n : ℚ) * p) (i : σ) : q.degreeOf i ≤ p.degreeOf i := by
  have h : q.degreeOf i = (cast q).degreeOf i := by
    rw [degreeOf_eq_sup,degreeOf_eq_sup,cast,
      support_map_of_injective _ (by intro a b e; change (a : ℚ) = b at e; exact_mod_cast e)]
  rw [h,he]
  exact degreeOf_C_mul_le _ _ _

theorem short_pair {q : Form J} {p : Poly (J+1)}
    {n : ℕ} (he : cast q = C (n : ℚ) * p)
    (hd : p.degreeOf none < 3^R) (hs : (shiftQ (J+1) p).degreeOf none < 3^R) :
    q.degreeOf none < 3^R ∧ (shift J 1 q).degreeOf none < 3^R := by
  have h : cast (shift J 1 q) = C (n : ℚ) * shiftQ (J+1) p := by
    rw [cast_shift,he,map_mul,shiftQ,aeval_C]; rfl
  exact ⟨(degree_le he _).trans_lt hd,(degree_le h _).trans_lt hs⟩

/-- Lemma 5.1. The support uses the power variable alone. -/
theorem short {p : Poly L} (hd : p.degreeOf none < 3^R)
    (hs : (shiftQ L p).degreeOf none < 3^R)
    (hlo : ∀ i : Fin L, i.val < R → some i ∉ p.vars) :
    ∀ i : Fin L, some i ∉ p.vars := by
  cases L with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ J =>
    obtain ⟨n,hn,q,he⟩ := clear_one p
    obtain ⟨hd',hs'⟩ := short_pair he hd hs
    have hl (i : Fin (J+1)) (hi : i.val < R) : pderiv (some i) q = 0 := by
      apply cast_inj
      rw [← pderiv_map,he,pderiv_C_mul,pderiv_eq_zero_of_notMem_vars (hlo i hi),mul_zero,map_zero]
    intro i
    have hh := unused_iff.mp (Projection.short hd' hs' hl i)
    rw [mem_vars_iff_degreeOf_ne_zero,not_not] at hh ⊢
    have hdq : (cast q).degreeOf (some i) = 0 := by
      rw [degreeOf_eq_sup,cast,support_map_of_injective _ (by intro a b e; change (a : ℚ) = b at e; exact_mod_cast e)]
      exact (degreeOf_eq_sup _ _).symm.trans hh
    rw [he,degreeOf_C_mul _ _ (mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn))] at hdq
    exact hdq

theorem power_polynomial {p : Poly L} (hd : p.degreeOf none < 3^R)
    (hs : (shiftQ L p).degreeOf none < 3^R)
    (hlo : ∀ i : Fin L, i.val < R → some i ∉ p.vars) :
    ∃ q : Polynomial ℚ, Polynomial.aeval (X none : Poly L) q = p := by
  let v := point (Polynomial.X : Polynomial ℚ) (fun _ : Fin L ↦ 0)
  let φ := (Polynomial.aeval (X none : Poly L)).comp (aeval v)
  refine ⟨aeval v p,?_⟩
  change φ p = p
  apply hom_congr_vars (f₁ := φ.toRingHom) (f₂ := RingHom.id _) _ _ rfl
  · ext q
    simp [φ]
  · rintro (_|i) hi _
    · simp [φ,v,point]
    · exact (short hd hs hlo i hi).elim

/-- The hypotheses on the leading term, written without naming the remainder. -/
def StepsQ (R : ℕ) (W : ℕ → ι → κ → Poly L) :=
  ∀ k < R, ∃ (i : Fin L) (d : ℕ), i.val = k ∧
    (∀ a j, some i ∉ (W (k+1) a j).vars) ∧
    ∀ a j, let p := X (some i) ^ d * W (k+1) a j - W k a j
           p = 0 ∨ p.degreeOf (some i) < d

theorem transfer_steps {W : ℕ → ι → κ → Poly (J+1)} {V : ℕ → ι → κ → Form J}
    {n : ℕ} (h : StepsQ R W) (hv : ∀ k ≤ R, ∀ a j, cast (V k a j) = C (n : ℚ) * W k a j) :
    Steps R V := by
  intro k hk
  obtain ⟨i,d,he,hc,hl⟩ := h k hk
  refine ⟨i,d,he,fun a j ↦ ?_,fun a j ↦ ?_⟩
  · apply cast_inj
    rw [← pderiv_map,hv _ hk,pderiv_C_mul,pderiv_eq_zero_of_notMem_vars (hc a j),mul_zero,map_zero]
  have hh : cast (X (some i)^d * V (k+1) a j - V k a j) =
      C (n : ℚ) * (X (some i)^d * W (k+1) a j - W k a j) := by
    rw [map_sub,map_mul,map_pow,map_X,hv _ hk,hv _ hk.le]
    ring
  rcases hl a j with hz|hd
  · exact .inl (cast_inj (by rw [hh,hz,mul_zero,map_zero]))
  · exact .inr ((degree_le hh _).trans_lt hd)

variable [Fintype ι] [Fintype κ]

theorem clear_steps {W : ℕ → ι → κ → Poly (J+1)} (h : StepsQ R W) :
    ∃ (n : ℕ) (V : ℕ → ι → κ → Form J), n ≠ 0 ∧ Steps R V ∧
      ∀ k ≤ R, ∀ a j, cast (V k a j) = C (n : ℚ) * W k a j := by
  obtain ⟨n,hn,P,hp⟩ := clear_all (fun b : Fin (R+1) × ι × κ ↦ W b.1 b.2.1 b.2.2)
  let V (k : ℕ) (a : ι) (j : κ) := if hk : k ≤ R then P (⟨k,by omega⟩,a,j) else 0
  have hv (k) (hk : k ≤ R) (a j) : cast (V k a j) = C (n : ℚ) * W k a j := by
    simp only [V,dite_eq_left hk,hp]
  exact ⟨n,V,hn,transfer_steps h hv,hv⟩

omit [Fintype κ] in
theorem scaled_relation {W : ι → κ → Poly (J+1)} {V : ι → κ → Form J}
    {p : ι → Poly (J+1)} {q : ι → Form J} {u v : ℚ}
    (hv : ∀ a j, cast (V a j) = C v * W a j) (hq : ∀ a, cast (q a) = C u * p a) (j : κ) :
    cast (∑ a, V a j * q a) = C (v*u) * ∑ a, W a j * p a := by
  rw [map_sum,map_mul,mul_sum]
  exact sum_congr rfl fun a _ ↦ by rw [map_mul,hv,hq]; ring

omit [Fintype ι] [Fintype κ] in
theorem scalar_of_degree_zero {p : Poly 0} (hp : p.degreeOf none < 3^0) :
    ∃ q : ℚ, p = C q := by
  refine ⟨eval (fun _ ↦ 0) p,?_⟩
  apply hom_congr_vars (f₁ := RingHom.id _) (f₂ := C.comp (eval (fun _ ↦ (0:ℚ)))) _ _ rfl
  · ext c
    simp
  · rintro (_|i) hi _
    · rw [mem_vars_iff_degreeOf_ne_zero] at hi
      rw [pow_zero] at hp
      exact (hi (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hp))).elim
    · exact Fin.elim0 i

/-- Lemma 5.2. The initial row and all matrices have rational polynomial
entries, and the output is a nonzero constant rational row. -/
theorem descend {W : ℕ → ι → κ → Poly L} (h : StepsQ R W)
    (hw : ∀ a j, ∀ m ∈ (W R a j).support, 3^R ∣ m none)
    {g : ι → Poly L} (hg : ∀ a, (g a).degreeOf none < 3^R ∧
      (shiftQ L (g a)).degreeOf none < 3^R) (hn : g ≠ 0)
    (he : ∀ j, ∑ a, W 0 a j * g a = 0) :
    ∃ z : ι → ℚ, z ≠ 0 ∧ ∀ j, ∑ a, W R a j * C (z a) = 0 := by
  cases L with
  | zero =>
    have h0 : R = 0 := by
      by_contra hR
      obtain ⟨i,_⟩ := h 0 (Nat.pos_of_ne_zero hR)
      exact Fin.elim0 i
    subst R
    choose z hz using fun a ↦ scalar_of_degree_zero (hg a).1
    exact ⟨z,fun e ↦ hn (funext fun i ↦ by rw [hz,e,Pi.zero_apply,map_zero]; rfl),
      fun j ↦ by simp_rw [← hz]; exact he j⟩
  | succ J =>
    obtain ⟨n,V,hn',hV,hv⟩ := clear_steps h
    obtain ⟨m,hm,q,hq⟩ := clear_all g
    have hq' : q ≠ 0 := by
      intro h0
      apply hn
      funext a
      have hh := hq a
      rw [h0,Pi.zero_apply,map_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left
        (C_ne_zero.mpr (by exact_mod_cast hm))
    have hmul (a j) : Multiple R (V R a j) := by
      intro b hb
      apply hw a j
      rw [← support_map_of_injective (V R a j) (f := Int.castRingHom ℚ)
        (by intro a b e; change (a : ℚ) = b at e; exact_mod_cast e),hv R le_rfl] at hb
      rw [mem_support_iff,coeff_C_mul] at hb
      exact mem_support_iff.mpr (right_ne_zero_of_mul hb)
    have hz (j) : ∑ a, V 0 a j * q a = 0 := by
      apply cast_inj
      rw [scaled_relation (hv 0 (Nat.zero_le _)) hq,he,mul_zero,map_zero]
    obtain ⟨z,hzn,hze⟩ := Projection.descend hV hmul
      (fun a ↦ short_pair (hq a) (hg a).1 (hg a).2) hq' hz
    refine ⟨fun i ↦ (z i : ℚ),fun e ↦ hzn (funext fun i ↦ ?_),fun j ↦ ?_⟩
    · exact_mod_cast (show (z i : ℚ) = 0 from congrFun e i)
    have hc (i) : cast (C (z i) : Form J) = C (1 : ℚ) * C (z i : ℚ) := by
      simp [cast]
    have hh := scaled_relation (hv R le_rfl) hc j
    rw [hze,map_zero,mul_one] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left (C_ne_zero.mpr (by exact_mod_cast hn'))

end FloorAdelic.Projection.Rational
