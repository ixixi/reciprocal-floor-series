module

public import FloorAdelic.PowerBounds

/-! The graph construction of FloorAdelic/Graph.lean over ℚ.
A fixed common denominator for the coefficients supplements the power
of the base denominator. Its contribution to each slope is zero. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.GeneralWeights

open FloorRigidity FloorRigidity.Adelic FloorRigidity.Filtration
open FloorRigidity.Relation (Place chart localX controlled_X sum_localX)
open Filter Finset MvPolynomial Real
open scoped Classical

variable {A : Base} {J s : ℕ} [Powers J] {F : Ultrafilter ℕ}
  {u : ℕ → Fin s → ℤ} {G : Fin s → Poly J} {T : Set ℕ} {k : ℕ}

def value (A : Base) (G : Fin s → Poly J) (u : ℕ → Fin s → ℤ) (m : ℕ) :=
  combine G (u m) (sample J (A.X m))

theorem clears_poly (A : Base) (P : Poly J) :
    ∃ k : ℕ, ∃ d : ℤ, d ≠ 0 ∧
      Clears A k (fun m ↦ d * eval (sample J (A.X m)) P) := by
  induction P using MvPolynomial.induction_on with
  | C z =>
    refine ⟨0, z.den, by exact_mod_cast z.den_nz, fun m ↦ ⟨z.num,?_⟩⟩
    simp only [scale, zero_mul, pow_zero, Int.cast_one, Int.cast_natCast, eval_C, one_mul]
    exact (mul_comm _ _).trans ((div_eq_iff (by exact_mod_cast z.den_nz :
      (z.den : ℚ) ≠ 0)).mp z.num_div_den).symm
  | add P R hp hr =>
    obtain ⟨k,d,hd,hk⟩ := hp
    obtain ⟨l,e,he,hl⟩ := hr
    refine ⟨max k l,d*e,mul_ne_zero hd he,fun m ↦ ?_⟩
    obtain ⟨p,hp⟩ := hk.mono (le_max_left k l) m
    obtain ⟨r,hr⟩ := hl.mono (le_max_right k l) m
    refine ⟨e*p+d*r,?_⟩
    dsimp only at hp hr ⊢
    rw [Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,← hp,← hr,map_add]
    ring
  | mul_X P i hp =>
    obtain ⟨k,d,hd,hk⟩ := hp
    cases i with
    | none =>
      refine ⟨k+1,d,hd,fun m ↦ ?_⟩
      obtain ⟨p,hp⟩ := hk m
      refine ⟨p * (A.a : ℤ)^m,?_⟩
      dsimp only at hp ⊢
      rw [map_mul, eval_X, Int.cast_mul, ← hp]
      change _ * (_ * (_ * A.X m)) = _
      have hb : (A.b : ℚ) ≠ 0 := by exact_mod_cast A.b_pos.ne'
      simp only [scale, Base.X, add_mul, one_mul, pow_add, div_pow]
      push_cast
      field_simp
    | some i =>
      refine ⟨k,d,hd,fun m ↦ ?_⟩
      obtain ⟨p,hp⟩ := hk m
      refine ⟨p * floorAtPower (A.X m) i,?_⟩
      dsimp only at hp ⊢
      rw [map_mul,eval_X,← mul_assoc (d : ℚ),← mul_assoc,hp,Int.cast_mul]
      rfl

def factor (A : Base) (k : ℕ) (d : ℤ) (m : ℕ) := scale A k m * d

theorem clears_value (A : Base) (G : Fin s → Poly J) (u : ℕ → Fin s → ℤ) :
    ∃ (k : ℕ) (d : ℤ), d ≠ 0 ∧ ∃ z : ℕ → ℤ,
      ∀ m, (z m : ℚ) = -(factor A k d m : ℚ) * value A G u m := by
  choose l d hd hl using fun i ↦ clears_poly A (G i)
  let k := univ.sup l
  choose w hw using fun (i : Fin s) (m : ℕ) ↦
    (hl i).mono (show l i ≤ k from le_sup (mem_univ i)) m
  refine ⟨k,∏ i, d i,prod_ne_zero_iff.mpr fun i _ ↦ hd i,
    fun m ↦ -∑ i, u m i * (∏ j ∈ univ.erase i, d j) * w i m,fun m ↦ ?_⟩
  simp only [value,combine,Int.cast_neg,Int.cast_sum,Int.cast_mul,← hw,
    neg_mul,Finset.mul_sum,sum_neg_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  rw [factor,← mul_prod_erase _ _ hi,Int.cast_mul,Int.cast_mul]
  ring

variable {d : ℤ}

theorem factor_ne (A : Base) (k : ℕ) (hd : d ≠ 0) (m : ℕ) :
    (factor A k d m : ℚ) ≠ 0 := by
  rw [factor,Int.cast_mul]
  exact mul_ne_zero (scale_ne A k m) (by exact_mod_cast hd)

theorem factor_slope (A : Base) (F : Ultrafilter ℕ) (hF : F.toFilter ≤ atTop)
    (v : Place) (k : ℕ) (d : ℤ) :
    SlopeBound F (fun m ↦ m) v (fun m ↦ (factor A k d m : ℚ)) (scaleCost A k v) := by
  have h : SlopeBound F (fun m ↦ m) v (fun _ ↦ (d : ℚ)) 0 := by
    intro δ hδ
    have ht : Tendsto (fun m : ℕ ↦ δ * (m : ℝ)) F.toFilter atTop :=
      (tendsto_natCast_atTop_atTop.mono_left hF).const_mul_atTop hδ
    filter_upwards [ht.eventually (eventually_ge_atTop (log (av v d)))] with m hm _
    simpa using hm
  simpa only [factor, Int.cast_mul, add_zero] using (scale_slope A F v k).mul h

def graph (A : Base) (k : ℕ) (d : ℤ) (z : ℕ → ℤ) (u : ℕ → Fin s → ℤ) (m : ℕ) :
    Fin (s+1) → ℤ := Fin.cons (z m) (fun i ↦ factor A k d m * u m i)

def equation (G : Fin s → Poly J) : Fin (s+1) → Poly J := Fin.cons 1 G

theorem graph_relation (hd : d ≠ 0) {z : ℕ → ℤ}
    (hz : ∀ m, (z m : ℚ) = -(factor A k d m : ℚ) * value A G u m)
    (hind : Nonvanishing A J T u) :
    PrincipalOn A T (graph A k d z u) (equation G) := by
  have he (P : Fin (s+1) → Poly J) (m : ℕ) :
      combine P (graph A k d z u m) (sample J (A.X m)) =
      factor A k d m * combine (fun i ↦ P i.succ - P 0 * G i) (u m) (sample J (A.X m)) := by
    simp only [combine, Fin.sum_univ_succ, graph, Fin.cons_zero, Fin.cons_succ,
      hz, value, Int.cast_mul, map_sub, map_mul, Finset.mul_sum, Finset.sum_mul,
      neg_mul, sum_neg_distrib]
    rw [← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  constructor
  · apply Eventually.of_forall
    intro m _
    rw [he]
    simp [equation, combine]
  intro P hP
  have h : (fun i : Fin s ↦ P i.succ - P 0 * G i) = 0 := by
    by_contra hn
    apply hP
    refine (hind _ hn).subset ?_
    intro m hm
    have e := hm.2
    rw [he] at e
    exact ⟨hm.1,(mul_eq_zero.mp e).resolve_left (factor_ne _ _ hd _)⟩
  refine ⟨P 0, Fin.cases (by simp [equation]) (fun i ↦ ?_)⟩
  simpa [equation] using sub_eq_zero.mp (show P i.succ - P 0 * G i = 0 from congrFun h i)

variable {t c : ℝ}

theorem graph_bounds (hF : F.toFilter ≤ atTop) {z : ℕ → ℤ}
    (hz : ∀ m, (z m : ℚ) = -(factor A k d m : ℚ) * value A G u m)
    (hu : ∀ i, SlopeBound F (fun m ↦ m) none (fun m ↦ u m i) (c * rate A))
    (ht : SlopeBound F (fun m ↦ m) none (value A G u) t) :
    LocalBounds F (graph A k d z u) (graphCost A s k c t) := by
  intro v i
  cases i using Fin.cases with
  | zero =>
    simp only [graph,graphCost,Fin.cons_zero]
    cases v with
    | some p => exact SlopeBound.zero hF (fun _ ↦ int_integral ∅ _ _ (by simp))
    | none =>
      simp only [ite_true,hz,neg_mul]
      have hn : SlopeBound F (fun m ↦ m) none (fun m ↦ -value A G u m) t := by
        intro δ hd
        filter_upwards [ht δ hd] with m hm hn
        simpa only [map_neg_eq_map] using hm (neg_ne_zero.mp hn)
      simp_rw [← mul_neg]
      exact (factor_slope A F hF none k d).mul hn
  | succ j =>
    simp only [graph,graphCost,Fin.cons_succ,Int.cast_mul]
    apply (factor_slope A F hF v k d).mul
    cases v with
    | some p => exact SlopeBound.zero hF (fun _ ↦ int_integral ∅ _ _ (by simp))
    | none => exact hu j

def graphPivot (i : Fin s) (a : Exp J) : Place → Label J (s+1)
  | none => (i.succ,a)
  | some _ => (0,0)

omit [Powers J] in
theorem graph_pivots (A : Base) (k : ℕ) (c t : ℝ) (i : Fin s) (a : Exp J) :
    (∑ v ∈ places A.primes, localCost A (graphCost A s k c t) v (graphPivot i a v)) =
      scaleCost A k none + c * rate A + a none * rate A := by
  rw [places,sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  simp [graphPivot,localCost,graphCost,localX_real]

/-- Single-row substitution at the real place. Only the coefficient
being replaced needs a leading monomial of high X-degree. -/
theorem independent_weight (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hind : Nonvanishing A J T u)
    (hu : ∀ i, SlopeBound F (fun m ↦ m) none (fun m ↦ u m i) (c * rate A))
    (ht : SlopeBound F (fun m ↦ m) none (value A G u) t)
    {i : Fin s} (hi : G i ≠ 0) :
    (((substituteErrors J (G i)).degreeOf none : ℝ) - (s - 1 : ℝ) * c) * rate A ≤ t := by
  obtain ⟨k,d,hd,z,hz⟩ := clears_value A G u
  let w : Exp J → ℝ := fun a ↦ a none
  have hw : ∀ a b, w (a+b) = w a + w b := by simp [w]
  obtain ⟨a,ha⟩ := exists_leads w ((map_ne_zero_iff _ (shift_injective 1)).mpr hi)
  have hp (v : Place) : ∃ f : Exp J → ℝ, (∀ a b, f (a+b) = f a + f b) ∧
      Leads f (shift J (chart v) (equation G (graphPivot i a v).1)) (graphPivot i a v).2 := by
    refine ⟨w,hw,?_⟩
    cases v with
    | none => simpa [equation,chart,graphPivot] using ha
    | some p => simp [equation,chart,graphPivot,Leads]
  have he := exchange hF hT (graph_bounds hF hz hu ht) (graph_relation hd hz hind) hp
  rw [graph_total, graph_pivots] at he
  have hd : (substituteErrors J (G i)).degreeOf none ≤ a none := by
    rw [← shift_one,degreeOf_eq_sup]
    exact Finset.sup_le fun b hb ↦ Nat.cast_le.mp (ha.max hb)
  have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd : (_:ℝ) ≤ _)
    (show 0 ≤ rate A from A.rate_pos.le)
  linarith

end FloorAdelic.GeneralWeights
