module

public import FloorAdelic.Exchange

/-! Adjoin one polynomial value to a family of independent integer
sequences. Its graph has a principal kernel with a unit coefficient. -/

@[expose] public section
noncomputable section
namespace FloorAdelic

open Filter Finset MvPolynomial Real FloorRigidity FloorRigidity.Adelic
open FloorRigidity.Relation
open scoped Classical

variable {A : Base} {J s : ℕ} [Weights J] {F : Ultrafilter ℕ}
  {u : ℕ → Fin s → ℤ} {G : Fin s → Form J} {T : Set ℕ} {k : ℕ}

def value (A : Base) (G : Fin s → Form J) (u : ℕ → Fin s → ℤ) (m : ℕ) :=
  weighted G (u m) (original J (A.X m))

def scale (A : Base) (k m : ℕ) : ℤ := (A.b : ℤ) ^ (k*m)

theorem scale_ne (A : Base) (k m : ℕ) : (scale A k m : ℚ) ≠ 0 := by
  have hb := A.b_pos
  unfold scale
  positivity

def Clears (A : Base) (k : ℕ) (z : ℕ → ℚ) :=
  ∀ m, ∃ n : ℤ, (scale A k m : ℚ) * z m = n

theorem Clears.mono {l : ℕ} {z : ℕ → ℚ} (h : Clears A k z) (hl : k ≤ l) :
    Clears A l z := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hl
  intro m
  obtain ⟨n,hn⟩ := h m
  refine ⟨scale A j m * n, ?_⟩
  rw [Int.cast_mul, ← hn, ← mul_assoc, ← Int.cast_mul]
  simp only [scale, ← pow_add, add_mul, add_comm]

theorem clears_poly (A : Base) (P : Form J) :
    ∃ k : ℕ, Clears A k (fun m ↦ evalZ (original J (A.X m)) P) := by
  induction P using MvPolynomial.induction_on with
  | C z => exact ⟨0, fun _ ↦ ⟨z, by simp [scale,evalZ]⟩⟩
  | add P R hp hr =>
    obtain ⟨k,hk⟩ := hp
    obtain ⟨l,hl⟩ := hr
    refine ⟨max k l,fun m ↦ ?_⟩
    obtain ⟨p,hp⟩ := hk.mono (le_max_left k l) m
    obtain ⟨r,hr⟩ := hl.mono (le_max_right k l) m
    exact ⟨p+r, by dsimp only at hp hr ⊢; rw [map_add, mul_add, hp, hr, Int.cast_add]⟩
  | mul_X P i hp =>
    obtain ⟨k,hk⟩ := hp
    cases i with
    | none =>
      refine ⟨k+1,fun m ↦ ?_⟩
      obtain ⟨p,hp⟩ := hk m
      refine ⟨p * (A.a : ℤ)^m,?_⟩
      dsimp only at hp ⊢
      rw [map_mul, evalZ_X, Int.cast_mul, ← hp]
      change _ * (_ * A.X m) = _
      have hb : (A.b : ℚ) ≠ 0 := by exact_mod_cast A.b_pos.ne'
      simp only [scale, Base.X, add_mul, one_mul, pow_add, div_pow]
      push_cast
      field_simp
    | some i =>
      refine ⟨k,fun m ↦ ?_⟩
      obtain ⟨p,hp⟩ := hk m
      exact ⟨p * floors (A.X m) i,by dsimp only at hp ⊢; rw [map_mul, evalZ_X, ← mul_assoc,hp,Int.cast_mul]; rfl⟩

theorem clears_value (A : Base) (G : Fin s → Form J) (u : ℕ → Fin s → ℤ) :
    ∃ k : ℕ, ∃ z : ℕ → ℤ, ∀ m, (z m : ℚ) = -(scale A k m : ℚ) * value A G u m := by
  choose d hd using fun i ↦ clears_poly A (G i)
  let k := univ.sup d
  choose w hw using fun (i : Fin s) (m : ℕ) ↦
    (hd i).mono (show d i ≤ k from le_sup (mem_univ i)) m
  refine ⟨k,fun m ↦ -∑ i, u m i * w i m,fun m ↦ ?_⟩
  simp only [value,weighted,Int.cast_neg, Int.cast_sum, Int.cast_mul, ← hw,
    neg_mul, Finset.mul_sum, sum_neg_distrib]
  congr 1
  exact sum_congr rfl fun i _ ↦ by ring

def graph (A : Base) (k : ℕ) (z : ℕ → ℤ) (u : ℕ → Fin s → ℤ) (m : ℕ) :
    Fin (s+1) → ℤ := Fin.cons (z m) (fun i ↦ scale A k m * u m i)

def equation (G : Fin s → Form J) : Fin (s+1) → Form J := Fin.cons 1 G

theorem graph_relation {z : ℕ → ℤ}
    (hz : ∀ m, (z m : ℚ) = -(scale A k m : ℚ) * value A G u m)
    (hind : IndependentOn A J T u) :
    GeneratesRelations A T (graph A k z u) (equation G) := by
  have he (P : Fin (s+1) → Form J) (m : ℕ) :
      weighted P (graph A k z u m) (original J (A.X m)) =
      scale A k m * weighted (fun i ↦ P i.succ - P 0 * G i) (u m) (original J (A.X m)) := by
    simp only [weighted, Fin.sum_univ_succ, graph, Fin.cons_zero, Fin.cons_succ,
      hz, value, Int.cast_mul, map_sub, map_mul, Finset.mul_sum, Finset.sum_mul,
      neg_mul, sum_neg_distrib]
    rw [← sum_neg_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  constructor
  · intro m _
    rw [he]
    simp [equation, weighted]
  intro P hP
  have h : (fun i : Fin s ↦ P i.succ - P 0 * G i) = 0 := by
    by_contra hn
    apply hP
    refine (hind _ hn).subset ?_
    intro m hm
    have e := hm.2
    rw [he] at e
    exact ⟨hm.1,(mul_eq_zero.mp e).resolve_left (scale_ne _ _ _)⟩
  refine ⟨P 0, Fin.cases (by simp [equation]) (fun i ↦ ?_)⟩
  simpa [equation] using sub_eq_zero.mp (show P i.succ - P 0 * G i = 0 from congrFun h i)


def scaleCost (A : Base) (k : ℕ) (v : Place) : ℝ := k * log (av v A.b)

theorem scale_sum (A : Base) (k : ℕ) : ∑ v ∈ places A.primes, scaleCost A k v = 0 := by
  have hb : (A.b : ℚ) ≠ 0 := by exact_mod_cast A.b_pos.ne'
  have hin : (A.b : ℚ)⁻¹ ∈ away A.b := ⟨1,1,by simp [hb]⟩
  have hu := sum_log_nonneg (away_integral A.b_pos.ne' A.right_primes hin) (inv_ne_zero hb)
  simp only [map_inv₀,log_inv,sum_neg_distrib,neg_nonneg] at hu
  simp only [scaleCost, ← Finset.mul_sum,
    le_antisymm hu (sum_log_nonneg (SIntegral.nat A.primes _) hb), mul_zero]

theorem scale_slope (A : Base) (F : Ultrafilter ℕ) (v : Place) (k : ℕ) :
    SlopeBound F (fun m ↦ m) v (fun m ↦ (scale A k m : ℚ)) (scaleCost A k v) := by
  intro δ hd
  apply Eventually.of_forall
  intro m _
  simp only [scale,Int.cast_pow, Int.cast_natCast, map_pow, log_pow, Nat.cast_mul, scaleCost]
  linarith [mul_nonneg hd.le (Nat.cast_nonneg (α := ℝ) m)]

variable {t c : ℝ}

def graphCost (A : Base) (s k : ℕ) (c t : ℝ) (v : Place) : Fin (s+1) → ℝ :=
  Fin.cons (if v = none then scaleCost A k v + t else 0)
    (fun _ ↦ scaleCost A k v + if v = none then c * rate A else 0)

theorem graph_bounds (hF : F.toFilter ≤ atTop) {z : ℕ → ℤ}
    (hz : ∀ m, (z m : ℚ) = -(scale A k m : ℚ) * value A G u m)
    (hu : Budget A F u c)
    (ht : SlopeBound F (fun m ↦ m) none (value A G u) t) :
    LocalBounds F (graph A k z u) (graphCost A s k c t) := by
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
      exact (scale_slope A F none k).mul hn
  | succ j =>
    simp only [graph,graphCost,Fin.cons_succ,Int.cast_mul]
    apply (scale_slope A F v k).mul
    cases v with
    | some p => exact SlopeBound.zero hF (fun _ ↦ int_integral ∅ _ _ (by simp))
    | none =>
      intro δ hd
      filter_upwards [hu δ hd] with m hm _
      simpa only [av_none,Rat.cast_intCast,ite_true] using hm j

theorem graph_total (A : Base) (s k : ℕ) (c t : ℝ) :
    (∑ v ∈ places A.primes, ∑ i, graphCost A s k c t v i) =
      scaleCost A k none + t + s * (c * rate A) := by
  simp only [graphCost,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [sum_add_distrib, ← Finset.mul_sum, sum_add_distrib, scale_sum, zero_add]
  rw [places,sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h),
    sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  simp

def graphPivot (i : Fin s) (a : Exp J) : Place → Label J (s+1)
  | none => (i.succ,a)
  | some _ => (0,0)

omit [Weights J] in
theorem graph_pivots (A : Base) (k : ℕ) (c t : ℝ) (i : Fin s) (a : Exp J) :
    (∑ v ∈ places A.primes, localCost A (graphCost A s k c t) v (graphPivot i a v)) =
      scaleCost A k none + c * rate A + a none * rate A := by
  rw [places,sum_insert (by simp), sum_image (fun _ _ _ _ h ↦ Option.some.inj h)]
  simp [graphPivot,localCost,graphCost,localX_real]

/-- Single-row substitution at the real place. Only the coefficient
being replaced needs a leading monomial of high X-degree. -/
theorem independent_weight (hF : F.toFilter ≤ atTop) (hT : ∀ᶠ m in F.toFilter, m ∈ T)
    (hind : IndependentOn A J T u) (hu : Budget A F u c)
    (ht : SlopeBound F (fun m ↦ m) none (value A G u) t)
    {i : Fin s} (hi : G i ≠ 0) :
    (((inErrorCoordinates J (G i)).degreeOf none : ℝ) - (s - 1 : ℝ) * c) * rate A ≤ t := by
  obtain ⟨k,z,hz⟩ := clears_value A G u
  let w : Exp J → ℝ := fun a ↦ a none
  have hw : ∀ a b, w (a+b) = w a + w b := by simp [w]
  obtain ⟨a,ha⟩ := exists_leads w ((map_ne_zero_iff _ (shift_injective 1)).mpr hi)
  have hp (v : Place) : ∃ f : Exp J → ℝ, (∀ a b, f (a+b) = f a + f b) ∧
      Leads f (shift J (chart v) (equation G (graphPivot i a v).1)) (graphPivot i a v).2 := by
    refine ⟨w,hw,?_⟩
    cases v with
    | none => simpa [equation,chart,graphPivot] using ha
    | some p => simp [equation,chart,graphPivot,Leads]
  have he := exchange hF hT (graph_bounds hF hz hu ht) (graph_relation hz hind) hp
  rw [graph_total, graph_pivots] at he
  have hd : (inErrorCoordinates J (G i)).degreeOf none ≤ a none := by
    rw [← shift_one,degreeOf_eq_sup]
    exact Finset.sup_le fun b hb ↦ Nat.cast_le.mp (ha.max hb)
  have hle := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hd : (_:ℝ) ≤ _)
    (show 0 ≤ rate A from A.rate_pos.le)
  linarith

end FloorAdelic
