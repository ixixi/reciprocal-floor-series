module

public import FloorAdelic.Residues
public import FloorAdelic.Pair

/-! Passage from polynomial relations at the earlier cut to integral
relations at the later cut. The number of skipped stages depends only
on the base, the number of columns and their common height bound. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Projection
open FloorRigidity FloorRigidity.Relation MvPolynomial Finset Filter Real
open scoped Classical

variable {A : Base} {J R s r : ℕ} {c : ℝ} {T : Set ℕ}
attribute [local instance] cubicWeights

def Gap (A : Base) (s : ℕ) (c : ℝ) (R : ℕ) : Prop :=
  0 ≤ c ∧ (s:ℝ) * c < 3^R ∧ s * c < log A.b / rate A * 3^R

theorem gap_exists (A : Base) (s : ℕ) (hc : 0 ≤ c) : ∃ R, Gap A s c R := by
  have hb : 0 < log A.b / rate A :=
    div_pos (log_pos (by exact_mod_cast A.nonintegral)) A.rate_pos
  have ht := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)
  exact ((ht.eventually (eventually_gt_atTop ((s:ℝ)*c))).and
    ((ht.const_mul_atTop hb).eventually (eventually_gt_atTop ((s:ℝ)*c)))).exists.imp
      fun _ h ↦ ⟨hc,h⟩

def Height (A : Base) (T : Set ℕ) (u : ℕ → Fin s → ℤ) (c : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, m ∈ T → ∀ i,
      log |(u m i : ℝ)| ≤ (c + ε) * log (A.X m : ℝ)

theorem short_relation {u : ℕ → Fin s → ℤ} {g : Fin s → Form J}
    (ht : T.Infinite) (hc : Gap A s c R) (hu : Height A T u c)
    (hg : GeneratesRelations A T u g)
    (hp : ∀ d : Form J, (∀ i, d ∣ g i) → IsUnit d) : Short R g := by
  have hb : 0 < log A.b / rate A :=
    div_pos (log_pos (by exact_mod_cast A.nonintegral)) A.rate_pos
  have he := primitive_degree_bound ht hc.1 hu hg hp
  have hle : (s - 1 : ℝ) * c ≤ s * c :=
    mul_le_mul_of_nonneg_right (by linarith) hc.1
  intro a
  constructor
  · have h : (rowDegree g : ℝ) < 3^R := by
      apply lt_of_mul_lt_mul_left _ hb.le
      linarith [hc.2.2, Nat.cast_nonneg (α := ℝ) (errDegree g)]
    have hl : rowDegree g < 3^R := by exact_mod_cast h
    exact lt_of_le_of_lt (le_sup (f := fun i ↦ (g i).degreeOf none) (mem_univ a)) hl
  · have h : (errDegree g : ℝ) < 3^R := by
      linarith [hc.2.1, mul_nonneg hb.le (Nat.cast_nonneg (α := ℝ) (rowDegree g))]
    have hl : errDegree g < 3^R := by exact_mod_cast h
    rw [Relation.shift_one]
    exact lt_of_le_of_lt (le_sup (f := fun i ↦ (inErrorCoordinates J (g i)).degreeOf none)
      (mem_univ a)) hl

/-- A nonzero common denominator may depend on the stage. -/
def Represents (A : Base) (T : Set ℕ) (M : Fin s → Fin r → Form J)
    (u : ℕ → Fin s → ℤ) (z : ℕ → Fin r → ℤ) :=
  ∀ m ∈ T, ∃ h : ℚ, h ≠ 0 ∧ ∀ a, h * u m a = value A (M a) z m

variable {u : ℕ → Fin s → ℤ} {z : ℕ → Fin r → ℤ} {M : Fin s → Fin r → Form J}

theorem Represents.elim (hu : Represents A T M u z) (hz : IndependentOn A J T z)
    {S : Set ℕ} (hs : S.Infinite) (hst : S ⊆ T) {g : Fin s → Form J}
    (hg : ∀ m ∈ S, value A g u m = 0) : ∀ j, ∑ a, M a j * g a = 0 := by
  suffices h : (fun j ↦ ∑ a, M a j * g a) = 0 from congrFun h
  by_contra hn
  apply hs
  refine (hz _ hn).subset fun m hm ↦ ⟨hst hm,?_⟩
  obtain ⟨h,_,hh⟩ := hu m (hst hm)
  rw [← recombine g M _ _ _ h hh, show weighted g (u m) (original J (A.X m)) = 0
    from hg m hm, mul_zero]

theorem Represents.vanish (hu : Represents A T M u z) {g : Fin s → Form J}
    (he : ∀ j, ∑ a, M a j * g a = 0) (m) (hm : m ∈ T) : value A g u m = 0 := by
  obtain ⟨h,hn,hh⟩ := hu m hm
  apply (mul_eq_zero.mp _).resolve_left hn
  unfold value
  rw [recombine g M _ _ _ h hh]
  simp only [weighted,he,map_zero,mul_zero,sum_const_zero]

theorem Represents.dependent (hu : Represents A T M u z) (ht : T.Infinite) (hr : r < s) :
    ¬ IndependentOn A J T u := by
  have h : ¬LinearIndependent (Form J) M := by
    intro hi
    have hl := hi.fintype_card_le_finrank
    simp only [Module.finrank_pi,Fintype.card_fin] at hl
    exact hr.not_ge hl
  obtain ⟨g,hg,i,hi⟩ := Fintype.not_linearIndependent_iff.mp h
  have he (j) : ∑ a, M a j * g a = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm, Pi.zero_apply] using
      congrFun hg j
  intro hind
  exact ht ((hind g (fun h ↦ hi (congrFun h i))).subset
    (fun m hm ↦ ⟨hm,hu.vanish he m hm⟩))

/-- Any dependence, with no restriction on the dimension of its
kernel, yields an integral relation on the last matrix. -/
theorem descend_relation {W : ℕ → Fin s → Fin r → Form J}
    (_ht : T.Infinite) (hc : Gap A s c R) (hb : Height A T u c)
    (hz : IndependentOn A J T z) (hu : Represents A T (W 0) u z)
    (hw : Steps R W) (hm : ∀ a j, Multiple R (W R a j))
    (hd : ¬IndependentOn A J T u) :
    ∃ d : Fin s → ℤ, d ≠ 0 ∧ ∀ j, ∑ a, W R a j * C (d a) = 0 := by
  induction s with
  | zero =>
    exact (hd fun g hn ↦ (hn (funext fun i ↦ Fin.elim0 i)).elim).elim
  | succ s ih =>
    by_cases h : IndependentOn A J T (fun m i ↦ u m i.succ)
    · obtain ⟨S,g,hst,hs,hg,hp,hg',_⟩ := exists_primitive_generator
        (fun _ h ↦ atPower_ne _ h) h hd
      have hb' : Height A S u c :=
        fun ε he ↦ (hb ε he).mono fun _ h hmem ↦ h (hst hmem)
      exact descend hw hm (short_relation hs hc hb' hg' hp)
        (fun he ↦ hg (congrFun he 0)) (hu.elim hz hs hst hg'.1)
    have hc' : Gap A s c R := by
      have hl := mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ s) : (s:ℝ) ≤ ↑(s+1)) hc.1
      exact ⟨hc.1,hl.trans_lt hc.2.1,hl.trans_lt hc.2.2⟩
    let V := fun k (a : Fin s) ↦ W k a.succ
    have hv : Steps R V := by
      intro k hk
      obtain ⟨i,d,hi,hz,hl⟩ := hw k hk
      exact ⟨i,d,hi,fun a ↦ hz a.succ, fun a ↦ hl a.succ⟩
    have hr : Represents A T (V 0) (fun m i ↦ u m i.succ) z := by
      intro m hm
      obtain ⟨q,hq,he⟩ := hu m hm
      exact ⟨q,hq,fun a ↦ he a.succ⟩
    obtain ⟨d,hd,he⟩ := ih hc' (fun ε he ↦ (hb ε he).mono fun m hb hm a ↦ hb hm a.succ)
      hr hv (fun a ↦ hm a.succ) h
    refine ⟨Fin.cons 0 d,fun hh ↦ hd (funext fun a ↦ ?_),fun j ↦ ?_⟩
    · simpa using congrFun hh a.succ
    · simpa only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,map_zero,mul_zero,
        zero_add] using he j

end FloorAdelic.Projection
