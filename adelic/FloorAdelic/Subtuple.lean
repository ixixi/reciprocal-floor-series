module

public import FloorAdelic.Failure

/-! Rational rows and arbitrary subtuples at a cut. A word is fixed for
each length before any infinite restriction is made. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Homogeneous

open Projection Approx MvPolynomial Finset FloorRigidity Filter Real
open ReciprocalFloorSeries ReciprocalFloorSeries.Bounds
open scoped Classical
attribute [local instance] cubicWeights

variable {r D t s k L M : ℕ} {A : Base} {S : Set (Fin r → ℚ)}
  {e : Fin t ≃ Word r D} {d : ℚ} {T U : Set ℕ}
  {a : ℕ → ℕ → Fin r → ℚ}

def dot (v : Fin k → ℤ) (q : Fin k → ℤ) : ℤ := ∑ i, v i * q i

/-- A nonzero polynomial relation on infinitely many rows of the selected
family yields one fixed nonzero integral relation on all of it. -/
theorem relation_of_basis {w : ℕ → Fin t → ℤ} {z : ℕ → Fin s → ℤ}
    (hz : IndependentOn A L U z) (hf : Fixed U w z) (f : Fin k → Fin t)
    {g : Fin k → Form L} (hg : g ≠ 0)
    (h : {m ∈ U | value A g (fun n ↦ w n ∘ f) m = 0}.Infinite) :
    ∃ q : Fin k → ℤ, q ≠ 0 ∧ ∀ m ∈ U, dot (w m ∘ f) q = 0 := by
  obtain ⟨_,N,_,hn⟩ := hf.represents A L
  have hr := hn.represents.rows f
  have he := hr.elim (g := g) hz h (fun _ hm ↦ hm.1) (fun _ hm ↦ hm.2)
  obtain ⟨q,hq,hq'⟩ := disjoint_row (U := fun _ ↦ False)
    (W := fun i j ↦ (C (N (f i) j) : Form L))
    (fun _ _ _ _ ↦ by rw [pderiv_C]) (fun _ ha ↦ ha.elim) hg he
  refine ⟨q,hq,fun m hm ↦ ?_⟩
  have hh := hr.vanish (g := fun i ↦ C (q i)) hq' m hm
  simp only [value,weighted,evalZ,eval₂Hom_C,Int.coe_castRingHom] at hh
  unfold dot
  exact_mod_cast hh

/-- The homogeneous coordinates at length n use the n-th prescribed word. -/
def coordinates (A : Base) (e : Fin t ≃ Word r D) (d : ℚ)
    (a : ℕ → ℕ → Fin r → ℚ) (n : ℕ) := state e (raw A d (a n) n)

/-- The same word is used at every cut B preceding the test position n+B. -/
def cutWord (A : Base) (e : Fin t ≃ Word r D) (d : ℚ)
    (a : ℕ → ℕ → Fin r → ℚ) (T : Set ℕ) (B m : ℕ) (y : Fin t → ℤ) :=
  ∃ n, n+B ∈ T ∧ stages n = m ∧ state e (raw A d (a (n+B)) n) = y

variable (ha : ∀ n ∈ T, ∀ i < n, a n i ∈ S)
include ha

theorem cut_earlier : Earlier A e (encode d '' S) (cutWord A e d a T) := by
  intro B R
  filter_upwards [eventually_ge_atTop (stages R)] with _ hm y hy
  obtain ⟨n,ht,rfl,rfl⟩ := hy
  have hmon : StrictMono stages :=
    fun _ _ h ↦ pow_right_strictMono₀ (by decide : 1 < (3:ℕ)) (Nat.add_lt_add_right h 1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (hmon.le_iff_le.mp hm)
  simp only [add_comm R k] at *
  refine ⟨stages k,fun j ↦ raw A d (a (k+R+B)) (k+j),
    fun j ↦ encode d (a (k+R+B) (k+j)),stages_add k R,
    raw_path A d (fun i hi ↦ ha _ ht i (by omega)),rfl,k,?_⟩
  rw [show k+(B+R) = k+R+B by omega]
  exact ⟨ht,rfl,rfl⟩

theorem cut_later : Later A e (encode d '' S) (cutWord A e d a T) := by
  intro B m y hy
  obtain ⟨n,ht,rfl,rfl⟩ := hy
  exact ⟨fun j ↦ raw A d (a (n+B)) (n+j),fun j ↦ encode d (a (n+B) (n+j)),
    raw_path A d (ha _ ht),rfl,n+B,ht,stages_add n B,rfl⟩

theorem cut_bounded (hm : LetterBound A S d M) :
    Bounded A (cutWord A e d a T) (M*D : ℕ) := by
  intro B V u hu ε hε
  refine Eventually.of_forall fun m h i ↦ ?_
  obtain ⟨n,ht,rfl,he⟩ := hu m h
  rw [← he,stages,power_real]
  have hlog := log_nonneg (height_one (base_gt A) n)
  by_cases hz : state e (raw A d (a (n+B)) n) i = 0
  · rw [hz,Int.cast_zero,abs_zero,log_zero]
    exact mul_nonneg (by positivity) hlog
  have hpos : 0 < |(state e (raw A d (a (n+B)) n) i : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast hz)
  apply (log_le_log hpos (state_bound e hm (fun j hj ↦ ha _ ht j (by omega)) i)).trans
  rw [log_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) hlog

/-- Select once, before specifying either the coordinate subtuple or the row.
The set V is a subset of the original indices, with the same prescribed words. -/
theorem select_subtuples (A : Base) (e : Fin t ≃ Word r D) (d : ℚ) (L : ℕ)
    (ht : T.Infinite) (hS : S.Finite) :
    ∃ V ⊆ T, V.Infinite ∧ ∀ (k : ℕ) (f : Fin k → Fin t) (g : Fin k → Form L), g ≠ 0 →
      {n ∈ V | weighted g (coordinates A e d a n ∘ f)
        (original L (A.X (stages n))) = 0}.Infinite →
      ∃ q : Fin k → ℤ, q ≠ 0 ∧ ∀ n ∈ V, dot (coordinates A e d a n ∘ f) q = 0 := by
  have hmon : StrictMono stages :=
    fun _ _ h ↦ pow_right_strictMono₀ (by decide : 1 < (3:ℕ)) (Nat.add_lt_add_right h 1)
  obtain ⟨M,hm⟩ := bound_letters A hS d
  have hp : Occurs (cutWord A e d a T) 0 (stages '' T)
      (coordinates A e d a ∘ Function.invFun stages) := by
    rintro _ ⟨n,hn,rfl⟩
    exact ⟨n,hn,rfl,by rw [Function.comp_apply,Function.leftInverse_invFun hmon.injective n]; rfl⟩
  obtain ⟨U,w,s,b,hi,hw,_,hz,hf⟩ := basis_at_test L (ht.image hmon.injective.injOn)
    (hS.image (encode d)) hp (cut_bounded ha hm) (Nat.cast_nonneg _)
    (cut_earlier ha) (cut_later ha)
  let V := {n ∈ T | stages n ∈ U ∧ coordinates A e d a n = w (stages n)}
  have hv : V.Infinite := by
    intro h
    apply hi
    refine (h.image stages).subset fun m hmem ↦ ?_
    obtain ⟨n,hn,rfl,he⟩ := hw m hmem
    exact ⟨n,⟨hn,hmem,he⟩,rfl⟩
  refine ⟨V,fun _ h ↦ h.1,hv,?_⟩
  intro k f g hg h
  have hh : {m ∈ U | value A g (fun n ↦ w n ∘ f) m = 0}.Infinite := by
    refine (h.image hmon.injective.injOn).mono ?_
    rintro _ ⟨n,⟨hn,he⟩,rfl⟩
    rw [hn.2.2] at he
    exact ⟨hn.2.1,he⟩
  obtain ⟨q,hq,hq'⟩ := relation_of_basis hz hf f hg hh
  exact ⟨q,hq,fun n hn ↦ by rw [hn.2.2]; exact hq' _ hn.2.1⟩

end FloorAdelic.Homogeneous
