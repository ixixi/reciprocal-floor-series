module

public import FloorAdelic.Partial

/-! A counterexample can be viewed from either end of every fixed
preceding block. Its prefix height bound does not depend on the cut. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Projection Approx MvPolynomial Finset FloorRigidity Filter Real
open ReciprocalFloorSeries ReciprocalFloorSeries.Bounds ReciprocalFloorSeries.Family
open scoped Classical

variable {r D t n L M : ℕ} {A : Base} {S : Set (Fin r → ℚ)}
  {e : Fin t ≃ Word r D} {d : ℚ} {a : ℕ → Fin r → ℚ}
  {P : MvPolynomial (Fin r) ℚ} {K : ℝ}

def Failure (A : Base) (e : Fin t ≃ Word r D) (S : Set (Fin r → ℚ)) (d : ℚ)
    (P : MvPolynomial (Fin r) ℚ) (K : ℝ) (L B m : ℕ) (y : Fin t → ℤ) :=
  ∃ n a, stages n = m ∧ (∀ i < n+B+L, a i ∈ S) ∧
    aeval (partialSums (base A) a (n+B)) P ≠ 0 ∧
    |aeval (partialSums (base A) a (n+B+L)) P| ≤ K / height (base A) (n+B+L) ∧
    state e (raw A d a n) = y

theorem earlier : Earlier A e (encode d '' S) (Failure A e S d P K L) := by
  intro B R
  filter_upwards [eventually_ge_atTop (stages R)] with _ hm y hy
  obtain ⟨n,a,rfl,ha,hn,hs,rfl⟩ := hy
  have hmon : StrictMono stages :=
    fun _ _ h ↦ pow_right_strictMono₀ (by decide : 1 < (3:ℕ)) (Nat.add_lt_add_right h 1)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (hmon.le_iff_le.mp hm)
  simp only [add_comm R k] at *
  refine ⟨stages k,fun j ↦ raw A d a (k+j),fun j ↦ encode d (a (k+j)),
    stages_add k R,raw_path A d (fun i hi ↦ ha i (by omega)),rfl,k,a,rfl,?_⟩
  rw [show k+(B+R) = k+R+B by omega]
  exact ⟨ha,hn,hs,rfl⟩

theorem later_path : Later A e (encode d '' S) (Failure A e S d P K L) := by
  intro B m y hy
  obtain ⟨n,a,rfl,ha,hn,hs,rfl⟩ := hy
  exact ⟨fun j ↦ raw A d a (n+j),fun j ↦ encode d (a (n+j)),
    raw_path A d (fun i hi ↦ ha i (by omega)),rfl,n+B,a,stages_add n B,ha,hn,hs,rfl⟩

theorem state_bound (e : Fin t ≃ Word r D) (hm : LetterBound A S d M)
    (ha : ∀ j < n, a j ∈ S) (i : Fin t) :
    |(state e (raw A d a n) i : ℝ)| ≤ height (base A) n ^ (M*D) := by
  rw [state,Int.cast_prod,abs_prod,pow_mul]
  apply le_trans (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
    (fun k _ ↦ raw_bound hm ha (e i k)))
  simp

theorem bounded (hm : LetterBound A S d M) :
    Bounded A (Failure A e S d P K L) (M*D : ℕ) := by
  intro B T u hu ε hε
  refine Eventually.of_forall fun m h i ↦ ?_
  obtain ⟨n,a,rfl,ha,_,_,he⟩ := hu m h
  rw [← he,stages,power_real]
  have hx := height_one (base_gt A) n
  have hlog := log_nonneg hx
  by_cases hz : state e (raw A d a n) i = 0
  · rw [hz,Int.cast_zero,abs_zero,log_zero]
    exact mul_nonneg (by positivity) hlog
  have hpos : 0 < |(state e (raw A d a n) i : ℝ)| :=
    abs_pos.mpr (by exact_mod_cast hz)
  apply (log_le_log hpos (state_bound e hm (fun j hj ↦ ha j (by omega)) i)).trans
  rw [log_pow]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) hlog

theorem failures (A : Base) (e : Fin t ≃ Word r D) (d : ℚ)
    (h : ¬ ∀ᶠ n in atTop, ∀ a : ℕ → Fin r → ℚ, (∀ j < n+L, a j ∈ S) →
      |aeval (partialSums (base A) a (n+L)) P| ≤ K / height (base A) (n+L) →
      aeval (partialSums (base A) a n) P = 0) :
    ∃ T u, T.Infinite ∧ Occurs (Failure A e S d P K L) 0 T u := by
  let T := {m | ∃ y, Failure A e S d P K L 0 m y}
  have hf : ∃ᶠ m in atTop, m ∈ T := by
    intro hh
    apply h
    filter_upwards [stages_top.eventually hh] with n hn a ha hs
    by_contra he
    exact hn ⟨_,n,a,rfl,ha,he,hs,rfl⟩
  choose! u hu using (show ∀ m ∈ T, ∃ y, Failure A e S d P K L 0 m y from fun _ h ↦ h)
  exact ⟨T,u,Nat.frequently_atTop_iff_infinite.mp hf,hu⟩

end FloorAdelic.Homogeneous
