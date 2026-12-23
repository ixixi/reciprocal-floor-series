module

public import FloorAdelic.Criterion
public import FloorAdelic.Spectrum
public import ReciprocalFloorSeries.IntegerBase

/-! Splitting into residue classes gives algebraically independent
numbers whose individual exponents differ from that of their sum. -/

@[expose] public section
noncomputable section
namespace FloorAdelic
open ReciprocalFloorSeries ReciprocalFloorSeries.Family Filter Finset
open scoped ENNReal

variable {k : ℕ} {x : ℚ}

/-- Position n is stage j=n+1 in the paper. -/
def residueRows (k : ℕ) (n : ℕ) (i : Fin k) : ℚ :=
  if n % k = i.val then 1 else 0

private theorem residue_finite (k : ℕ) : (Set.range (residueRows k)).Finite := by
  let f (n : Option (Fin k)) := fun i : Fin k ↦ if n = some i then (1:ℚ) else 0
  apply (Set.finite_range f).subset
  rintro _ ⟨n,rfl⟩
  by_cases hk : k = 0
  · subst k
    exact ⟨none,funext fun i ↦ Fin.elim0 i⟩
  · refine ⟨some ⟨n%k,Nat.mod_lt _ (by omega)⟩,funext fun i ↦ ?_⟩
    simp [f,residueRows,Fin.ext_iff]

private theorem residue_frequently (i : Fin k) :
    ∃ᶠ n in atTop, n % k = i.val := by
  rw [frequently_atTop]
  intro n
  have hk : 1 ≤ k := by have := i.isLt; omega
  have hi := Nat.mul_le_mul_right n hk
  refine ⟨k*n+i.val,by omega,?_⟩
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt i.isLt]

theorem residue_independent (hx : 1 < x) (hb : x.den ≠ 1) (k : ℕ) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i ↦ (sums x (residueRows k) i : ℂ)) := by
  apply algebraic_independence hx hb (residue_finite k)
  intro c hc
  obtain ⟨i,hi⟩ : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hc (funext h)
  refine (residue_frequently i).mono fun n hn ↦ ?_
  simpa [residueRows,hn,← Fin.ext_iff] using hi

theorem residue_exponent (hx : 1 < x) (hb : x.den ≠ 1) (i : Fin k) :
    exponent (sums x (residueRows k) i) = ENNReal.ofReal (3^k - 1) := by
  have hs (n : ℕ) : residueRows k n i ≠ 0 ↔ n%k = i.val := by simp [residueRows]
  have hf := (residue_frequently i).mono fun n hn ↦ (hs n).mpr hn
  have hfin : (Set.range fun n ↦ residueRows k n i).Finite :=
    (residue_finite k).image (fun z ↦ z i) |>.subset
      (by rintro _ ⟨n,rfl⟩; exact ⟨_,⟨n,rfl⟩,rfl⟩)
  rw [sums,exponent_eq hx hb hfin hf,← growth_eq_subsequence hf]
  exact growth_residue i.isLt hs

theorem residue_sum (hx : 1 < x) (hk : 0 < k) :
    ∑ i, sums x (residueRows k) i = series x (fun _ ↦ 1) := by
  have ha : (1:ℝ) < x := by exact_mod_cast hx
  let f := fun i n ↦ (residueRows k n i : ℝ) * weight x n
  have hf : ∀ i ∈ univ, Summable (f i) := by
    intro i _
    refine Summable.of_nonneg_of_le ?_ ?_ (Bounds.weight_summable ha)
    · intro n
      simp only [f,residueRows,weight]
      split <;> simp
    · intro n
      simp only [f,residueRows,weight]
      split <;> simp
  change (∑ i, ∑' n, f i n) = _
  rw [← Summable.tsum_finsetSum hf]
  apply tsum_congr
  intro n
  let i : Fin k := ⟨n%k,Nat.mod_lt n hk⟩
  rw [sum_eq_single i]
  · simp [f,residueRows,i]
  · intro j _ hj
    have hn : n%k ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    simp [f,residueRows,hn]
  · simp

theorem residue_sum_exponent (hx : 1 < x) (hb : x.den ≠ 1) (hk : 0 < k) :
    exponent (∑ i, sums x (residueRows k) i) = 2 := by
  have ha : ∃ᶠ _ : ℕ in atTop, (1:ℚ) ≠ 0 :=
    (Eventually.of_forall fun _ ↦ one_ne_zero).frequently
  rw [residue_sum hx hk,exponent_eq hx hb Set.finite_range_const ha,
    ← growth_eq_subsequence ha,growth_ones]

end FloorAdelic
