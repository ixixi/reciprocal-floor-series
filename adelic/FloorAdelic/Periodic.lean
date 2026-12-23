module

public import ReciprocalFloorSeries.IntegerIndependent
public import Mathlib.Logic.Equiv.Fin.Basic

/-! Residue classes for periodic coefficients and a single Fredholm series. -/

public section
namespace FloorAdelic
open ReciprocalFloorSeries.Family

theorem periodic_decomposition {B d r p : ℕ} (hB : 1 < B) (hd : 1 < d) (hp : 0 < p)
    {a : ℕ → Fin r → ℚ} (ha : Function.Periodic a p) (i : Fin r) :
    integerSums B d a i = ∑ k : Fin p, (a k i : ℝ) *
      ∑' j : ℕ, (((B : ℝ) ^ (d^(k.val+1)))⁻¹)^((d^p)^j) := by
  let : NeZero p := ⟨hp.ne'⟩
  let e := (Equiv.prodComm (Fin p) ℕ).trans (Nat.divModEquiv p).symm
  let f (n : ℕ) := (a n i : ℝ) / (B : ℝ)^(d^(n+1))
  have h : (1 : ℝ) < B := by exact_mod_cast hB
  have hb := zero_lt_one.trans h
  obtain ⟨M,hM⟩ := (Set.finite_range fun k : Fin p => |(a k i : ℝ)|).bddAbove
  have hs : Summable f := by
    apply Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ h)).mul_left M)
    intro n
    obtain ⟨⟨k,j⟩,rfl⟩ := e.surjective n
    have he : a (e (k,j)) = a k := by
      change a (j*p+k.val) = _
      rw [Nat.add_comm]
      exact ha.nat_mul j _
    have hc : |(a (e (k,j)) i : ℝ)| ≤ M := by rw [he]; exact hM (Set.mem_range_self k)
    unfold f
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (B : ℝ)^(d^(e (k,j)+1))),
      inv_pow, ← div_eq_mul_inv]
    exact (div_le_div_of_nonneg_right hc (by positivity)).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans hc) (by positivity)
        (pow_le_pow_right₀ h.le ((Nat.le_succ _).trans (Nat.lt_pow_self hd).le)))
  change (∑' n, f n) = _
  rw [← e.tsum_eq f]
  change (∑' z, (f ∘ e) z) = _
  rw [(e.summable_iff.mpr hs).tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← tsum_mul_left]
  apply tsum_congr
  intro j
  change (a (j*p+k.val) i : ℝ) / (B:ℝ)^(d^(j*p+k.val+1)) = _
  have he : a (j*p+k.val) = a k := by rw [Nat.add_comm]; exact ha.nat_mul j _
  rw [he, div_eq_mul_inv, inv_pow, ← pow_mul, ← pow_mul, ← pow_add,
    show j*p+k.val+1 = k.val+1+p*j by ring]

end FloorAdelic
