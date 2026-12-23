module

public import FloorAdelic.SharpUpper
public import FloorAdelic.DelayLower

/-! Exact lookahead in the polynomial test for nonintegral rational bases. -/

public section
namespace FloorAdelic

/-- The same length works for every polynomial up to the given degree.
For two or more coordinates the extra term comes from cubic cancellation. -/
theorem optimal_delay {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) {r D L : ℕ} (hr : 0 < r) :
    SufficientDelay (x : ℝ) r D L ↔
      (if r = 1 then D else D + D/3) < 3^(L+1) := by
  constructor
  · exact fun h => lt_of_not_ge fun hle =>
      delay_lower (by exact_mod_cast hx) hr hle h
  · exact fun hL _ hS _ hD K _ => sharp_prefix_estimate hx hb hL hS hD K

/-- Degree seven separates one variable from two at a single step. -/
theorem seventh_degree {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) :
    SufficientDelay (x : ℝ) 1 7 1 ∧ ¬ SufficientDelay (x : ℝ) 2 7 1 ∧
    SufficientDelay (x : ℝ) 2 7 2 := by
  rw [optimal_delay hx hb (by decide), optimal_delay hx hb (by decide),
    optimal_delay hx hb (by decide)]
  decide

end FloorAdelic
