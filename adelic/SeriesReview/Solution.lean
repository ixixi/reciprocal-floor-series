module

public import FloorAdelic.OptimalDelay
public import FloorAdelic.Criterion
public import FloorAdelic.Realization
public import FloorAdelic.Separation

public section

open Filter Finset Classical
open scoped ENNReal Topology
namespace SeriesCertificate

theorem exponent {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1)
    {a : ℕ → ℚ} (hf : (Set.range a).Finite) (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    let w := fun n : ℕ => (⌊(x : ℝ) ^ (3 ^ (n + 1) : ℕ)⌋₊ : ℝ)⁻¹
    let μ := fun z : ℝ => ⨆ p : ℝ, ⨆ _ : LiouvilleWith p z, ENNReal.ofReal p
    let j := fun k => Nat.nth (fun n => a n ≠ 0) k + 1
    μ (∑' n, (a n : ℝ) * w n) = limsup (fun k : ℕ => ENNReal.ofReal
      (3 ^ j (k+1) / ∑ i ∈ range (k+1), (3 : ℝ) ^ j i)) atTop :=
  FloorAdelic.exponent_eq hx hb hf ha

theorem rational {x : ℚ} (hx : 1 < x) {r : ℕ} {a : ℕ → Fin r → ℚ}
    (hf : (Set.range a).Finite) :
    let w := fun n : ℕ => (⌊(x : ℝ) ^ (3 ^ (n + 1) : ℕ)⌋₊ : ℝ)⁻¹
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => ((∑' n, (a n i : ℝ) * w n : ℝ) : ℂ)) ↔
    ∀ c : Fin r → ℚ, c ≠ 0 → ∃ᶠ n in atTop, ∑ i, c i * a n i ≠ 0 :=
  FloorAdelic.rational_independence_iff hx hf

theorem integral {B d : ℕ} (hB : 1 < B) (hd : 1 < d) {r : ℕ} {a : ℕ → Fin r → ℚ}
    (hf : (Set.range a).Finite) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ)
      (fun i => ((∑' n : ℕ, (a n i : ℝ) / (B:ℝ)^(d^(n+1)) : ℝ) : ℂ)) ↔
    ∀ c : Fin r → ℚ, c ≠ 0 → ∃ᶠ n in atTop, ∑ i, c i * a n i ≠ 0 :=
  ReciprocalFloorSeries.Family.integer_independence_iff hB hd hf

theorem spectrum {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) {t : ℝ} (ht : 0 < t) :
    let w := fun n : ℕ => (⌊(x : ℝ) ^ (3 ^ (n + 1) : ℕ)⌋₊ : ℝ)⁻¹
    let μ := fun z : ℝ => ⨆ p : ℝ, ⨆ _ : LiouvilleWith p z, ENNReal.ofReal p
    let T := fun u : ℝ => max (3*u-2) (min (3*u) (2-3*u))
    (∃ a : ℕ → ℚ, (Set.range a).Finite ∧ (∃ᶠ n in atTop, a n ≠ 0) ∧
      μ (∑' n, (a n : ℝ) * w n) = ENNReal.ofReal (2/t)) ↔
      t ∈ cantorSet ∧ ∀ k : ℕ, t ≤ T^[k] t :=
  FloorAdelic.spectrum_iff hx hb ht

theorem delay {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) {r D L : ℕ} (hr : 0 < r) :
    let X := fun n : ℕ => (x : ℝ) ^ (3 ^ (n + 1) : ℕ)
    let U := fun (a : ℕ → Fin r → ℚ) (n : ℕ) (i : Fin r) =>
      ∑ j ∈ range n, (a j i : ℝ) * (⌊X j⌋₊ : ℝ)⁻¹
    (∀ S : Set (Fin r → ℚ), S.Finite → ∀ P : MvPolynomial (Fin r) ℚ, P.totalDegree ≤ D →
      ∀ K : ℝ, 0 < K → ∀ᶠ n in atTop, ∀ a : ℕ → Fin r → ℚ, (∀ j < n+L, a j ∈ S) →
        |MvPolynomial.aeval (U a (n+L)) P| ≤ K / X (n+L) → MvPolynomial.aeval (U a n) P = 0)
      ↔ (if r = 1 then D else D + D/3) < 3^(L+1) :=
  FloorAdelic.optimal_delay hx hb hr

end SeriesCertificate
