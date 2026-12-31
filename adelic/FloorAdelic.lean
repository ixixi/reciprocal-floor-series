module

public import DiophantineApproximation.SubspaceAffine
public import FloorAdelic.Ternary
public import FloorAdelic.Separation
public import FloorAdelic.Prefix
public import FloorAdelic.GeneralFloors
public import FloorAdelic.RationalFrame
public import FloorAdelic.RationalProjection
public import FloorAdelic.CutSize
public import FloorAdelic.CutSelection
public import FloorAdelic.PowerEstimates
public import FloorAdelic.PowerGrowth
public import FloorAdelic.OptimalDelay
public import FloorAdelic.Periodic
public import FloorAdelic.Criterion
public import FloorAdelic.Spectrum
public import FloorAdelic.Classes
public import FloorAdelic.Deletions
public import FloorAdelic.Realization
public import FloorAdelic.Coding
public import FloorAdelic.Gaps
public import FloorAdelic.BandDimension
public import FloorAdelic.BandNull

/-! The S-integral subspace estimate used when comparing two bases of a
space of rational sequences. This target uses the dependency's toolchain. -/

@[expose] public section
noncomputable section

open NumberField IsDedekindDomain Module Filter Height Real
open scoped Topology

namespace FloorAdelic

abbrev Prime := HeightOneSpectrum (𝓞 ℚ)

variable {ι : Type} [Fintype ι] [Nontrivial ι]
variable {α : Type} {l : Filter α}

/-- No fixed nonzero rational linear form vanishes frequently. -/
def GeneralPosition (l : Filter α) (x : α → ι → ℚ) : Prop :=
  ∀ f : Dual ℚ (ι → ℚ), f ≠ 0 → ∀ᶠ n in l, f (x n) ≠ 0

omit [Fintype ι] [Nontrivial ι] in
theorem avoid {x : α → ι → ℚ} (hx : GeneralPosition l x)
    (W : Submodule ℚ (ι → ℚ)) (hW : W ≠ ⊤) :
    ∀ᶠ n in l, x n ∉ W := by
  obtain ⟨f,hf,hker⟩ := W.exists_le_ker_of_lt_top hW.lt_top
  exact (hx f hf).mono fun _ hn hw => hn (hker hw)

/-- For each fixed system of forms the product is at least exp(-ε H)
eventually, whenever the projective log height is O(H). -/
theorem product_lower (S : Finset Prime)
    (L : AbsoluteValue ℚ ℝ → ι → Dual ℚ (ι → ℚ))
    (hi : ∀ v : InfinitePlace ℚ, LinearIndependent ℚ (L v.1))
    (hf : ∀ v ∈ S, LinearIndependent ℚ (L (FinitePlace.mk v).1))
    {x : α → ι → ℚ} (hx : GeneralPosition l x)
    (hint : ∀ᶠ n in l, ∀ j, x n j ∈ (S : Set Prime).integer ℚ)
    {H : α → ℝ} {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hh : ∀ᶠ n in l, mulHeight (x n) ≤ exp (C * H n)) :
    ∀ᶠ n in l, exp (-(ε * H n)) < affineProd S (fun v : AbsoluteValue ℚ ℝ => v) L (x n) := by
  obtain ⟨T,hT,hcover⟩ := exists_finset_submodule_of_integer_of_affineProd_le
    (K := ℚ) (F := ℚ) (ι := ι) S (fun v => v)
    (fun _ => ⟨AbsoluteValue.ext fun _ => rfl⟩) (fun _ _ => ⟨AbsoluteValue.ext fun _ => rfl⟩)
    L hi hf (div_pos hε hC)
  have havoid : ∀ᶠ n in l, ∀ W ∈ T, x n ∉ W :=
    T.finite_toSet.eventually_all.mpr fun W hw => avoid hx W (hT W hw)
  filter_upwards [havoid, avoid hx ⊥ bot_ne_top, hint, hh] with n hn hn0 hnint hnh
  have hne : x n ≠ 0 := by simpa using hn0
  have hlarge : mulHeight (x n) ^ (-(ε / C)) <
      affineProd S (fun v : AbsoluteValue ℚ ℝ => v) L (x n) := by
    by_contra! he
    obtain ⟨W,hW,hw⟩ := hcover _ hne hnint he
    exact hn W hW hw
  refine lt_of_le_of_lt ?_ hlarge
  have hp : 0 < mulHeight (x n) := zero_lt_one.trans_le (one_le_mulHeight _)
  apply le_trans _ (rpow_le_rpow_of_nonpos hp hnh (neg_nonpos.mpr (div_pos hε hC).le))
  rw [← exp_mul]
  exact le_of_eq (congrArg exp (by field_simp))

/-- An upper estimate exp(D + c H) for the same product forces c ≥ 0.
This permits a bounded loss depending on the fixed polynomial space. -/
theorem rate_nonneg [l.NeBot] (S : Finset Prime)
    (L : AbsoluteValue ℚ ℝ → ι → Dual ℚ (ι → ℚ))
    (hi : ∀ v : InfinitePlace ℚ, LinearIndependent ℚ (L v.1))
    (hf : ∀ v ∈ S, LinearIndependent ℚ (L (FinitePlace.mk v).1))
    {x : α → ι → ℚ} (hx : GeneralPosition l x)
    (hint : ∀ᶠ n in l, ∀ j, x n j ∈ (S : Set Prime).integer ℚ)
    {H : α → ℝ} (hH : Tendsto H l atTop) {C c D : ℝ} (hC : 0 < C)
    (hh : ∀ᶠ n in l, mulHeight (x n) ≤ exp (C * H n))
    (hb : ∀ᶠ n in l, affineProd S (fun v : AbsoluteValue ℚ ℝ => v) L (x n) ≤
      exp (D + c * H n)) : 0 ≤ c := by
  by_contra! hc
  have he : 0 < -c/2 := by linarith
  have hl := product_lower S L hi hf hx hint hC he hh
  obtain ⟨n,⟨hn,hn'⟩,hd⟩ := ((hl.and hb).and
    (hH.eventually (eventually_gt_atTop (D / (-c/2))))).exists
  linarith [exp_lt_exp.mp (hn.trans_le hn'), (div_lt_iff₀ he).mp hd]

end FloorAdelic
