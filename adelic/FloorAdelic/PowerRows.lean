module

public import FloorAdelic.PowerWindows
public import FloorAdelic.CutSelection
public import FloorAdelic.GeneralFloors

/-! Polynomial relations on the original diagonal set of Section 2. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.GeneralWeights

open FloorRigidity Filter Finset MvPolynomial Homogeneous
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {J s : ℕ} {A : Base} {d : Fin J → ℕ}
  {u : ℕ → Fin s → ℤ} {T : Set ℕ} {R : Subalgebra ℚ (Tail T)}

def powerColumns (T : Set ℕ) (A : Base) (d : Fin J → ℕ) (i : Option (Fin J)) : Tail T :=
  Germ.coeRingHom _ (fun m ↦ FixedBridge.values A d m i)

def entries (T : Set ℕ) (u : ℕ → Fin s → ℤ) (i : Fin s) : Tail T :=
  Germ.coeRingHom _ (fun m ↦ (u m i : ℚ))

def evaluate (hx : ∀ i, powerColumns T A d i ∈ R) : Poly J →ₐ[ℚ] R :=
  aeval (fun i ↦ (⟨powerColumns T A d i, hx i⟩ : R))

theorem eval_eq (hx : ∀ i, powerColumns T A d i ∈ R) (P : Poly J) :
    (evaluate hx P : Tail T) =
      Germ.coeRingHom _ (fun m ↦ eval (FixedBridge.values A d m) P) := by
  rw [show Germ.coeRingHom (atTop ⊓ 𝓟 T) (fun m ↦ eval (FixedBridge.values A d m) P) =
      aeval (powerColumns T A d) P from (powers_eval A d _ P).symm]
  induction P using MvPolynomial.induction_on with
  | C q => rw [evaluate, aeval_C, aeval_C]; rfl
  | add p q hp hq => rw [map_add, map_add, Subalgebra.coe_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, Subalgebra.coe_mul, hp, evaluate, aeval_X, aeval_X]

theorem eval_mem (h : Diagonal T R) (hx : ∀ i, powerColumns T A d i ∈ R) (P : Poly J) :
    letI := h.domain
    algebraMap R (FractionRing R) (evaluate hx P) ∈
      Subfield.closure (Set.range (inField R _ hx)) := by
  let := h.domain
  let K := Subfield.closure (Set.range (inField R _ hx))
  induction P using MvPolynomial.induction_on with
  | C q =>
    rw [evaluate, aeval_C]
    let φ := (algebraMap R (FractionRing R)).comp (algebraMap ℚ R)
    change φ q ∈ K
    rw [show φ q = (q : FractionRing R) from map_ratCast φ q]
    rw [← map_ratCast K.subtype q]
    exact (q : K).property
  | add p q hp hq =>
    rw [map_add, map_add]
    exact K.add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, evaluate, aeval_X]
    exact K.mul_mem hp (Subfield.subset_closure (Set.mem_range_self (f := inField R _ hx) i))

def rowSequence (A : Base) (d : Fin J → ℕ) (u : ℕ → Fin s → ℤ)
    (G : Fin s → Poly J) (m : ℕ) : ℚ :=
  combine G (u m) (FixedBridge.values A d m)

theorem row_eval (hx : ∀ i, powerColumns T A d i ∈ R) (hz : ∀ i, entries T u i ∈ R)
    (G : Fin s → Poly J) :
    (rowSequence A d u G : Tail T) =
      ((∑ i, evaluate hx (G i) * (⟨entries T u i, hz i⟩ : R) : R) : Tail T) := by
  let v (i : Fin s) (m : ℕ) := eval (FixedBridge.values A d m) (G i) * (u m i : ℚ)
  have hv : rowSequence A d u G = ∑ i, v i := by
    funext m
    simp only [rowSequence, combine, Finset.sum_apply, v, mul_comm]
  rw [hv]
  change Germ.coeRingHom _ _ = R.val.toRingHom _
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul]
  change _ = (evaluate hx (G i) : Tail T) * entries T u i
  rw [eval_eq]
  rfl

theorem recurring (h : Diagonal T R) (hx : ∀ i, powerColumns T A d i ∈ R)
    (hz : ∀ i, entries T u i ∈ R) (G : Fin s → Poly J)
    (hy : {m ∈ T | rowSequence A d u G m = 0}.Infinite) :
    ∀ᶠ m in atTop ⊓ 𝓟 T, rowSequence A d u G m = 0 := by
  have hm : (rowSequence A d u G : Tail T) ∈ R :=
    (row_eval hx hz G).symm ▸ (∑ i, evaluate hx (G i) * (⟨entries T u i, hz i⟩ : R) : R).property
  rcases h.test _ hm with he | hn
  · exact he
  obtain ⟨m,⟨ht,hz'⟩,hne⟩ := ((Nat.frequently_atTop_iff_infinite.mpr hy).and_eventually
    (eventually_inf_principal.mp hn)).exists
  exact (hne ht hz').elim

/-- Independence over the indicated subfield excludes every recurring
nonzero polynomial row over the rationals. -/
theorem finite_zeros (hd : Function.Injective d) (hp : ∀ i, 0 < d i)
    (h : Diagonal T R) (hx : ∀ i, powerColumns T A d i ∈ R) (hz : ∀ i, entries T u i ∈ R)
    (hi : letI := h.domain
      LinearIndependent (Subfield.closure (Set.range (inField R _ hx))) (inField R _ hz))
    (G : Fin s → Poly J) (hg : G ≠ 0) :
    {m ∈ T | rowSequence A d u G m = 0}.Finite := by
  let := h.domain
  let := h.nonempty_tail
  by_contra hy
  have he : (rowSequence A d u G : Tail T) = 0 :=
    Germ.coe_eq.mpr (recurring h hx hz G hy)
  rw [row_eval hx hz G] at he
  let φ := algebraMap R (FractionRing R)
  let K := Subfield.closure (Set.range (inField R _ hx))
  let c (i : Fin s) : K := ⟨φ (evaluate hx (G i)),eval_mem h hx _⟩
  have hc : ∑ i, c i • inField R _ hz i = 0 := by
    have he' : (∑ i, evaluate hx (G i) * (⟨entries T u i, hz i⟩ : R)) = 0 := Subtype.ext he
    have hf := congrArg φ he'
    rw [map_sum, map_zero] at hf
    refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hf
    exact (map_mul φ _ _).symm
  apply hg
  funext i
  have hz' : φ (evaluate hx (G i)) = 0 :=
    congrArg Subtype.val (Fintype.linearIndependent_iff.mp hi c hc i)
  have h0 := IsFractionRing.injective R (FractionRing R) (hz'.trans (map_zero φ).symm)
  have heval : (evaluate hx (G i) : Tail T) = 0 := congrArg Subtype.val h0
  rw [eval_eq] at heval
  by_contra hn
  have hh : ∀ᶠ m in atTop ⊓ 𝓟 T, eval (FixedBridge.values A d m) (G i) = 0 :=
    Germ.coe_eq.mp heval
  obtain ⟨_,h₁,h₂⟩ := (hh.and ((powers_ne A hd hp _ hn).filter_mono inf_le_left)).exists
  exact h₂ h₁

end FloorAdelic.GeneralWeights
