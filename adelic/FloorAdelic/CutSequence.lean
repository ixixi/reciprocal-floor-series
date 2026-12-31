module

public import FloorAdelic.CutField
public import Mathlib.RingTheory.Localization.FractionRing

/-! The sequence field on the original diagonal set. The choice of an
ultrafilter is internal to the proof. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open FloorRigidity Finset Filter
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {T : Set ℕ} {r D t k L : ℕ} {A : Base} {S : Set (Fin r → ℚ)}
  {e : Fin t ≃ Word r D} {d : ℚ} {a : ℕ → ℕ → Fin r → ℚ}

theorem raw_denominator (A : Base) (d : ℚ) (a : ℕ → Fin r → ℚ) (n : ℕ) :
    raw A d a n none = ∏ j ∈ range n, floorAt A j := by
  induction n with
  | zero => simp [raw]
  | succ n ih => rw [raw_none,ih,prod_range_succ,mul_comm]

open ReciprocalFloorSeries.Family in
/-- With the prescribed denominator clearing, these are precisely the
ordered products of entries of the vector (q_n, d q_n U_n). -/
theorem coordinates_eq (hd : Integral S d) {n : ℕ} (ha : ∀ j < n, a n j ∈ S)
    (i : Fin t) : (coordinates A e d a n i : ℝ) =
      ∏ j, ((∏ m ∈ range n, floorAt A m : ℤ) : ℝ) *
        point d (partialSums (base A) (a n) n) (e i j) := by
  rw [coordinates,state,Int.cast_prod]
  exact prod_congr rfl fun j _ ↦ by rw [raw_cast A hd ha,raw_denominator]

abbrev Tail (T : Set ℕ) := Germ (atTop ⊓ 𝓟 T) ℚ

/-- The ring may also contain the other sequences selected in Section 5.
Every member has a decided zero test, taken modulo eventual equality on T. -/
structure Diagonal (T : Set ℕ) (R : Subalgebra ℚ (Tail T)) : Prop where
  infinite : T.Infinite
  test : ∀ v : ℕ → ℚ, (v : Tail T) ∈ R →
    (∀ᶠ n in atTop ⊓ 𝓟 T, v n = 0) ∨ ∀ᶠ n in atTop ⊓ 𝓟 T, v n ≠ 0

namespace Diagonal

variable {R : Subalgebra ℚ (Tail T)} {F : Ultrafilter ℕ}

theorem nonempty_tail (h : Diagonal T R) : (atTop ⊓ 𝓟 T : Filter ℕ).NeBot :=
  frequently_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr h.infinite)

def refineMap (T : Set ℕ) (hF : F.toFilter ≤ atTop ⊓ 𝓟 T) :
    Tail T →+* Germ F.toFilter ℚ where
  toFun x := x.compTendsto id (tendsto_id.mono_left hF)
  map_one' := rfl
  map_zero' := rfl
  map_add' x y := Germ.inductionOn₂ x y fun _ _ ↦ rfl
  map_mul' x y := Germ.inductionOn₂ x y fun _ _ ↦ rfl

def restrict (R : Subalgebra ℚ (Tail T)) (hF : F.toFilter ≤ atTop ⊓ 𝓟 T) :
    R →+* Germ F.toFilter ℚ := (refineMap T hF).comp R.val.toRingHom

theorem injective (h : Diagonal T R) (hF : F.toFilter ≤ atTop ⊓ 𝓟 T) :
    Function.Injective (restrict R hF) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨v,hv⟩
  induction v using Germ.inductionOn with
  | _ v =>
    intro he
    rcases h.test v hv with hz | hn
    · exact Subtype.ext (Germ.coe_eq.mpr hz)
    · have hz : ∀ᶠ n in F.toFilter, v n = 0 := Germ.coe_eq.mp he
      obtain ⟨_,h₁,h₂⟩ := (hz.and (hn.filter_mono hF)).exists
      exact (h₂ h₁).elim

theorem domain (h : Diagonal T R) : IsDomain R := by
  let := h.nonempty_tail
  exact Function.Injective.isDomain _ (h.injective (Ultrafilter.of_le _))

theorem decisions (h : Diagonal T R) {z : ℕ → Fin k → ℤ}
    (hz : ∀ i, columns (atTop ⊓ 𝓟 T) z i ∈ R) : Decided T z := by
  intro q hq
  let v (n : ℕ) := (dot (z n) q : ℚ)
  have hv : (v : Tail T) = ∑ i, columns (atTop ⊓ 𝓟 T) z i * (q i : Tail T) := by
    let u (i : Fin k) (n : ℕ) : ℚ := z n i * (q i : ℚ)
    have he : v = ∑ i, u i := by
      funext n
      simp only [v,dot,Int.cast_sum,Int.cast_mul,Finset.sum_apply,u]
    rw [he]
    change Germ.coeRingHom _ _ = _
    rw [map_sum]
    apply sum_congr rfl
    intro i _
    rw [← map_intCast (Germ.coeRingHom (atTop ⊓ 𝓟 T) (R := ℚ))]
    rfl
  have hm : (v : Tail T) ∈ R := hv.symm ▸ R.sum_mem fun i _ ↦
    R.mul_mem (hz i) (intCast_mem R (q i))
  rcases h.test v hm with hy | hn
  · filter_upwards [eventually_inf_principal.mp hy] with n hy hn
    exact_mod_cast (show (dot (z n) q : ℚ) = 0 from hy hn)
  · obtain ⟨n,⟨hmem,he⟩,hk⟩ := ((Nat.frequently_atTop_iff_infinite.mpr hq).and_eventually
      (eventually_inf_principal.mp hn)).exists
    exact (hk hmem (by simp [v,he])).elim

end Diagonal

theorem independent_pullback {E H : Type} [Field E] [Field H] {ι : Type}
    (φ : E →+* H) (x : ι → E) (z : Fin k → E)
    (h : LinearIndependent (Subfield.closure (Set.range (φ ∘ x))) (φ ∘ z)) :
    LinearIndependent (Subfield.closure (Set.range x)) z := by
  let B := Subfield.closure (Set.range (φ ∘ x))
  have hle : Subfield.closure (Set.range x) ≤ B.comap φ := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Subfield.subset_closure (Set.mem_range_self (f := φ ∘ x) i)
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  let b : Fin k → B := fun j ↦ ⟨φ (c j),hle (c j).property⟩
  have hb : ∑ j, b j • (φ ∘ z) j = 0 := by
    have he := congrArg φ hc
    rw [map_sum,map_zero] at he
    refine (sum_congr rfl fun j _ ↦ ?_).trans he
    exact (map_mul φ (c j : E) (z j)).symm
  apply Subtype.ext
  apply φ.injective
  exact (congrArg Subtype.val (Fintype.linearIndependent_iff.mp h b hb i)).trans (map_zero φ).symm

variable {R : Subalgebra ℚ (Tail T)}

def inField (R : Subalgebra ℚ (Tail T)) {ι : Type}
    (u : ι → Tail T) (hu : ∀ i, u i ∈ R) (i : ι) : FractionRing R :=
  algebraMap R (FractionRing R) ⟨u i, hu i⟩

def generators (T : Set ℕ) (A : Base) (L : ℕ) (i : Option (Fin L)) : Tail T :=
  Germ.coeRingHom _ (fun n ↦ window A L n i)

/-- Proposition 5.3 in the fraction field of the ring selected on T.
The field of scalars is generated by X_n and precisely T_n through
T_{n+L-1}. The same prescribed words and the same T occur throughout. -/
theorem cut_on_subsequence (L : ℕ) (hS : S.Finite)
    (ha : ∀ n ∈ T, ∀ i < n, a n i ∈ S) (f : Fin k → Fin t)
    (h : Diagonal T R) (hw : ∀ i, generators T A L i ∈ R)
    (hz : ∀ i, columns (atTop ⊓ 𝓟 T) (fun n ↦ coordinates A e d a n ∘ f) i ∈ R)
    (hi : LinearIndependent ℚ (columns (atTop ⊓ 𝓟 T) (fun n ↦ coordinates A e d a n ∘ f))) :
    letI := h.domain
    LinearIndependent (Subfield.closure (Set.range (inField R _ hw))) (inField R _ hz) := by
  let := h.domain
  let := h.nonempty_tail
  let F := Ultrafilter.of (atTop ⊓ 𝓟 T)
  have hF : F.toFilter ≤ atTop ⊓ 𝓟 T := Ultrafilter.of_le _
  let φ : FractionRing R →+* Germ F.toFilter ℚ := IsFractionRing.lift (h.injective hF)
  have he {ι : Type} (u : ι → Tail T) (hu : ∀ i, u i ∈ R) :
      φ ∘ inField R u hu = Diagonal.refineMap T hF ∘ u := by
    funext i
    simp only [Function.comp_apply,φ,inField,IsFractionRing.lift_algebraMap]
    rfl
  apply independent_pullback φ
  rw [he,he]
  exact subtuple_independent L hS ha f (h.decisions hz) hi F (hF.trans inf_le_left)
    ((show F.toFilter ≤ 𝓟 T from hF.trans inf_le_right) (mem_principal_self T))

end FloorAdelic.Homogeneous
