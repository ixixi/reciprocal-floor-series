module

public import FloorAdelic.CutSequence
public import Mathlib.Data.Finsupp.Encodable

/-! Simultaneous selection for all cuts of one prescribed family of words. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Homogeneous

open FloorRigidity Approx MvPolynomial Filter
open scoped Classical
attribute [local instance] Base.germAlgebra

variable {T U : Set ℕ} {ι : Type}

def polynomialGerm (T : Set ℕ) (x : ι → ℕ → ℚ) :
    MvPolynomial ι ℚ →ₐ[ℚ] Tail T where
  toFun p := (fun n ↦ eval (fun i ↦ x i n) p)
  map_one' := by simp only [map_one]; rfl
  map_zero' := by simp only [map_zero]; rfl
  map_mul' p q := by simp only [map_mul]; rfl
  map_add' p q := by simp only [map_add]; rfl
  commutes' q := by
    simp only [MvPolynomial.algebraMap_eq,eval_C]
    change ((fun _ : ℕ ↦ q) : Tail T) = q • (1 : Tail T)
    exact Germ.coe_eq.mpr (Eventually.of_forall fun _ ↦ (mul_one q).symm)

theorem generator_mem (T : Set ℕ) (x : ι → ℕ → ℚ) (i : ι) :
    (x i : Tail T) ∈ (polynomialGerm T x).range := by
  refine ⟨X i,?_⟩
  change ((fun n ↦ eval (fun j ↦ x j n) (X i)) : Tail T) = _
  simp only [eval_X]

/-- Simultaneously decide the zero tests of all rational polynomials
in a countable family. At step m we realize the first m+1 decisions. -/
theorem select_diagonal [Countable ι] (hU : U.Infinite) (x : ι → ℕ → ℚ) :
    ∃ T ⊆ U, Diagonal T (polynomialGerm T x).range := by
  let : (atTop ⊓ 𝓟 U : Filter ℕ).NeBot :=
    frequently_iff_neBot.mp (Nat.frequently_atTop_iff_infinite.mpr hU)
  let F := Ultrafilter.of (atTop ⊓ 𝓟 U)
  have hF : F.toFilter ≤ atTop ⊓ 𝓟 U := Ultrafilter.of_le _
  have hs : ∀ᶠ n in F.toFilter, n ∈ U :=
    (show F.toFilter ≤ 𝓟 U from hF.trans inf_le_right) (mem_principal_self U)
  let : Countable (MvPolynomial ι ℚ) :=
    Function.Injective.countable (f := fun p : MvPolynomial ι ℚ ↦ AddMonoidAlgebra.coeff p)
      (by rintro ⟨p⟩ ⟨q⟩ he; exact congrArg AddMonoidAlgebra.ofCoeff he)
  obtain ⟨p,hp⟩ := exists_surjective_nat (MvPolynomial ι ℚ)
  let P (i n : ℕ) := eval (fun j ↦ x j n) (p i) = 0
  let D (i : ℕ) := ∀ᶠ n in F.toFilter, P i n
  have hd (i) : ∀ᶠ n in F.toFilter, P i n ↔ D i := by
    rcases F.em (P i) with hy|hn
    · exact hy.mono fun _ he ↦ iff_of_true he hy
    · exact hn.mono fun _ he ↦ iff_of_false he (Ultrafilter.eventually_not.mp hn)
  have step (m : ℕ) : ∃ n ∈ U, m ≤ n ∧ ∀ i ≤ m, P i n ↔ D i := by
    have he : ∀ᶠ n in F.toFilter, ∀ i ∈ Finset.Iic m, P i n ↔ D i :=
      (eventually_all_finset _).mpr fun i _ ↦ hd i
    obtain ⟨n,hu,hn,hh⟩ := (hs.and (((eventually_ge_atTop m).filter_mono
      (hF.trans inf_le_left)).and he)).exists
    exact ⟨n,hu,hn,fun i hi ↦ hh i (Finset.mem_Iic.mpr hi)⟩
  choose v hv using step
  refine ⟨Set.range v,Set.range_subset_iff.mpr fun m ↦ (hv m).1,?_,?_⟩
  · apply Nat.frequently_atTop_iff_infinite.mp
    exact frequently_atTop.mpr fun m ↦ ⟨v m,(hv m).2.1,m,rfl⟩
  rintro y ⟨q,hq⟩
  obtain ⟨i,rfl⟩ := hp q
  have h : ∀ᶠ n in atTop ⊓ 𝓟 (Set.range v), P i n ↔ D i := by
    apply eventually_inf_principal.mpr
    filter_upwards [eventually_gt_atTop ((Finset.range i).sup v)] with n hn
    rintro ⟨m,rfl⟩
    exact (hv m).2.2 i (le_of_not_gt fun h ↦
      hn.not_ge (Finset.le_sup (f := v) (Finset.mem_range.mpr h)))
  have hy : ∀ᶠ n in atTop ⊓ 𝓟 (Set.range v), y n = 0 ↔ D i := by
    have he : ∀ᶠ n in atTop ⊓ 𝓟 (Set.range v), eval (fun j ↦ x j n) (p i) = y n :=
      Germ.coe_eq.mp hq
    filter_upwards [he,h] with n hn he'
    rw [← hn]
    exact he'
  by_cases hi : D i
  · exact .inl (hy.mono fun _ he ↦ he.mpr hi)
  · exact .inr (hy.mono fun _ he ↦ mt he.mp hi)

variable {r D t k : ℕ} {S : Set (Fin r → ℚ)} {a : ℕ → ℕ → Fin r → ℚ}

/-- At cut B the power, the L+B floors, the letter coordinates and the
homogeneous entries are included. Values with n < B are immaterial. -/
abbrev CutIndex (r t L : ℕ) :=
  Σ B : ℕ, Fin t ⊕ Option (Fin (L+B)) ⊕ (Fin (L+B) × Fin r)

def cutData (A : Base) (e : Fin t ≃ Word r D) (d : ℚ) (a : ℕ → ℕ → Fin r → ℚ)
    (L : ℕ) (i : CutIndex r t L) (n : ℕ) : ℚ :=
  match i with
  | ⟨B,.inl j⟩ => state e (raw A d (a n) (n-B)) j
  | ⟨B,.inr (.inl j)⟩ => window A (L+B) (n-B) j
  | ⟨B,.inr (.inr (j,l))⟩ => a n (n-B+j.val) l

def cutRing (T : Set ℕ) (A : Base) (e : Fin t ≃ Word r D) (d : ℚ)
    (a : ℕ → ℕ → Fin r → ℚ) (L : ℕ) : Subalgebra ℚ (Tail T) :=
  (polynomialGerm T (cutData A e d a L)).range

theorem select_cuts (A : Base) (e : Fin t ≃ Word r D) (d : ℚ) (a : ℕ → ℕ → Fin r → ℚ)
    (L : ℕ) (hU : U.Infinite) : ∃ T ⊆ U, Diagonal T (cutRing T A e d a L) :=
  select_diagonal hU (cutData A e d a L)

theorem window_mem (T : Set ℕ) (A : Base) (e : Fin t ≃ Word r D) (d : ℚ)
    (a : ℕ → ℕ → Fin r → ℚ) (L : ℕ) (i : Option (Fin L)) :
    generators T A L i ∈ cutRing T A e d a L :=
  generator_mem T (cutData A e d a L) ⟨0,.inr (.inl i)⟩

theorem subtuple_mem (T : Set ℕ) (A : Base) (e : Fin t ≃ Word r D) (d : ℚ)
    (a : ℕ → ℕ → Fin r → ℚ) (L : ℕ) (f : Fin k → Fin t) (i : Fin k) :
    columns (atTop ⊓ 𝓟 T) (fun n ↦ coordinates A e d a n ∘ f) i ∈ cutRing T A e d a L :=
  generator_mem T (cutData A e d a L) ⟨0,.inl (f i)⟩

/-- Proposition 5.3 for every prescribed diagonal selection of the cut data.
The preceding existence theorem chooses such a set independently of f. -/
theorem cut_independence (A : Base) (e : Fin t ≃ Word r D) (d : ℚ) (L : ℕ)
    (hS : S.Finite) (ha : ∀ n ∈ T, ∀ i < n+L, a n i ∈ S)
    (h : Diagonal T (cutRing T A e d a L)) (f : Fin k → Fin t)
    (hi : LinearIndependent ℚ (columns (atTop ⊓ 𝓟 T) (fun n ↦ coordinates A e d a n ∘ f))) :
    letI := h.domain
    LinearIndependent (Subfield.closure (Set.range (inField _ _ (window_mem T A e d a L))))
      (inField _ _ (subtuple_mem T A e d a L f)) :=
  cut_on_subsequence L hS (fun n hn j hj ↦ ha n hn j (by omega)) f h
    (window_mem T A e d a L) (subtuple_mem T A e d a L f) hi

end FloorAdelic.Homogeneous
