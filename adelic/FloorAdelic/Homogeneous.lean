module

public import ReciprocalFloorSeries.Family

/-! Homogenize with a coordinate equal to one, using ordered products.
The same state supports all forward and backward translations. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Filter Finset MvPolynomial ReciprocalFloorSeries
open scoped Classical

variable {r D : ℕ}
abbrev Word (r D : ℕ) := Fin D → Option (Fin r)
def point (d : ℚ) (x : Fin r → ℝ) : Option (Fin r) → ℝ
  | none => 1
  | some i => d * x i

def Express (d : ℚ) (P : MvPolynomial (Fin r) ℚ) (D : ℕ) : Prop :=
  ∃ w : Word r D → ℚ, ∀ x : Fin r → ℝ, aeval x P =
    ∑ i, (w i : ℝ) * ∏ k, point d x (i k)

theorem express (P : MvPolynomial (Fin r) ℚ) {d : ℚ} (hd : d ≠ 0) :
    ∀ᶠ D in atTop, Express d P D := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine Eventually.of_forall fun D ↦ ⟨fun i ↦ if i = fun _ ↦ none then c else 0,fun x ↦ ?_⟩
    rw [sum_eq_single_of_mem (fun _ ↦ none) (mem_univ _)]
    · simp [point]
    exact fun b _ hb ↦ by simp [hb]
  | add P Q hp hq =>
    filter_upwards [hp,hq] with D hP hQ
    obtain ⟨w,hw⟩ := hP
    obtain ⟨v,hv⟩ := hQ
    exact ⟨fun i ↦ w i + v i,fun x ↦ by simp only [map_add,hw,hv,Rat.cast_add,add_mul,
      sum_add_distrib]⟩
  | mul_X P j hp =>
    obtain ⟨N,hN⟩ := eventually_atTop.1 hp
    apply eventually_atTop.2
    refine ⟨N+1,?_⟩
    rintro (_|D) hD
    · omega
    obtain ⟨w,hw⟩ := hN D (by omega)
    refine ⟨fun i ↦ if i 0 = some j then w (fun k ↦ i k.succ)/d else 0,fun x ↦ ?_⟩
    rw [map_mul,aeval_X,hw,← Equiv.sum_comp (Fin.consEquiv
      (fun _ : Fin (D+1) ↦ Option (Fin r))), Fintype.sum_prod_type,
      sum_eq_single_of_mem (some j) (mem_univ _), sum_mul]
    · refine sum_congr rfl fun i _ ↦ ?_
      simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,ite_true,
        Fin.prod_univ_succ, point,Rat.cast_div]
      have : (d : ℝ) ≠ 0 := by exact_mod_cast hd
      field_simp
    intro k _ hk
    simp [Fin.consEquiv,hk]

theorem coefficients (P : MvPolynomial (Fin r) ℚ) {d : ℚ} (hd : d ≠ 0) :
    ∃ (D : ℕ) (h : ℚ) (a : Word r D → ℤ), h ≠ 0 ∧
      ∀ x : Fin r → ℝ, (h:ℝ) * aeval x P =
        ∑ i, (a i : ℝ) * ∏ k, point d x (i k) := by
  obtain ⟨D,w,hw⟩ := (express P hd).exists
  obtain ⟨h,hn,he⟩ := clear_denominators (a := w) (Set.finite_range _)
  choose a ha using he
  refine ⟨D,h,a,hn,fun x ↦ ?_⟩
  rw [hw,mul_sum]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [← mul_assoc,← Rat.cast_mul,ha,Rat.cast_intCast]

/-- Action on all ordered products induced by a linear transformation. -/
def tensor {K : Type} [CommRing K] (D : ℕ) (M : Option (Fin r) → Option (Fin r) → K)
    (a b : Word r D) := ∏ i, M (a i) (b i)

theorem tensor_apply {K : Type} [CommRing K] (M : Option (Fin r) → Option (Fin r) → K)
    (v : Option (Fin r) → K) (a : Word r D) :
    ∑ b : Word r D, tensor D M a b * (∏ i, v (b i)) =
      ∏ i, ∑ j, M (a i) j * v j := by
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun _ _ ↦ prod_mul_distrib.symm

def entry {K : Type} [CommRing K] (x : K) (c : Fin r → ℤ)
    (i j : Option (Fin r)) : K :=
  (if i = j then x else 0) + if j = none then pointInt c i else 0
where pointInt (c : Fin r → ℤ) : Option (Fin r) → K
  | none => 0
  | some i => (c i : K)

theorem entry_apply {K : Type} [CommRing K] (x : K) (c : Fin r → ℤ)
    (v : Option (Fin r) → K) (i) :
    ∑ j, entry x c i j * v j =
      x * v i + entry.pointInt c i * v none := by
  simp [entry,add_mul,sum_add_distrib,ite_mul]

end FloorAdelic.Homogeneous
