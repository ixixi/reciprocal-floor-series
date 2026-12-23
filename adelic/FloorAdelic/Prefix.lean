module

public import FloorAdelic.Failure

/-! The uniform finite-prefix test, and algebraic independence over
the algebraic numbers for arbitrary detecting finite alphabets. -/

@[expose] public section
noncomputable section

namespace FloorAdelic
open Projection Approx MvPolynomial Finset FloorRigidity Filter Real
open ReciprocalFloorSeries ReciprocalFloorSeries.Bounds ReciprocalFloorSeries.Family
open scoped Classical

namespace Homogeneous

variable {r D t n L M : ℕ} {A : Base} {S : Set (Fin r → ℚ)}
  {e : Fin t ≃ Word r D} {d h : ℚ} {a : ℕ → Fin r → ℚ}
  {P : MvPolynomial (Fin r) ℚ} {K : ℝ} {w : Word r D → ℤ}

def Reads (d h : ℚ) (w : Word r D → ℤ) (P : MvPolynomial (Fin r) ℚ) :=
  ∀ x : Fin r → ℝ, (h:ℝ) * aeval x P =
    ∑ i, (w i : ℝ) * ∏ k, point d x (i k)

theorem read_raw (A : Base) (e : Fin t ≃ Word r D) (hd : Integral S d)
    (hw : Reads d h w P) (ha : ∀ i < n, a i ∈ S) :
    ((∑ i, w (e i) * state e (raw A d a n) i : ℤ) : ℝ) =
      (raw A d a n none : ℝ)^D * (h * aeval (partialSums (base A) a n) P) := by
  rw [hw,← Equiv.sum_comp e,mul_sum]
  simp only [Int.cast_sum, Int.cast_mul,state,Int.cast_prod]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [prod_congr rfl (fun k _ ↦ raw_cast A hd ha (e i k)),prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin]
  ring

theorem read_ne (hd : Integral S d) (hw : Reads d h w P) (hh : h ≠ 0)
    {m : ℕ} {y : Fin t → ℤ} (hy : Failure A e S d P K L 0 m y) :
    ∑ i, w (e i) * y i ≠ 0 := by
  obtain ⟨n,a,rfl,ha,hn,_,rfl⟩ := hy
  rw [Nat.add_zero] at hn
  have he := read_raw A e hd hw (n := n) (a := a) (fun i hi ↦ ha i (by omega))
  have hz : (0:ℝ) < raw A d a n none := by exact_mod_cast raw_pos A d a n
  exact fun h0 ↦ (mul_ne_zero (pow_ne_zero D hz.ne')
    (mul_ne_zero (Rat.cast_ne_zero.mpr hh) hn)) (by rw [← he,h0,Int.cast_zero])

theorem common_bound (hm : LetterBound A S d M)
    (ha : ∀ i < n, a i ∈ S) (D L : ℕ) :
    (raw A d a (n+L) none : ℝ)^D ≤ height (base A) n ^ (cost D L + M*D) := by
  have pos (k) : (0:ℝ) < raw A d a k none := by exact_mod_cast raw_pos A d a k
  induction L with
  | zero =>
    simp only [cost,range_zero,sum_empty,zero_add,Nat.add_zero,pow_mul]
    exact pow_le_pow_left₀ (pos n).le ((le_abs_self _).trans (raw_bound hm ha none)) _
  | succ L ih =>
    have hpos : (0:ℝ) < floorAt A (n+L) := by exact_mod_cast floor_pos A (n+L)
    rw [← Nat.add_assoc,raw_none,Int.cast_mul,mul_pow]
    have hl := pow_le_pow_left₀ hpos.le (floor_le A (n+L)) D
    rw [Window.height_add,← pow_mul,Nat.mul_comm (3^L)] at hl
    rw [show cost D (L+1) = D*3^L + cost D L by rw [cost,sum_range_succ,add_comm]; rfl,
      Nat.add_assoc,pow_add]
    exact mul_le_mul hl ih (pow_nonneg (pos _).le _) ((pow_nonneg hpos.le _).trans hl)

theorem read_small (hd : Integral S d) (hw : Reads d h w P) (hm : LetterBound A S d M)
    (e : Fin t ≃ Word r D) (ha : ∀ i < n+L, a i ∈ S)
    (hs : |aeval (partialSums (base A) a (n+L)) P| ≤ K / height (base A) (n+L)) :
    |((∑ i, w (e i) * state e (raw A d a (n+L)) i : ℤ) : ℝ)| ≤
      (|(h:ℝ)| * |K|) * exp (((cost D L:ℝ) + ↑(M*D : ℕ) - 3^L) * rate A * stages n) := by
  let x := height (base A) n
  have hx : 0 < x := zero_lt_one.trans_le (height_one (base_gt A) n)
  have hz : (0:ℝ) < raw A d a (n+L) none := by exact_mod_cast raw_pos A d a _
  have hq := common_bound hm (n := n) (a := a) (fun i hi ↦ ha i (by omega)) D L
  rw [read_raw A e hd hw ha,abs_mul,abs_mul,abs_of_pos (pow_pos hz D)]
  rw [Window.height_add] at hs
  have hp := hs.trans (div_le_div_of_nonneg_right (le_abs_self K) (pow_pos hx (3^L : ℕ)).le)
  apply (mul_le_mul hq (mul_le_mul_of_nonneg_left hp (abs_nonneg (h:ℝ)))
    (by positivity) (pow_nonneg hx.le _)).trans
  have ht : exp (((cost D L:ℝ) + ↑(M*D : ℕ) - 3^L) * rate A * stages n) =
      x^(cost D L + M*D) / x^(3^L:ℕ) := by
    rw [← exp_log (pow_pos hx (cost D L+M*D)), ← exp_log (pow_pos hx (3^L:ℕ)),
      ← exp_sub,log_pow,log_pow]
    change _ = exp (_ * log (height (base A) n) - _ * log (height (base A) n))
    rw [show height (base A) n = base A ^ stages n by rfl,H_log,H]
    push_cast
    ring_nf
  rw [ht]
  unfold x
  exact le_of_eq (by ring)

theorem prefix_bound (A : Base) (hS : S.Finite) (P : MvPolynomial (Fin r) ℚ)
    (K : ℝ) {e : Fin t ≃ Word r D} (hd : Integral S d) (hw : Reads d h w P)
    (hh : h ≠ 0) (hm : LetterBound A S d M)
    (hL : (t:ℝ) * ↑(M*D : ℕ) < 3^L - 1) :
    ∀ᶠ n in atTop, ∀ a : ℕ → Fin r → ℚ, (∀ j < n+L, a j ∈ S) →
      |aeval (partialSums (base A) a (n+L)) P| ≤ K / height (base A) (n+L) →
      aeval (partialSums (base A) a n) P = 0 := by
  by_contra hbad
  obtain ⟨T,u,ht,hp⟩ := failures A e d hbad
  apply exclude_paths ht (hS.image (encode d)) hp (bounded hm) (Nat.cast_nonneg _)
    earlier later_path (w ∘ e) hL (fun _ _ hy ↦ read_ne hd hw hh hy)
    (K := |(h:ℝ)| * |K|)
  intro m y hy
  obtain ⟨n,a,rfl,ha,_,hs,rfl⟩ := hy
  exact ⟨fun j ↦ raw A d a (n+j),fun j ↦ encode d (a (n+j)),
    raw_path A d ha,rfl,read_small hd hw hm e ha hs⟩

end Homogeneous

open Homogeneous

/-- The length is fixed before choosing the prefix or its letters. -/
theorem prefix_estimate (A : Base) : PrefixEstimate (base A) := by
  intro r S hS P K
  obtain ⟨d,hd',hd⟩ := encoding hS
  obtain ⟨D,h,w,hh,hw⟩ := coefficients P hd'
  obtain ⟨M,hm⟩ := bound_letters A hS d
  let t := Fintype.card (Word r D)
  let e : Fin t ≃ Word r D := (Fintype.equivFin _).symm
  obtain ⟨L,hL⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).eventually
    (eventually_gt_atTop ((t:ℝ) * ↑(M*D : ℕ) + 1))).exists
  exact ⟨L,prefix_bound A hS P K (e := e) hd hw hh hm (by linarith)⟩

theorem prefix_estimate_rat {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) :
    PrefixEstimate (x:ℝ) := by
  obtain ⟨A,hA⟩ := base_of_rat hx hb
  rw [← hA]
  exact prefix_estimate A

/-- No gap or sparsity assumption is imposed on the coefficient rows. -/
theorem algebraic_independence {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1)
    {r : ℕ} {a : ℕ → Fin r → ℚ} (hf : (Set.range a).Finite) (ha : Detects a) :
    AlgebraicIndependent (algebraicClosure ℚ ℂ) (fun i ↦ (sums x a i : ℂ)) :=
  independent_of_prefix (by exact_mod_cast hx) (prefix_estimate_rat hx hb) hf ha

end FloorAdelic
