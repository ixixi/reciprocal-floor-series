module

public import FloorAdelic.Basis
public import FloorAdelic.Separation
public import ReciprocalFloorSeries.Stability

/-! Integral coordinates for actual partial sums. All estimates below
apply separately to every finite word from the given alphabet. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Projection Approx MvPolynomial Finset FloorRigidity Filter Real
open ReciprocalFloorSeries ReciprocalFloorSeries.Bounds ReciprocalFloorSeries.Family
open scoped Classical

variable {r D t n L M : ℕ} {A : Base} {S : Set (Fin r → ℚ)}
  {e : Fin t ≃ Word r D} {d : ℚ} {a : ℕ → Fin r → ℚ}

def encode (d : ℚ) (v : Fin r → ℚ) (i : Fin r) := (d * v i).num

def Integral (S : Set (Fin r → ℚ)) (d : ℚ) :=
  ∀ v ∈ S, ∀ i, (encode d v i : ℚ) = d * v i

theorem encoding (hS : S.Finite) : ∃ d, d ≠ 0 ∧ Integral S d := by
  let := hS.fintype
  let f (p : S × Fin r) := p.1.val p.2
  obtain ⟨d,hd,h⟩ := clear_denominators (a := f) (Set.finite_range _)
  refine ⟨d,hd,?_⟩
  intro v hv i
  obtain ⟨z,hz⟩ := h (⟨v,hv⟩,i)
  change d * v i = z at hz
  simp only [encode,hz,Rat.num_intCast]

def LetterBound (A : Base) (S : Set (Fin r → ℚ)) (d : ℚ) (M : ℕ) :=
  1 ≤ M ∧ ∀ v ∈ S, ∀ i, |(entry.pointInt (encode d v) i : ℝ)| + 1 ≤ base A ^ M

theorem bound_letters (A : Base) (hS : S.Finite) (d : ℚ) : ∃ M, LetterBound A S d M := by
  apply Eventually.exists (f := atTop)
  exact (eventually_ge_atTop 1).and (hS.eventually_all.mpr fun _ _ ↦
    eventually_all.mpr fun _ ↦ (tendsto_pow_atTop_atTop_of_one_lt (base_gt A)).eventually
      (eventually_ge_atTop _))

def floorAt (A : Base) (n : ℕ) : ℤ := ⌊A.X (stages n)⌋

theorem floor_cast (A : Base) (n : ℕ) :
    (floorAt A n : ℝ) = (⌊height (base A) n⌋₊ : ℝ) := power_floor A n

theorem floor_pos (A : Base) (n : ℕ) : 0 < floorAt A n := by
  have h : (0:ℝ) < floorAt A n := by
    rw [floor_cast]
    exact Nat.cast_pos.mpr (denom_pos (base_gt A) n)
  exact_mod_cast h

theorem floor_le (A : Base) (n : ℕ) : (floorAt A n : ℝ) ≤ height (base A) n := by
  rw [floor_cast]
  exact Nat.floor_le (zero_le_one.trans (height_one (base_gt A) n))

theorem stages_add (n k : ℕ) : stages (n+k) = move k (stages n) := by
  simp only [stages,move,← pow_add,show n+k+1 = n+1+k by omega]

def raw (A : Base) (d : ℚ) (a : ℕ → Fin r → ℚ) : ℕ → Option (Fin r) → ℤ
  | 0 => fun i ↦ if i = none then 1 else 0
  | n+1 => fun i ↦ floorAt A n * raw A d a n i +
      entry.pointInt (encode d (a n)) i * raw A d a n none

theorem raw_none (A : Base) (d : ℚ) (a : ℕ → Fin r → ℚ) (n : ℕ) :
    raw A d a (n+1) none = floorAt A n * raw A d a n none := by
  simp [raw,entry.pointInt]

theorem raw_pos (A : Base) (d : ℚ) (a : ℕ → Fin r → ℚ) (n : ℕ) :
    0 < raw A d a n none := by
  induction n with
  | zero => simp [raw]
  | succ n ih => rw [raw_none]; exact mul_pos (floor_pos A n) ih

theorem raw_path (A : Base) (d : ℚ) {n L : ℕ} (ha : ∀ i < n+L, a i ∈ S) :
    Path A (encode d '' S) (stages n) L (fun k ↦ raw A d a (n+k))
      (fun k ↦ encode d (a (n+k))) := by
  intro k hk
  have he : denom A k (stages n) = floorAt A (n+k) := by rw [floorAt,stages_add]; rfl
  rw [he]
  exact ⟨Set.mem_image_of_mem _ (ha _ (by omega)),(floor_pos _ _).ne',fun i ↦ rfl⟩

theorem raw_cast (A : Base) (hd : Integral S d) (ha : ∀ j < n, a j ∈ S) (i : Option (Fin r)) :
    (raw A d a n i : ℝ) =
      raw A d a n none * point d (partialSums (base A) a n) i := by
  cases i with
  | none => simp [point]
  | some i =>
    induction n with
    | zero => simp [raw,point,partialSums,truncation]
    | succ n ih =>
      have hz : (encode d (a n) i : ℝ) = (d:ℝ) * a n i := by
        exact_mod_cast hd _ (ha n (Nat.lt_succ_self _)) i
      have he : partialSums (base A) a (n+1) i = partialSums (base A) a n i +
          (a n i : ℝ) * (floorAt A n : ℝ)⁻¹ := by
        rw [floor_cast]
        exact sum_range_succ _ _
      have hn : (floorAt A n : ℝ) ≠ 0 := by exact_mod_cast (floor_pos A n).ne'
      rw [raw_none,raw,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_mul,
        ih (fun j hj ↦ ha j (by omega))]
      simp only [point,entry.pointInt,Int.cast_id,hz,he]
      field_simp

theorem raw_bound (hm : LetterBound A S d M) (ha : ∀ j < n, a j ∈ S) (i : Option (Fin r)) :
    |(raw A d a n i : ℝ)| ≤ height (base A) n ^ M := by
  induction n generalizing i with
  | zero =>
    have h := one_le_pow₀ (height_one (base_gt A) 0) (n := M)
    cases i <;> simp [raw] <;> linarith
  | succ n ih =>
    let x := height (base A) n
    have hx : 1 ≤ x := height_one (base_gt A) _
    have hx' : 0 < x := zero_lt_one.trans_le hx
    have hi := ih (fun j hj ↦ ha j (by omega))
    have hv : |((entry.pointInt (encode d (a n)) i : ℤ) : ℝ)| + 1 ≤ x ^ M := by
      have hle : base A ≤ x := le_self_pow₀ (base_gt A).le (by positivity : (3:ℕ)^(n+1) ≠ 0)
      apply le_trans _ (pow_le_pow_left₀ (zero_le_one.trans (base_gt A).le) hle M)
      have h := hm.2 _ (ha n (Nat.lt_succ_self _)) i
      cases i <;> simpa [entry.pointInt] using h
    have hf : |(floorAt A n : ℝ)| ≤ x := by
      rw [abs_of_pos (by exact_mod_cast floor_pos A n : 0 < (floorAt A n : ℝ))]
      exact floor_le A n
    rw [raw,Int.cast_add,Int.cast_mul,Int.cast_mul,Window.height_add,pow_one]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    refine (add_le_add (mul_le_mul hf (hi i) (abs_nonneg _) hx'.le)
      (mul_le_mul_of_nonneg_left (hi none) (abs_nonneg _))).trans ?_
    rw [← add_mul,← pow_mul]
    change (x + _) * x^M ≤ x^(3*M)
    have hm' := hm.1
    have hs : x + |((entry.pointInt (encode d (a n)) i : ℤ) : ℝ)| ≤ x^(2*M) := by
      rw [two_mul,pow_add]
      have hle : x ≤ x^M := le_self_pow₀ hx (by omega)
      nlinarith
    apply (mul_le_mul_of_nonneg_right hs (pow_nonneg hx'.le M)).trans
    rw [← pow_add,show 2*M+M = 3*M by omega]

end FloorAdelic.Homogeneous
