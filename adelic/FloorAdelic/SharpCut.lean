module

public import FloorAdelic.SharpWindow

/-! Move the starting cut into the past, while retaining the original
two test positions at offsets B and B+L from the new cut. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Projection Approx MvPolynomial Finset FloorRigidity Filter Real
open ReciprocalFloorSeries ReciprocalFloorSeries.Bounds ReciprocalFloorSeries.Family
open scoped Classical
attribute [local instance] cubicWeights

variable {r D t L B R M : ℕ} {A : Base} {S : Set (Fin r → ℚ)}
  {e : Fin t ≃ Word r D} {d h : ℚ} {P : MvPolynomial (Fin r) ℚ}
  {K : ℝ} {w : Word r D → ℤ}

/-- Moving forward by k leaves B more letters up to the tested prefix. -/
theorem later_before (B : ℕ) :
    Later A e (encode d '' S) (fun k ↦ Failure A e S d P K L (k+B)) := by
  intro k m y hy
  obtain ⟨n,a,rfl,ha,hn,hs,rfl⟩ := hy
  rw [← Nat.add_assoc] at hn
  rw [← Nat.add_assoc n k B] at ha hs
  refine ⟨fun j ↦ raw A d a (n+j),fun j ↦ encode d (a (n+j)),
    raw_path A d (fun i hi ↦ ha i (by omega)),rfl,n+k,a,stages_add n k,?_⟩
  rw [Nat.zero_add]
  exact ⟨ha,hn,hs,rfl⟩

theorem earlier_before (B : ℕ) :
    Earlier A e (encode d '' S) (fun k ↦ Failure A e S d P K L (k+B)) := by
  intro k R
  simpa only [show k+B+R = k+R+B by omega] using
    (earlier (A := A) (e := e) (d := d) (S := S) (P := P) (K := K) (L := L) (k+B) R)

/-- From failures at the original test, extract a single fixed word
starting B places earlier and the independent basis at that cut. -/
theorem sharp_prefix_bound (A : Base) (hS : S.Finite) (P : MvPolynomial (Fin r) ℚ)
    (K : ℝ) {e : Fin t ≃ Word r D} (hd : Integral S d) (hw : Reads d h w P)
    (hh : h ≠ 0) (hm : LetterBound A S d M)
    (ho : TranslationBound r D B (B+L) R)
    (hL : (t:ℝ) * ↑(M*D : ℕ) < 3^(B+L) - R - 1) :
    ∀ᶠ n in atTop, ∀ a : ℕ → Fin r → ℚ, (∀ j < n+L, a j ∈ S) →
      |aeval (partialSums (base A) a (n+L)) P| ≤ K / height (base A) (n+L) →
      aeval (partialSums (base A) a n) P = 0 := by
  by_contra hbad
  obtain ⟨T,u,ht,hp⟩ := failures A e d hbad
  have hC := hS.image (encode d)
  obtain ⟨V,v₀,c₀,hV,_,_,_,hv₀⟩ := past_block ht hC hp earlier B
  let Q := fun k ↦ Failure A e S d P K L (k+B)
  have hb : Bounded A Q (M*D : ℕ) := fun k _ _ hq ↦ bounded hm (k+B) _ _ hq
  obtain ⟨U,y,s,f,hi,hy,hle,hz,hf⟩ :=
    basis_at_test (B+L) hV hC (P := Q) hv₀ hb (Nat.cast_nonneg _)
      (earlier_before B) (later_before B)
  let b : ℝ := ↑(M*D : ℕ)
  let test := fun m (x : ℕ → Option (Fin r) → ℤ) ↦ state e (x 0) = y m ∧
    (∑ i, w (e i) * state e (x B) i ≠ 0) ∧
    |((∑ i, w (e i) * state e (x (B+L)) i : ℤ) : ℝ)| ≤
      (|(h:ℝ)| * |K|) * exp (((cost D (B+L):ℝ) + b - 3^(B+L)) * rate A * m)
  have paths (m) (hmem : m ∈ U) : ∃ x c, Path A (encode d '' S) m (B+L) x c ∧ test m x := by
    have hy' := hy m hmem
    simp only [Q,Nat.zero_add] at hy'
    obtain ⟨n,a,rfl,ha,hn,hs,he⟩ := hy'
    have hfail : Failure A e S d P K L 0 (stages (n+B)) (state e (raw A d a (n+B))) :=
      ⟨n+B,a,rfl,ha,hn,hs,rfl⟩
    rw [Nat.add_assoc] at ha hs
    exact ⟨fun j ↦ raw A d a (n+j),fun j ↦ encode d (a (n+j)),
      raw_path A d ha,he,read_ne hd hw hh hfail,read_small hd hw hm e ha hs⟩
  obtain ⟨V',hs,hi',v,c,hc,hx⟩ := select_path (Q := test) hi hC paths
  have he : Fixed V' (stage e v 0) (fun m ↦ y m ∘ f) := by
    obtain ⟨q,N,hq,hN⟩ := hf
    refine ⟨q,N,hq,fun m hmem ↦ ?_⟩
    have h0 : stage e v 0 m = y m := (hx m hmem).1
    rw [h0]
    exact hN m (hs hmem)
  have hh' : Height A V' (fun m ↦ y m ∘ f) b :=
    fun ε hε ↦ (hb _ _ _ hy ε hε).mono fun m h hmem i ↦ h (hs hmem) (f i)
  have hk := sharp_window hc (Nat.le_add_right B L) ho hi' (hz.mono hs) he hh' (w ∘ e)
    (fun m hmem ↦ (hx m hmem).2.1) (K := |(h:ℝ)| * |K|) (fun m hmem ↦ (hx m hmem).2.2)
  exact hL.not_ge (hk.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)))

/-- The positive gap in the exponents can cover any fixed height budget. -/
theorem past_length {H : ℕ} (hL : H < 3^(L+1)) (b : ℝ) :
    ∃ B : ℕ, 0 < B ∧ b < (3:ℝ)^(B+L) - ↑(3^(B-1)*H : ℕ) - 1 := by
  obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 3)).eventually
    (eventually_gt_atTop (b + 1))).exists
  refine ⟨k+1,Nat.succ_pos k,?_⟩
  have h : (H:ℝ) + 1 ≤ 3^(L+1) := by exact_mod_cast hL
  rw [show k+1+L = k+(L+1) by omega,pow_add,Nat.add_sub_cancel]
  push_cast
  linarith [mul_le_mul_of_nonneg_left h (show (0:ℝ) ≤ 3^k by positivity)]

end FloorAdelic.Homogeneous
