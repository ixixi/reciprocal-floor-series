module

public import ReciprocalFloorSeries.IntegerBase
public import ReciprocalFloorSeries.Upper

/-! Exact irrationality exponents at integer bases. A denominator comparison
works with all finite rational alphabets, including signs and omissions. -/
@[expose] public section
noncomputable section
open Filter Finset
open scoped ENNReal

namespace ReciprocalFloorSeries
open Bounds

variable {b : ℕ} {a : ℕ → ℚ}

/-- Gaps between consecutive nonzero coefficients, using the positive stage numbers. -/
def retainedGap (a : ℕ → ℚ) (k : ℕ) : ℕ := retained a (k+1) - retained a k

def integerGrowth (a : ℕ → ℚ) : ℝ≥0∞ :=
  limsup (fun k ↦ ENNReal.ofReal ((3:ℝ)^retainedGap a k)) atTop

namespace IntegerExact

private def idx (a : ℕ → ℚ) := Nat.nth (fun n ↦ a n ≠ 0)

private theorem increasing (ha : ∃ᶠ n in atTop, a n ≠ 0) : StrictMono (idx a) :=
  Nat.nth_strictMono (Nat.frequently_atTop_iff_infinite.mp ha)

private theorem nonzero (ha : ∃ᶠ n in atTop, a n ≠ 0) (k : ℕ) : a (idx a k) ≠ 0 :=
  Nat.nth_mem_of_infinite (Nat.frequently_atTop_iff_infinite.mp ha) k

private theorem height_gap (ha : ∃ᶠ n in atTop, a n ≠ 0) (A : ℝ) (k : ℕ) :
    height A (idx a (k+1)) = height A (idx a k) ^ ((3:ℝ)^retainedGap a k) := by
  have h : idx a k < idx a (k+1) := increasing ha (Nat.lt_succ_self k)
  have he : idx a k + retainedGap a k = idx a (k+1) := by
    change idx a k + (idx a (k+1)+1 - (idx a k+1)) = _
    omega
  have hh := Window.height_add A (idx a k) (retainedGap a k)
  rw [he, ← Real.rpow_natCast] at hh
  push_cast at hh
  exact hh

private theorem between (ha : ∃ᶠ n in atTop, a n ≠ 0) {k n : ℕ}
    (h₁ : idx a k < n) (h₂ : n ≤ idx a (k+1)) (A : ℝ) :
    truncation A a n = truncation A a (idx a k+1) := by
  induction n, h₁ using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have hz : a n = 0 := by
      by_contra hne
      obtain ⟨i, hi⟩ : ∃ i, idx a i = n :=
        Nat.subset_range_nth (p := fun j ↦ a j ≠ 0) hne
      have hki : k < i := (increasing ha).lt_iff_lt.mp (by omega)
      have hik : i < k+1 := (increasing ha).lt_iff_lt.mp (by omega)
      omega
    have he : truncation A a (n+1) = truncation A a n + (a n:ℝ)*weight A n :=
      sum_range_succ _ _
    rw [he, hz, Rat.cast_zero, zero_mul, add_zero]
    exact ih (by omega)

private theorem weight_eq (b n : ℕ) : weight b n = (height b n)⁻¹ := by
  unfold weight height
  rw [← Nat.cast_pow, Nat.floor_natCast, Nat.cast_pow]

private theorem prefix_fraction (hb : 1 < b) (hz : ∀ i, ∃ z : ℤ, a i = z) (n : ℕ) :
    ∃ p : ℤ, truncation b a n = (p:ℝ) / (b:ℝ) ^ (3^n : ℕ) := by
  have hb₀ : (0:ℝ) < b := by exact_mod_cast zero_lt_one.trans hb
  induction n with
  | zero => exact ⟨0, by simp [truncation]⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    obtain ⟨z,he⟩ := hz n
    refine ⟨p*((b:ℤ)^(3^n : ℕ))^2 + z, ?_⟩
    have ht : truncation b a (n+1) = truncation b a n + (a n:ℝ)*weight b n :=
      sum_range_succ _ _
    rw [ht,hp,he,weight_eq,height,pow_succ 3 n,pow_mul]
    push_cast
    field_simp

/-- A partial sum with final nonzero letter z has the form (uR²+z)/R³.
Multiplication by z-uR² shows that R³ divides qz², including when b is composite. -/
private theorem exact_denominator {R u z p : ℤ} {q : ℕ}
    (hR : 0 < (R:ℝ)) (hq : 0 < (q:ℝ)) (hz : z ≠ 0)
    (he : (u:ℝ)/R + z * ((R:ℝ)^3)⁻¹ = (p:ℝ)/q) :
    (R:ℝ)^3 ≤ q * |(z:ℝ)|^2 := by
  let m : ℤ := p * (z-u*R^2) + q*u^2*R
  have h : (m:ℝ) * (R:ℝ)^3 = q * (z:ℝ)^2 := by
    have hh : (p:ℝ)*R^3 = ((u:ℝ)*R^2 + z)*q := by
      rw [← div_eq_div_iff hq.ne' (pow_pos hR _).ne', ← he]
      field_simp
    unfold m
    push_cast
    calc
      _ = (p:ℝ)*R^3 * (z-u*(R:ℝ)^2) + q*(u:ℝ)^2 * (R:ℝ)^4 := by ring
      _ = _ := by rw [hh]; ring
  have hm : m ≠ 0 := by
    intro h₀
    rw [h₀,Int.cast_zero,zero_mul] at h
    have hz' : (z:ℝ) ≠ 0 := by exact_mod_cast hz
    exact (by positivity : 0 < (q:ℝ) * (z:ℝ)^2).ne h
  have habs := congrArg abs h
  rw [abs_mul,abs_of_pos (pow_pos hR _),abs_of_nonneg (mul_nonneg hq.le (sq_nonneg _))] at habs
  rw [sq_abs,← habs]
  exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast Int.one_le_abs hm)

private theorem last_bound (hb : 1 < b) (hz : ∀ i, ∃ z : ℤ, a i = z)
    {p : ℤ} {q n : ℕ} (hq : 0 < (q:ℝ)) (hn : a n ≠ 0)
    (he : truncation b a (n+1) = (p:ℝ)/q) :
    height b n ≤ q * |(a n:ℝ)|^2 := by
  obtain ⟨u,hu⟩ := prefix_fraction hb hz n
  obtain ⟨z,hz'⟩ := hz n
  have hz₀ : z ≠ 0 := fun h ↦ hn (by simp [hz', h])
  have ht : truncation b a (n+1) = truncation b a n + (a n:ℝ)*weight b n :=
    sum_range_succ _ _
  have hb₀ : (0:ℝ) < b := by exact_mod_cast zero_lt_one.trans hb
  rw [ht,hu,weight_eq,height,hz',pow_succ 3 n,pow_mul] at he
  rw [height,hz',pow_succ 3 n,pow_mul]
  push_cast at he ⊢
  have hh := exact_denominator (R := (b:ℤ)^(3^n : ℕ)) (u := u) (p := p)
    (by push_cast; positivity) hq hz₀ (by push_cast; exact he)
  push_cast at hh
  exact hh

private theorem fraction_spread {q : ℕ} {p r u : ℤ} (hr : 0 < (r:ℝ)) (hq : 0 < (q:ℝ))
    (hne : (u:ℝ)/r ≠ (p:ℝ)/q) :
    1 / (q * (r:ℝ)) ≤ |(u:ℝ)/r - (p:ℝ)/q| := by
  have h : u*(q:ℤ) - p*r ≠ 0 := by
    intro he
    apply hne
    rw [div_eq_div_iff hr.ne' hq.ne']
    exact_mod_cast sub_eq_zero.mp he
  have h' : 1 ≤ |(u:ℝ)*q - p*r| := by exact_mod_cast Int.one_le_abs h
  rw [div_sub_div _ _ hr.ne' hq.ne', abs_div, abs_of_pos (mul_pos hr hq),
    mul_comm (q:ℝ), mul_comm (r:ℝ) (p:ℝ)]
  exact div_le_div_of_nonneg_right h' (by positivity)

private theorem bounded (hf : (Set.range a).Finite) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, |(a n : ℝ)| ≤ C := by
  obtain ⟨M,hM⟩ := (hf.image (fun q : ℚ ↦ |(q : ℝ)|)).bddAbove
  exact ⟨|M|+1,by positivity,fun n ↦
    (hM (Set.mem_image_of_mem (fun q : ℚ ↦ |(q : ℝ)|) (Set.mem_range_self n))).trans
      ((le_abs_self M).trans (by linarith))⟩

private theorem lower (hb : 1 < b) (hz : ∀ i, ∃ z : ℤ, a i = z)
    (hf : (Set.range a).Finite) (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    integerGrowth a ≤ exponent (series b a) := by
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  obtain ⟨C,hC,hc⟩ := bounded hf
  by_contra! h
  obtain ⟨s,hs,hx,hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hg : ∃ᶠ k in atTop, s < (3:ℝ)^retainedGap a k := by
    unfold integerGrowth at hr
    exact (frequently_lt_of_lt_limsup (h := hr)).mono fun _ hn ↦
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hs).mp hn
  let q (k : ℕ) := b ^ (3^(idx a k + 1) : ℕ)
  have hq : Tendsto q atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hb).comp
      ((tendsto_pow_atTop_atTop_of_one_lt (show 1 < (3:ℕ) by decide)).comp
        ((tendsto_add_atTop_nat 1).comp (increasing ha).tendsto_atTop))
  apply hx.not_ge
  refine le_iSup₂_of_le s ?_ le_rfl
  refine ⟨2*C*(1-(b:ℝ)⁻¹)⁻¹+1,hq.frequently (hg.mono fun k hk ↦ ?_)⟩
  obtain ⟨p,hp⟩ := prefix_fraction hb hz (idx a k+1)
  refine ⟨p,(irrational_series hb' hf ha).ne_rational p _,?_⟩
  have he := between ha (k := k) (n := idx a (k+1)) (increasing ha (Nat.lt_succ_self k)) le_rfl b
  change truncation b a (idx a k+1) = (p:ℝ) / height b (idx a k) at hp
  rw [show (q k:ℝ) = height b (idx a k) by simp [q,height], ← hp, ← he]
  have ht := error_bound hb' hC hc (idx a (k+1))
  rw [height_gap ha] at ht
  have hv := height_one hb' (idx a k)
  have hpos : 0 < 1-(b:ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb')
  have hd : 0 < height b (idx a k) ^ s := Real.rpow_pos_of_pos (zero_lt_one.trans_le hv) _
  exact ht.trans_lt ((div_le_div_of_nonneg_left (by positivity) hd
    (Real.rpow_le_rpow_of_exponent_le hv hk.le)).trans_lt
      (div_lt_div_of_pos_right (by linarith) hd))

/-- Choose the truncation scale to make the tail smaller than half the
separation between two unequal rationals. -/
private theorem cutoff (hb : (1:ℝ) < b) {N : ℕ} {y : ℝ} (hy : height b N ^ 2 ≤ y) :
    ∃ n ≥ N, y ≤ height b n ^ 2 ∧ height b n ≤ y ^ 2 := by
  obtain ⟨n,hn,u,hu,hu',he⟩ := Window.scale hb (show (1:ℝ) ≤ 2 by norm_num) N
    (q := y) (by simpa using hy)
  have hh := height_one hb n
  have hp := zero_lt_one.trans_le hh
  refine ⟨n+1,by omega,?_⟩
  rw [Window.height_add, he, ← Real.rpow_natCast (height b n) (3^1),
      ← Real.rpow_natCast (height b n ^ _) 2, ← Real.rpow_natCast (height b n ^ u) 2,
      ← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le]
  push_cast
  exact ⟨Real.rpow_le_rpow_of_exponent_le hh (by linarith),
    Real.rpow_le_rpow_of_exponent_le hh (by linarith)⟩

private theorem locate (ha : ∃ᶠ n in atTop, a n ≠ 0) {n K : ℕ} (hn : idx a K ≤ n) :
    ∃ k ≥ K, idx a k ≤ n ∧ n < idx a (k+1) := by
  have h : ∃ k, n < idx a k := ((increasing ha).tendsto_atTop.eventually
    (eventually_gt_atTop n)).exists
  have h₁ := Nat.find_spec h
  have h₂ : K < Nat.find h := (increasing ha).lt_iff_lt.mp (hn.trans_lt h₁)
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h ≠ 0 by omega)
  rw [hk] at h₁ h₂
  exact ⟨k, by omega, le_of_not_gt (Nat.find_min h (show k < Nat.find h by omega)), h₁⟩

private theorem half_gap {x y z T Y W : ℝ} (hy : 0 < Y) (hw : 0 < W)
    (h : 2*T*Y ≤ W) (h₁ : 1/Y ≤ |x-y|) (h₂ : |x-z| ≤ T/W) :
    1/(2*Y) ≤ |z-y| := by
  have hu := h₂.trans ((div_le_div_iff₀ hw (by positivity : 0 < 2*Y)).mpr
    (by linarith : T*(2*Y) ≤ 1*W))
  have hv := h₁.trans (abs_sub_le x z y)
  rw [show 1/Y = 2*(1/(2*Y)) by ring] at hv
  linarith

private theorem tail_lower (hb : (1:ℝ) < b) (hz : ∀ i, ∃ z : ℤ, a i = z)
    {C : ℝ} (hC : 0 < C) (hc : ∀ i, |(a i:ℝ)| ≤ C) :
    ∀ᶠ i in atTop, a i ≠ 0 →
      1/(2*height b i) ≤ |series b a - truncation b a i| := by
  let T := 2*C*(1-(b:ℝ)⁻¹)⁻¹
  filter_upwards [(height_tendsto hb).eventually (eventually_ge_atTop (2*T))]
    with i hi
  intro hne
  have hh := height_one hb i
  have hp := zero_lt_one.trans_le hh
  have h₁ : 2*T*height b i ≤ height b (i+1) := by
    rw [Window.height_add, pow_one, pow_succ]
    exact mul_le_mul_of_nonneg_right (hi.trans (by nlinarith)) hp.le
  have h₂ : 1/height b i ≤ |truncation b a (i+1) - truncation b a i| := by
    obtain ⟨z,he⟩ := hz i
    have hz₀ : z ≠ 0 := fun h ↦ hne (by simp [he,h])
    have ht : truncation b a (i+1) = truncation b a i + (a i:ℝ)*weight b i :=
      sum_range_succ _ _
    rw [ht, add_sub_cancel_left, abs_mul, he]
    exact (weights hb i).1.trans ((le_abs_self _).trans
      (le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast Int.one_le_abs hz₀)))
  apply half_gap hp (zero_lt_one.trans_le (height_one hb _)) h₁ h₂
  rw [abs_sub_comm]
  exact error_bound hb hC hc (i+1)

private theorem three_le_gap (ha : ∃ᶠ n in atTop, a n ≠ 0) (k : ℕ) :
    3 ≤ (3:ℝ)^retainedGap a k := by
  have h : idx a k < idx a (k+1) := increasing ha (Nat.lt_succ_self k)
  have h' : 1 ≤ retainedGap a k := by
    change 1 ≤ idx a (k+1)+1 - (idx a k+1)
    omega
  simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) h'

private theorem upper (hb : 1 < b) (hz : ∀ i, ∃ z : ℤ, a i = z)
    (hf : (Set.range a).Finite) (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    exponent (series b a) ≤ integerGrowth a := by
  refine iSup_le fun s ↦ iSup_le fun hs ↦ le_of_not_gt fun h ↦ ?_
  obtain ⟨r,hr₀,hr,hrs⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hrs' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr₀).mp hrs
  have hb' : (1:ℝ) < b := by exact_mod_cast hb
  obtain ⟨C,hC,hc⟩ := bounded hf
  let T := 2*C*(1-(b:ℝ)⁻¹)⁻¹
  let M := 2*T+1
  have hT : 0 < T := by
    have := sub_pos.mpr (inv_lt_one_of_one_lt₀ hb')
    unfold T; positivity
  have hM : 1 ≤ M := by unfold M; linarith
  have hM₀ := zero_lt_one.trans_le hM
  have hg : ∀ᶠ k in atTop, (3:ℝ)^retainedGap a k < r := by
    unfold integerGrowth at hr
    exact (eventually_lt_of_limsup_lt hr).mono fun _ hk ↦
      (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)).mp hk
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hg.and
    ((increasing ha).tendsto_atTop.eventually (tail_lower hb' hz hC hc)))
  have hr₃ := (three_le_gap ha K).trans (hK K le_rfl).1.le
  let D := max (M^2) ((C^2)^r)
  obtain ⟨R,hR,hq⟩ := hs.exists_pos
  obtain ⟨q,⟨hq₁,p,_,hp⟩,hq₂,hq₃⟩ := (hq.and_eventually
    ((tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (height b (idx a K)^2))).and
      (((tendsto_rpow_atTop (sub_pos.mpr hrs')).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (2*R*D))))).exists
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq₁
  have hq₀ := zero_lt_one.trans_le hq'
  have hbad (Y : ℝ) (hy : 0 < Y) (hy' : Y ≤ D * (q:ℝ)^r)
      (hl : 1/(2*Y) ≤ |series b a - (p:ℝ)/q|) : False := by
    apply (hl.trans_lt hp).not_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    change 2*R*D ≤ (q:ℝ)^(s-r) at hq₃
    rw [Real.rpow_sub hq₀] at hq₃
    exact (by linarith [mul_le_mul_of_nonneg_left hy' hR.le] :
      R*(2*Y) ≤ 2*R*D*(q:ℝ)^r).trans ((le_div_iff₀ (by positivity)).mp hq₃)
  obtain ⟨n,hn,hlo,hhi⟩ := cutoff hb' (N := idx a K)
    (y := M*q) (le_trans hq₂ (le_mul_of_one_le_left hq₀.le hM))
  have hx := zero_lt_one.trans_le (height_one hb' n)
  by_cases he : truncation b a (n+1) = (p:ℝ)/q
  · obtain ⟨k,hk,hkn,hnk⟩ := locate ha hn
    have hgk := (hK k hk).1.le
    have ht := (hK (k+1) (by omega)).2 (nonzero ha _)
    have he' := (between ha (Nat.lt_succ_of_le hkn) hnk b).symm.trans he
    have he'' := (between ha (k := k) (increasing ha (Nat.lt_succ_self k)) le_rfl b).trans he'
    rw [he''] at ht
    have hbnd := last_bound hb hz hq₀ (nonzero ha k) he'
    apply hbad _ (zero_lt_one.trans_le (height_one hb' _)) _ ht
    calc
      _ = height b (idx a k) ^ ((3:ℝ)^retainedGap a k) := height_gap ha _ _
      _ ≤ height b (idx a k) ^ r := Real.rpow_le_rpow_of_exponent_le (height_one hb' _) hgk
      _ ≤ (C^2*(q:ℝ))^r := by
        apply Real.rpow_le_rpow (zero_le_one.trans (height_one hb' _)) _ hr₀
        exact hbnd.trans (by rw [mul_comm (C^2)]; gcongr; apply hc)
      _ ≤ _ := by
        rw [Real.mul_rpow (by positivity) hq₀.le]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · have hlow : 1/((q:ℝ)*height b n) ≤ |truncation b a (n+1) - (p:ℝ)/q| := by
      obtain ⟨u,hu⟩ := prefix_fraction hb hz (n+1)
      rw [hu] at he ⊢
      have hh := fraction_spread (r := (b:ℤ)^(3^(n+1) : ℕ)) (u := u) (p := p)
        (by push_cast; exact hx) hq₀ (by push_cast; exact he)
      push_cast at hh
      exact hh
    have htail : 2*T*((q:ℝ)*height b n) ≤ height b (n+1) := by
      rw [Window.height_add, pow_one, pow_succ, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hx.le
      exact (mul_le_mul_of_nonneg_right (show 2*T ≤ M by unfold M; linarith) hq₀.le).trans hlo
    refine hbad _ (mul_pos hq₀ hx) ?_ (half_gap (mul_pos hq₀ hx)
      (zero_lt_one.trans_le (height_one hb' _)) htail hlow ?_)
    · calc
        _ ≤ (q:ℝ) * (M*q)^2 := mul_le_mul_of_nonneg_left hhi hq₀.le
        _ = M^2 * (q:ℝ)^(3:ℝ) := by rw [Real.rpow_ofNat]; ring
        _ ≤ D * (q:ℝ)^r := mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow_of_exponent_le hq' hr₃) (by positivity)
          ((sq_nonneg _).trans (le_max_left _ _))
    · rw [abs_sub_comm]
      exact error_bound hb' hC hc _
end IntegerExact

/-- At an integer base, finite rational alphabets give the full successive-gap
formula. The statement includes infinitely many omissions and an infinite limsup. -/
theorem integer_base_exact (hb : 1 < b) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) :
    exponent (series b a) = integerGrowth a := by
  obtain ⟨d,hd,hz⟩ := clear_denominators hf
  have hf' : (Set.range fun n ↦ d * a n).Finite :=
    (hf.image (d * ·)).subset (by rintro _ ⟨n,rfl⟩; exact ⟨a n,⟨n,rfl⟩,rfl⟩)
  have ha' := ha.mono fun _ hn ↦ mul_ne_zero hd hn
  have he := le_antisymm (IntegerExact.upper hb hz hf' ha') (IntegerExact.lower hb hz hf' ha')
  have hg : integerGrowth (fun n ↦ d*a n) = integerGrowth a := by
    have heq : (fun n ↦ d*a n ≠ 0) = (fun n ↦ a n ≠ 0) := by
      funext n
      simp [hd]
    simp only [integerGrowth,retainedGap,retained,heq]
  rw [hg] at he
  simpa only [series, Rat.cast_mul, mul_assoc, tsum_mul_left, exponent,
    LiouvilleWith.rat_mul_iff hd] using he

/-- The largest gap occurring infinitely often determines a finite exponent. -/
theorem integer_base_gap (hb : 1 < b) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) {g : ℕ}
    (hu : ∀ᶠ k in atTop, retainedGap a k ≤ g)
    (hl : ∃ᶠ k in atTop, retainedGap a k = g) :
    exponent (series b a) = (3:ℝ≥0∞)^g := by
  rw [integer_base_exact hb hf ha, integerGrowth,
    ← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3)]
  refine le_antisymm (limsup_le_of_le (h := ?_)) (le_limsup_of_frequently_le ?_)
  · exact hu.mono fun k hk ↦ ENNReal.ofReal_le_ofReal
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk)
  · exact hl.mono fun k hk ↦ by rw [hk]

/-- The exponent is infinite for unbounded gaps. -/
theorem integer_base_unbounded_gaps (hb : 1 < b) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) (hg : ∀ g : ℕ, ∃ᶠ k in atTop, g ≤ retainedGap a k) :
    exponent (series b a) = ∞ := by
  rw [integer_base_exact hb hf ha, integerGrowth]
  by_contra hne
  obtain ⟨s,_,hs,_⟩ := ENNReal.lt_iff_exists_real_btwn.mp (lt_top_iff_ne_top.mpr hne)
  obtain ⟨g,hg'⟩ := pow_unbounded_of_one_lt s (by norm_num : (1:ℝ) < 3)
  exact hs.not_ge (le_limsup_of_frequently_le ((hg g).mono fun k hk ↦
    ENNReal.ofReal_le_ofReal (hg'.le.trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hk))))

theorem integer_base_gap_one (hb : 1 < b) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) (hg : ∀ᶠ k in atTop, retainedGap a k = 1) :
    exponent (series b a) = 3 := by
  simpa using integer_base_gap hb hf ha (hg.mono fun _ h ↦ h.le) hg.frequently

theorem integer_base_gap_two (hb : 1 < b) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0)
    (hu : ∀ᶠ k in atTop, retainedGap a k ≤ 2)
    (hl : ∃ᶠ k in atTop, retainedGap a k = 2) :
    exponent (series b a) = 9 := by
  rw [integer_base_gap hb hf ha hu hl]
  norm_num

/-- The first example in the paper, for all integer bases greater than one. -/
theorem integer_base_ones (hb : 1 < b) :
    exponent (series b (fun _ ↦ 1)) = 3 := by
  apply integer_base_gap_one hb Set.finite_range_const
    (Eventually.of_forall fun _ ↦ one_ne_zero).frequently
  exact Eventually.of_forall fun k ↦ by simp [retainedGap,retained]


open IntegerExact

private theorem next_le (ha : ∃ᶠ n in atTop, a n ≠ 0) {k n : ℕ}
    (h : idx a k < n) (hn : a n ≠ 0) : idx a (k+1) ≤ n := by
  obtain ⟨i, hi⟩ : ∃ i, idx a i = n :=
    Nat.subset_range_nth (p := fun j ↦ a j ≠ 0) hn
  have hki : k < i := (increasing ha).lt_iff_lt.mp (by omega)
  exact ((increasing ha).monotone (show k+1 ≤ i from hki)).trans_eq hi

/-- Only finitely many omissions are allowed in this case. -/
theorem integer_base_full (hb : 1 < b) (hf : (Set.range a).Finite)
    (ha : ∀ᶠ n in atTop, a n ≠ 0) : exponent (series b a) = 3 := by
  have hi := increasing ha.frequently
  apply integer_base_gap_one hb hf ha.frequently
  filter_upwards [(hi.tendsto_atTop.eventually ((tendsto_add_atTop_nat 1).eventually ha))]
    with k hk
  have hx : idx a (k+1) ≤ idx a k + 1 :=
    next_le ha.frequently (Nat.lt_succ_self _) hk
  have hy : idx a k < idx a (k+1) := hi (Nat.lt_succ_self _)
  change idx a (k+1)+1 - (idx a k + 1) = 1
  omega

/-- Infinitely many isolated omissions give exponent nine. -/
theorem integer_base_isolated (hb : 1 < b) (hf : (Set.range a).Finite)
    (hs : ∀ᶠ n in atTop, a n = 0 → a (n+1) ≠ 0) (hz : ∃ᶠ n in atTop, a n = 0) :
    exponent (series b a) = 9 := by
  have ha : ∃ᶠ n in atTop, a n ≠ 0 :=
    (tendsto_add_atTop_nat 1).frequently ((hz.and_eventually hs).mono fun _ h ↦ h.2 h.1)
  have hu : ∀ᶠ k in atTop, retainedGap a k ≤ 2 := by
    filter_upwards [(increasing ha).tendsto_atTop.eventually
        ((tendsto_add_atTop_nat 1).eventually hs)] with k hk
    have hx : idx a (k+1) ≤ idx a k + 2 := by
      by_cases h : a (idx a k + 1) = 0
      · exact next_le ha (by omega) (hk h)
      · exact (next_le ha (Nat.lt_succ_self (idx a k)) h).trans (by omega)
    change idx a (k+1)+1 - (idx a k+1) ≤ 2
    omega
  apply integer_base_gap_two hb hf ha hu
  by_contra h
  obtain ⟨K,hK⟩ := eventually_atTop.mp (hu.and (not_frequently.mp h))
  obtain ⟨n,hn,hn'⟩ := (hz.and_eventually (eventually_ge_atTop (idx a K))).exists
  obtain ⟨k,hk,hkn,hnk⟩ := locate ha hn'
  have hne : idx a k ≠ n := fun he ↦ nonzero ha k (he.symm ▸ hn)
  have hg := hK k hk
  change idx a (k+1)+1 - (idx a k+1) ≤ 2 ∧ idx a (k+1)+1 - (idx a k+1) ≠ 2 at hg
  omega

/-- An infinite support on which every fixed backward window eventually
contains at most one nonzero term has unbounded gaps. -/
theorem integer_base_sparse (hb : 1 < b) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0)
    (hs : ∀ g : ℕ, ∀ᶠ n in atTop, a n ≠ 0 → ∀ i < n, n ≤ i+g → ¬ a i ≠ 0) :
    exponent (series b a) = ∞ := by
  apply integer_base_unbounded_gaps hb hf ha
  intro g
  have h : ∀ᶠ k in atTop, g ≤ retainedGap a k := by
    filter_upwards [(tendsto_add_atTop_nat 1).eventually
      ((increasing ha).tendsto_atTop.eventually (hs g))] with k hk
    have hstep : idx a k < idx a (k+1) := increasing ha (Nat.lt_succ_self k)
    have hgap : ¬ idx a (k+1) ≤ idx a k + g :=
      fun he ↦ hk (nonzero ha _) _ hstep he (nonzero ha _)
    change g ≤ idx a (k+1)+1 - (idx a k+1)
    omega
  exact h.frequently

/-- The expression without floors, using zero-based indexing. -/
theorem integer_base_ones_tsum (hb : 1 < b) :
    exponent (∑' n : ℕ, 1 / (b:ℝ) ^ (3^(n+1) : ℕ)) = 3 := by
  simpa [series,weight_eq,height] using integer_base_ones hb
end ReciprocalFloorSeries
