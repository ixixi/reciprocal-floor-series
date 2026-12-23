module

public import ReciprocalFloorSeries.Window

/-! Reduction of the upper bound to separation of rational numbers from
finite blocks. The input contains neither a limit nor an infinite series. -/

@[expose] public section
noncomputable section

open Filter
open scoped ENNReal

namespace ReciprocalFloorSeries
open Bounds

namespace Window

def block (A : ℝ) (n L : ℕ) (c : ℕ → ℚ) : ℝ :=
  ∑ j ∈ Finset.range L, (c j : ℝ) * weight A (n+j)

/-- Each positive signed index `b` gives an exclusion range for a fixed
finite block. The threshold is uniform over the finite alphabet. -/
def Separation (A : ℝ) : Prop :=
  ∀ S : Set ℚ, S.Finite → ∀ L : ℕ, ∀ᶠ n in atTop,
    ∀ c : ℕ → ℚ, (∀ j < L, c j ∈ S) → ∀ b ∈ digits c L, 0 < b →
    ∀ (p : ℤ) (q : ℕ), 0 < q → (q : ℝ) ≤ height A n ^ (b-1) →
    1 / (height A n ^ (b+1) * q) ≤ |block A n L c - (p : ℝ) / q|

variable {A : ℝ} {a : ℕ → ℚ}

theorem height_add (A : ℝ) (n L : ℕ) :
    height A (n+L) = height A n ^ (3^L : ℕ) := by
  rw [height, height, ← pow_mul, ← pow_add, show n+L+1 = n+1+L by omega]

theorem block_eq (A : ℝ) (a : ℕ → ℚ) (n L : ℕ) :
    block A n L (fun j => a (n+j)) = truncation A a (n+L) - truncation A a n := by
  simp [block, truncation, Finset.sum_range_add]

/-- Put the denominator in a band of fixed logarithmic width. -/
theorem scale (hA : 1 < A) {K : ℝ} (hK : 1 ≤ K) (N : ℕ) {q : ℝ}
    (hq : height A N ^ K ≤ q) :
    ∃ n ≥ N, ∃ u : ℝ, K ≤ u ∧ u < 3*K ∧ q = height A n ^ u := by
  have h1 (n : ℕ) : 1 < height A n :=
    one_lt_pow₀ hA (by positivity : (3:ℕ)^(n+1) ≠ 0)
  have hK' : 0 < K := zero_lt_one.trans_le hK
  have hp : 0 < q := (Real.rpow_pos_of_pos (zero_lt_one.trans (h1 N)) K).trans_le hq
  have h : ∃ i, N ≤ i ∧ q < height A i ^ K := by
    obtain ⟨i,hi,hi'⟩ := ((eventually_ge_atTop N).and
      ((height_tendsto hA).eventually (eventually_gt_atTop q))).exists
    exact ⟨i,hi,hi'.trans_le (by simpa using
      Real.rpow_le_rpow_of_exponent_le (h1 i).le hK)⟩
  obtain ⟨hl,hu⟩ := Nat.find_spec h
  have hne : Nat.find h ≠ N := by intro he; rw [he] at hu; exact hu.not_ge hq
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find h ≠ 0 by omega)
  rw [hn] at hl hu
  have hn' : N ≤ n := by omega
  have hlow : height A n ^ K ≤ q := le_of_not_gt (fun ht =>
    Nat.find_min h (show n < Nat.find h by omega) ⟨hn',ht⟩)
  have hx := h1 n
  have hx' := zero_lt_one.trans hx
  have he : q = height A n ^ (Real.log q / Real.log (height A n)) := by
    rw [Real.rpow_def_of_pos hx', mul_div_cancel₀ _ (Real.log_pos hx).ne', Real.exp_log hp]
  have ht : q < height A n ^ (3*K) := by
    rw [Real.rpow_mul hx'.le, Real.rpow_ofNat]
    simpa [height_add] using hu
  rw [he] at hlow ht
  exact ⟨n,hn',_,(Real.rpow_le_rpow_left_iff hx).mp hlow,
    (Real.rpow_lt_rpow_left_iff hx).mp ht,he⟩

/-- The prefix before a window costs at most one unit of the log scale. -/
theorem prefix_fraction (hA : 1 < A) (hz : ∀ n, ∃ z : ℤ, a n = z)
    (n : ℕ) (p : ℤ) {q : ℕ} (hq : 0 < q) :
    ∃ (P : ℤ) (Q : ℕ), 0 < Q ∧ (Q : ℝ) ≤ q * height A n ∧
      (p : ℝ) / q - truncation A a n = (P : ℝ) / Q := by
  obtain ⟨d,z,hd,hd',_,he⟩ := fraction hA hz n
  have hle : (d : ℝ) ≤ height A n := by
    apply hd'.trans
    rw [height, ← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le hA.le
    push_cast
    rw [pow_succ]
    linarith [mass_bound a n, mass_nonneg a n]
  refine ⟨p*d-z*q,q*d,by positivity,?_,?_⟩
  · rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · rw [he]
    push_cast
    field_simp

theorem choose_index {r s K u : ℝ} {L n : ℕ}
    (hr : 2 ≤ r) (hs : r < s) (hK : 1 ≤ K) (hk : 3*r+4 < (s-r)*K)
    (hl : s*(3*K+3) < (3 : ℝ)^L)
    (hm : ∀ i ≥ n, (3 : ℝ)^i ≤ r * mass a i) (hu : K ≤ u) (hu' : u < 3*K) :
    ∃ b ∈ digits (fun j => a (n+j)) L, u+2 < b ∧ b+u+3 ≤ u*s := by
  have h0 : 0 < r := by linarith
  have h := shift_bound h0.le hm
  have ht : u+2 < mass (fun j => a (n+j)) L := by
    apply lt_of_mul_lt_mul_left _ h0.le
    linarith [h L, mul_lt_mul_of_pos_left hu' h0, mul_lt_mul_of_pos_right hs
      (show 0 < 3*K+3 by linarith)]
  obtain ⟨b,hb,hb',hgap⟩ := next_digit hr (L := L) (fun i _ _ => h i)
    (by linarith [mass_nonneg (fun j => a (n+j)) L]) ht
  rw [abs_of_pos (show 0 < u+2 by linarith)] at hgap
  exact ⟨b,hb,hb', by linarith [mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hs.le)]⟩

theorem upper_integral (hA : 1 < A) (hw : Separation A)
    (hz : ∀ i, ∃ z : ℤ, a i = z) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) : exponent (series A a) ≤ growth a := by
  refine iSup_le fun s => iSup_le fun hs => le_of_not_gt fun h => ?_
  obtain ⟨r,hr0,hr,hrs⟩ := ENNReal.lt_iff_exists_real_btwn.mp h
  have hrs' := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr0).mp hrs
  have hr2 : 2 ≤ r := by
    have he := (two_le_growth ha).trans_lt hr
    rw [← ENNReal.ofReal_ofNat 2] at he
    exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by norm_num)).mp he).le
  obtain ⟨K,hK,hk⟩ : ∃ K : ℝ, 1 ≤ K ∧ 3*r+4 < (s-r)*K := by
    have hsr : 0 < s-r := by linarith
    obtain ⟨K,hK⟩ := exists_gt (max 1 ((3*r+4)/(s-r)))
    exact ⟨K, (max_lt_iff.mp hK).1.le, (div_lt_iff₀' hsr).mp (max_lt_iff.mp hK).2⟩
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (s*(3*K+3)) (by norm_num : (1:ℝ) < 3)
  obtain ⟨M,hM⟩ := (hf.image (fun c : ℚ => |(c : ℝ)|)).bddAbove
  let C := |M| + 1
  have hC : 0 < C := by unfold C; positivity
  have hc (i : ℕ) : |(a i : ℝ)| ≤ C :=
    (hM (Set.mem_image_of_mem (fun c : ℚ => |(c : ℝ)|) (Set.mem_range_self i))).trans
      ((le_abs_self M).trans (by unfold C; linarith))
  let T := 2 * C * (1 - A⁻¹)⁻¹
  have hT : 0 ≤ T := by
    have := sub_pos.mpr (inv_lt_one_of_one_lt₀ hA)
    unfold T
    positivity
  obtain ⟨R,hR⟩ := hs
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventual_mass ha hr).and
    ((hw _ hf L).and ((height_tendsto hA).eventually (eventually_gt_atTop (T+R)))))
  obtain ⟨q,⟨p,_,hp⟩,hq⟩ := (hR.and_eventually
    (tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (height A N ^ K)))).exists
  have hq0 : (0 : ℝ) < q :=
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (height_one hA N)) K).trans_le hq
  have hq' : 0 < q := by exact_mod_cast hq0
  obtain ⟨n,hn,u,hu,hu',he⟩ := scale hA hK N hq
  obtain ⟨b,hb,hb',hb''⟩ := choose_index hr2 hrs' hK hk hL
    (fun i hi => (hN i (hn.trans hi)).1) hu hu'
  obtain ⟨P,Q,hQ,hQ',hPQ⟩ := prefix_fraction hA hz n p hq'
  have hx := height_one hA n
  have hx' : 0 < height A n := zero_lt_one.trans_le hx
  have hden : (Q : ℝ) ≤ height A n ^ (u+1) := by
    rw [Real.rpow_add hx', Real.rpow_one, ← he]
    exact hQ'
  have hlo := (hN n hn).2.1 (fun j => a (n+j)) (fun _ _ => Set.mem_range_self _)
    b hb (by linarith) P Q hQ
    (hden.trans (Real.rpow_le_rpow_of_exponent_le hx (by linarith)))
  have ht : (q : ℝ)^s ≤ height A (n+L) := by
    rw [he, ← Real.rpow_mul hx'.le, height_add, ← Real.rpow_natCast (height A n) (3^L)]
    apply Real.rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith [mul_lt_mul_of_pos_right hu' (show 0 < s by linarith)]
  have htail : |series A a - truncation A a (n+L)| ≤ T / (q : ℝ)^s :=
    (error_bound hA hC hc _).trans (div_le_div_of_nonneg_left hT (by positivity) ht)
  have hupper : |truncation A a (n+L) - (p : ℝ)/q| < height A n / (q : ℝ)^s := by
    calc
      _ ≤ |series A a - truncation A a (n+L)| + |series A a - (p : ℝ)/q| := by
        rw [abs_sub_comm (series A a)]
        exact abs_sub_le _ _ _
      _ < T / (q : ℝ)^s + R / (q : ℝ)^s := add_lt_add_of_le_of_lt htail hp
      _ < _ := by rw [← add_div]; exact div_lt_div_of_pos_right (hN n hn).2.2 (by positivity)
  rw [block_eq, ← hPQ, sub_sub_sub_cancel_right] at hlo
  apply (hlo.trans_lt hupper).not_ge
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, he, ← Real.rpow_mul hx'.le]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hden (by positivity)) hx'.le).trans ?_
  rw [← Real.rpow_add hx', mul_comm, ← Real.rpow_add_one hx'.ne']
  exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)

end Window

/-- The finite-block input suffices for exact equality, including infinity.
No assumption on its validity for any base is built into this theorem. -/
theorem exponent_eq_of_separation {A : ℝ} {a : ℕ → ℚ} (hA : 1 < A)
    (hw : Window.Separation A) (hf : (Set.range a).Finite)
    (ha : ∃ᶠ n in atTop, a n ≠ 0) : exponent (series A a) = subsequenceGrowth a := by
  rw [← growth_eq_subsequence ha]
  refine le_antisymm ?_ (growth_le_exponent hA hf ha)
  obtain ⟨d,hd,hz⟩ := clear_denominators hf
  have hf' : (Set.range fun n => d * a n).Finite :=
    (hf.image (d * ·)).subset (by rintro _ ⟨n, rfl⟩; exact ⟨a n, ⟨n, rfl⟩, rfl⟩)
  have he := Window.upper_integral hA hw hz hf' (ha.mono fun _ hn => mul_ne_zero hd hn)
  rw [growth_scale hd] at he
  simpa only [series, Rat.cast_mul, mul_assoc, tsum_mul_left, exponent,
    LiouvilleWith.rat_mul_iff hd] using he

end ReciprocalFloorSeries
