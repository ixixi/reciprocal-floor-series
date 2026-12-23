module

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Range
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Digit sums and the possible positions of the last summand in a sum of powers. -/

@[expose] public section
namespace ReciprocalFloorSeries.Digit
open Finset

variable {d : ℕ}

def cost (d x : ℕ) : ℕ := (Nat.digits d x).sum

@[simp] theorem zero (d : ℕ) : cost d 0 = 0 := by
  simp [cost, Nat.digits_zero]

theorem step (hd : 1 < d) (x : ℕ) : cost d x = x % d + cost d (x/d) := by
  by_cases hx : x = 0
  · simp [hx]
  simp [cost, Nat.digits_eq_cons_digits_div hd hx]

theorem split (hd : 1 < d) {i x : ℕ} (hx : x < d^i) (u : ℕ) :
    cost d (x + d^i*u) = cost d x + cost d u := by
  induction i generalizing x with
  | zero => simp at hx; simp [hx]
  | succ i ih =>
    rw [pow_succ', mul_assoc, step hd (x + _), Nat.add_mul_mod_self_left,
      Nat.add_mul_div_left _ _ (by omega), ih, ← add_assoc, ← step hd x]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [pow_succ] at hx)

theorem decomp (hd : 1 < d) (i x : ℕ) :
    cost d x = cost d (x % d^i) + cost d (x / d^i) := by
  simpa only [Nat.mod_add_div] using split hd
    (Nat.mod_lt x (pow_pos (show 0 < d by omega) i)) (x/d^i)

theorem pos (hd : 1 < d) {x : ℕ} (hx : 0 < x) : 0 < cost d x := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    rw [step hd x]
    by_cases h : x / d = 0
    · have he := Nat.mod_add_div x d
      rw [h,mul_zero] at he
      omega
    exact Nat.add_pos_right _ (ih _ (Nat.div_lt_self hx hd) (Nat.pos_of_ne_zero h))

theorem plus_one (hd : 1 < d) (x : ℕ) : cost d (x+1) ≤ cost d x + 1 := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    have hm := Nat.mod_lt x (show 0 < d by omega)
    rw [step hd x]
    by_cases hc : x % d + 1 < d
    · have he : x+1 = x%d+1+d^1*(x/d) := by
        rw [pow_one]; have := Nat.mod_add_div x d; omega
      rw [he, split hd (by simpa using hc : x%d+1 < d^1), step hd (x%d+1),
        Nat.mod_eq_of_lt hc, Nat.div_eq_of_lt hc, zero]
      omega
    · have hpos : 0 < x := by
        have := Nat.mod_le x d
        omega
      have he : x+1 = 0+d^1*(x/d+1) := by
        rw [pow_one,mul_add,mul_one]; have := Nat.mod_add_div x d; omega
      rw [he,split hd (by simpa using (show 0 < d by omega) : 0 < d^1),zero]
      have := ih _ (Nat.div_lt_self hpos hd)
      omega

theorem power (hd : 1 < d) (x i : ℕ) : cost d (x+d^i) ≤ cost d x + 1 := by
  have hx := Nat.mod_lt x (pow_pos (show 0 < d by omega) i)
  have he : x+d^i = x%d^i + d^i*(x/d^i+1) := by
    rw [mul_add,mul_one]; have := Nat.mod_add_div x (d^i); omega
  rw [he,split hd hx,decomp hd i x]
  have := plus_one hd (x/d^i)
  omega

theorem append (hd : 1 < d) {x i : ℕ} (hx : x < d^i) :
    cost d (x+d^i) = cost d x + 1 := by
  have h : cost d 1 = 1 := by
    rw [step hd 1,Nat.mod_eq_of_lt hd,Nat.div_eq_of_lt hd,zero]
  simpa only [h,mul_one] using split hd hx 1

theorem mod_le (hd : 1 < d) (x i : ℕ) : cost d (x % d^i) ≤ cost d x :=
  (Nat.le_add_right _ _).trans_eq (decomp hd i x).symm

theorem gap (hd : 1 < d) {n i j : ℕ} (hij : i < j) (hjn : d^j ≤ n)
    (he : cost d (n%d^i) = cost d (n%d^j)) :
    cost d (n-d^j) < cost d (n-d^i) := by
  have hr : n%d^i = n%d^j := by
    have hs := decomp hd i (n%d^j)
    rw [Nat.mod_mod_of_dvd n (pow_dvd_pow d hij.le)] at hs
    have hz : n%d^j / d^i = 0 := by
      by_contra! hn
      have := pos hd (Nat.pos_of_ne_zero hn)
      omega
    simpa only [hz,mul_zero,add_zero,Nat.mod_mod_of_dvd n (pow_dvd_pow d hij.le)]
      using Nat.mod_add_div (n%d^j) (d^i)
  have hlt := pow_lt_pow_right₀ hd hij
  have hpos := pow_pos (show 0 < d by omega) i
  have hrem := Nat.mod_lt n hpos
  have ht : n%d^j + (d^j-d^i) < d^j := by omega
  have hl : n/d^j ≥ 1 := (Nat.le_div_iff_mul_le (by omega)).mpr (by simpa using hjn)
  have hc : n-d^j = n%d^j + d^j*(n/d^j-1) := by
    rw [Nat.mul_sub, mul_one]
    have := Nat.mod_add_div n (d^j)
    have : d^j ≤ d^j * (n/d^j) := Nat.le_mul_of_pos_right _ hl
    omega
  have hi : n-d^i = n%d^j + (d^j-d^i) + d^j*(n/d^j-1) := by omega
  obtain ⟨q,hq⟩ := Nat.dvd_sub (pow_dvd_pow d hij.le) (dvd_refl (d^i))
  have hq' : 0 < q := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hq;omega)
  rw [hc,hi,split hd ht,split hd (Nat.mod_lt n (by omega : 0 < d^j))]
  have ht' : cost d (n%d^j+(d^j-d^i)) = cost d (n%d^j) + cost d q := by
    rw [hq,split hd (by omega : n%d^j < d^i)]
  have := pos hd hq'
  omega

theorem choices (hd : 1 < d) (n k : ℕ) (s : Finset ℕ)
    (hs : ∀ i ∈ s, d^i ≤ n ∧ cost d (n - d^i) ≤ k) :
    s.card ≤ (k+2)*(k+1) := by
  let f := fun i => (cost d (n%d^i),cost d (n-d^i))
  have hi : Set.InjOn f (s : Set ℕ) := by
    intro i hi j hj h
    have h₁ : cost d (n%d^i) = cost d (n%d^j) := congrArg Prod.fst h
    have h₂ : cost d (n-d^i) = cost d (n-d^j) := congrArg Prod.snd h
    rcases lt_trichotomy i j with hlt|he|hlt
    · exact (gap hd hlt (hs j hj).1 h₁).ne h₂.symm |>.elim
    · exact he
    · exact (gap hd hlt (hs i hi).1 h₁.symm).ne h₂ |>.elim
  have hm : s.image f ⊆ (range (k+2)) ×ˢ (range (k+1)) := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    obtain ⟨hn,hk⟩ := hs i hi
    have h := power hd (n-d^i) i
    rw [Nat.sub_add_cancel hn] at h
    have := mod_le hd n i
    exact mem_product.mpr ⟨mem_range.mpr (by dsimp [f];omega),mem_range.mpr (by dsimp [f];omega)⟩
  simpa only [card_product,card_range,card_image_of_injOn hi] using card_le_card hm

theorem crossing (hd : 1 < d) {i j m : ℕ} (hij : i < j) (hm : m < d^j)
    (hc : d^j ≤ m+d^i) : cost d (m+d^i) ≤ cost d m := by
  let n := m+d^i
  have hp := pow_lt_pow_right₀ hd hij
  have ht : n-d^j < d^i := by dsimp [n]; omega
  have eq : n = n-d^j + d^j := (Nat.sub_add_cancel hc).symm
  have hmj : n%d^j = n-d^j := by
    conv_lhs => rw [eq]
    rw [Nat.add_mod_right,Nat.mod_eq_of_lt (ht.trans hp)]
  have hmi : n%d^i = n-d^j := by
    rw [← Nat.mod_mod_of_dvd n (pow_dvd_pow d hij.le),hmj,Nat.mod_eq_of_lt ht]
  have := gap hd hij hc (by rw [hmi,hmj])
  have ht' := append hd (ht.trans hp)
  rw [← eq] at ht'
  change cost d n ≤ cost d m
  change cost d (n-d^j) < cost d (n-d^i) at this
  rw [show n-d^i=m from Nat.add_sub_cancel _ _] at this
  omega

theorem isolated (hd : 1 < d) {n l m : ℕ} (hn : d^(l+1) ∣ n)
    (hc : cost d m ≤ cost d n) (hne : m ≠ n) : m+d^l ≤ n ∨ n+d^l ≤ m := by
  have hp : d^l < d^(l+1) := pow_lt_pow_right₀ hd (Nat.lt_succ_self l)
  obtain ⟨q,rfl⟩ := hn
  have h0 : cost d (d^(l+1)*q) = cost d q := by
    simpa only [zero,zero_add] using split hd (by omega : 0 < d^(l+1)) q
  rw [h0] at hc
  by_contra! h
  rcases lt_or_gt_of_ne hne with hlt|hlt
  · cases q with
    | zero => simp at hlt
    | succ q =>
      rw [Nat.mul_succ] at h hlt
      let t := m - d^(l+1)*q
      have he : m = t + d^(l+1)*q := by dsimp [t];omega
      have ht : t < d^(l+1) := by omega
      have hl : d^(l+1) - d^l < t := by omega
      obtain ⟨u,hu⟩ := Nat.dvd_sub (pow_dvd_pow d (show l ≤ l+1 by omega)) (dvd_refl (d^l))
      have hu' : 0 < u := Nat.pos_of_ne_zero (by intro h;rw [h,mul_zero] at hu;omega)
      rw [he,split hd ht] at hc
      have hv : t = (t - (d^(l+1)-d^l)) + d^l*u := by rw [← hu]; omega
      have hv' := pos hd (show 0 < t - (d^(l+1)-d^l) by omega)
      rw [hv,split hd (by omega : t - (d^(l+1)-d^l) < d^l)] at hc
      have := pos hd hu'
      have := plus_one hd q
      omega
  · have he := (Nat.sub_add_cancel hlt.le).symm
    have ht := pos hd (show 0 < m - d^(l+1)*q by omega)
    rw [he,split hd (by omega : m-d^(l+1)*q < d^(l+1))] at hc
    omega

end ReciprocalFloorSeries.Digit
