module

public import Mathlib.Algebra.Polynomial.Expand
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! Polynomial approximation under cubing and addition of a simple pole.
The coefficient domain will be the integral polynomial ring in the
formal floor errors. No division by a coefficient is required. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Approx

open Polynomial

variable {R : Type} [CommRing R] [IsDomain R]
  {p q r s v w : R[X]} {i j m n h : ℕ}

def Low (p : R[X]) (i n : ℕ) := p ≠ 0 → p.natDegree + i ≤ n

omit [IsDomain R] in
theorem Low.zero : Low (0 : R[X]) i n := fun h0 ↦ (h0 rfl).elim

omit [IsDomain R] in
theorem Low.weaken (hp : Low p i n) (he : n+j ≤ m+i) : Low p j m := by
  intro hn
  have := hp hn
  omega

omit [IsDomain R] in
theorem Low.add (hp : Low p i n) (hq : Low q i n) : Low (p+q) i n := by
  by_cases hp' : p = 0
  · simpa [hp'] using hq
  by_cases hq' : q = 0
  · simpa [hq'] using hp
  intro _
  have := natDegree_add_le p q
  specialize hp hp'
  specialize hq hq'
  omega

omit [IsDomain R] in
theorem Low.sub (hp : Low p i n) (hq : Low q i n) : Low (p-q) i n := by
  rw [sub_eq_add_neg]
  exact hp.add (fun hn ↦ by rw [natDegree_neg]; exact hq (neg_ne_zero.mp hn))

theorem Low.mul (hp : Low p i n) (hq : Low q j m) : Low (p*q) (i+j) (n+m) := by
  intro hn
  specialize hp (left_ne_zero_of_mul hn)
  specialize hq (right_ne_zero_of_mul hn)
  rw [natDegree_mul (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn)]
  omega

omit [IsDomain R] in
theorem Low.const (hp : Low p i n) (a : R) : Low (C a * p) i n :=
  fun hn ↦ (Nat.add_le_add_right (natDegree_C_mul_le _ _) _).trans (hp (right_ne_zero_of_mul hn))

def pole (u : R) : R[X] := X - C u

theorem pole_ne (u : R) : pole u ≠ 0 := X_sub_C_ne_zero u

theorem Low.pole_mul (hp : Low p i n) (u : R) : Low (pole u * p) i (n+1) := by
  intro hn
  specialize hp (right_ne_zero_of_mul hn)
  rw [natDegree_mul (pole_ne _) (right_ne_zero_of_mul hn),pole,natDegree_X_sub_C]
  omega

theorem Low.cancel {u : R} (hp : Low (pole u * p) i n) : Low p (i+1) n := by
  intro hn
  specialize hp (mul_ne_zero (pole_ne _) hn)
  rw [natDegree_mul (pole_ne _) hn,pole,natDegree_X_sub_C] at hp
  omega

def remn (v w q p : R[X]) := v*q - w*p

/-- The two residuals and a constant determinant certify normality at h.
The two numerators are implicitly bounded by the residual identities. -/
structure Frame (v w : R[X]) (n h : ℕ) where
  q : R[X]
  p : R[X]
  r : R[X]
  s : R[X]
  k : R
  hk : k ≠ 0
  det : q*s-r*p = C k
  first : Low q 0 h
  second : Low r 1 h
  err₀ : Low (remn v w q p) (h+1) n
  err₁ : Low (remn v w r s) h n

theorem Frame.exact_degree (f : Frame v w n h) (hw : w ≠ 0) (hd : w.natDegree = n) :
    f.q ≠ 0 ∧ f.q.natDegree = h := by
  have hn : ¬Low f.q 1 h := by
    intro he
    have hz : Low (C f.k * w) 1 n := by
      rw [← f.det,show (f.q*f.s-f.r*f.p)*w =
          f.r * remn v w f.q f.p - f.q * remn v w f.r f.s by unfold remn; ring]
      exact ((f.second.mul f.err₀).weaken (by omega)).sub
        ((he.mul f.err₁).weaken (by omega))
    have hk : C f.k ≠ 0 := C_ne_zero.mpr f.hk
    specialize hz (mul_ne_zero hk hw)
    rw [natDegree_mul hk hw, natDegree_C, hd] at hz
    omega
  have hq : f.q ≠ 0 := fun e ↦ hn (e ▸ Low.zero)
  have := f.first hq
  exact ⟨hq, by by_contra hne; exact hn (fun _ ↦ by omega)⟩

theorem Frame.second_ne (f : Frame v w n h) (hw : w ≠ 0) (hd : w.natDegree = n)
    (hh : 0 < h) : f.r ≠ 0 := by
  intro hr
  have he := f.det
  rw [hr,zero_mul,sub_zero] at he
  have hne : f.q * f.s ≠ 0 := he ▸ C_ne_zero.mpr f.hk
  have eq := congrArg natDegree he
  rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne),natDegree_C,
    (f.exact_degree hw hd).2] at eq
  omega

def start (hv : Low v 1 n) (hw : Low w 0 n) : Frame v w n 0 where
  q := 1
  p := 0
  r := 0
  s := 1
  k := 1
  hk := one_ne_zero
  det := by simp
  first := by simp [Low]
  second := Low.zero
  err₀ := by simpa [remn] using hv
  err₁ := by simpa [remn,Low] using hw

variable {S : Type} [CommRing S] [IsDomain S]

def cube (e : R →+* S) : R[X] →+* S[X] :=
  (mapRingHom e).comp (expand R 3).toRingHom

omit [IsDomain R] [IsDomain S] in
theorem cube_apply (e : R →+* S) (p : R[X]) :
    cube e p = (expand R 3 p).map e := rfl

omit [IsDomain R] [IsDomain S] in
@[simp] theorem cube_C (e : R →+* S) (a : R) :
    cube e (C a) = C (e a) := by simp [cube_apply]

omit [IsDomain R] [IsDomain S] in
@[simp] theorem cube_X (e : R →+* S) : cube e X = X^3 := by simp [cube_apply]

omit [IsDomain R] [IsDomain S] in
theorem Low.cube_bound (hp : Low p i n) (e : R →+* S) : Low (cube e p) (3*i) (3*n) := by
  intro hn
  have h := hp (fun he ↦ hn (by rw [he,map_zero]))
  rw [cube_apply]
  have he := natDegree_map_le (f := e) (p := expand R 3 p)
  rw [natDegree_expand] at he
  omega

omit [IsDomain R] [IsDomain S] in
theorem cube_coeff_one (e : R →+* S) (p : R[X]) : (cube e p).coeff 1 = 0 := by
  rw [cube_apply,coeff_map,coeff_expand (by decide : 0 < 3)]
  norm_num

omit [IsDomain R] [IsDomain S] in
theorem cube_rem (e : R →+* S) (v w q p : R[X]) :
    cube e (remn v w q p) = remn (cube e v) (cube e w) (cube e q) (cube e p) := by
  simp [remn]

/-- Adding a pole to the rational function v/w. -/
def top (v w : R[X]) (u c : R) := pole u * v + C c * w

def bot (w : R[X]) (u : R) := pole u * w


def lifted (r s : R[X]) (u c : R) := pole u*s+C c*r

variable {u c k : R}

omit [IsDomain R] [IsDomain S] in
/-- A two-step polynomial division, recording the identities before
division. The specialization π sends the new pole to zero. -/
theorem divide_pair (hk : q*s-r*p = C k) (π : R →+* S)
    (hu : π u = 0) (hk' : π k ≠ 0) (hq : q.coeff 1 = 0) (hr : r.coeff 1 = 0)
    (c : R) :
    ∃ (l : R) (x y a b : R[X]), l ≠ 0 ∧
      x = C (r.eval u) * q - C (q.eval u) * r ∧
      pole u * y = pole u * (C (r.eval u) * p - C (q.eval u) * s) + C c * x ∧
      pole u * a = C (c*r.eval u) * x + C l * (pole u*r) ∧
      pole u * b = C (c*r.eval u) * y + C l * lifted r s u c := by
  let x := C (r.eval u) * q - C (q.eval u) * r
  have hdiv : pole u ∣ x := dvd_iff_isRoot.mpr (by simp [IsRoot,x,mul_comm])
  obtain ⟨H,hH⟩ := hdiv
  let y := C (r.eval u) * p - C (q.eval u) * s + C c * H
  let l := k - c * H.eval u
  have hl : l ≠ 0 := by
    have h0 := congrArg (fun p : R[X] ↦ π (p.coeff 1)) hH
    simp only [x,pole,sub_mul,coeff_sub,coeff_C_mul,hq,hr,mul_zero,sub_zero,
      coeff_X_mul, map_sub,map_mul,hu,zero_mul,map_zero] at h0
    have ht : π (eval u H) = 0 := by
      rw [← eval_map_apply,hu,← coeff_zero_eq_eval_zero,coeff_map]
      exact h0.symm
    intro he
    apply hk'
    rw [sub_eq_zero.mp he,map_mul,ht,mul_zero]
  have he : y.eval u = -l := by
    have he := congrArg (eval u) hk
    simp only [eval_sub,eval_mul,eval_C] at he
    simp only [y,l,eval_add,eval_mul,eval_sub,eval_C]
    linear_combination -he
  have hy : pole u ∣ C (c*r.eval u)*y + C l * lifted r s u c := by
    apply dvd_iff_isRoot.mpr
    simp [IsRoot,lifted,pole,he]
    ring
  obtain ⟨b,hb⟩ := hy
  refine ⟨l,x,y,C (c*r.eval u)*H+C l*r,b,hl,rfl,?_,?_,hb.symm⟩
  · rw [hH]; unfold y; ring
  · rw [hH]; ring

omit [IsDomain R] in
theorem lifted_rem (v w r s : R[X]) (u c : R) :
    remn (top v w u c) (bot w u) (pole u*r) (lifted r s u c) =
      pole u * (pole u * remn v w r s) := by
  unfold remn top bot lifted
  ring

structure Step (q p r s : R[X]) (u c : R) where
  l : R
  x : R[X]
  y : R[X]
  a : R[X]
  b : R[X]
  hl : l ≠ 0
  hx : x = C (r.eval u)*q - C (q.eval u)*r
  hy : pole u*y = pole u*(C (r.eval u)*p-C (q.eval u)*s) + C c*x
  ha : pole u*a = C (c*r.eval u)*x + C l*(pole u*r)
  hb : pole u*b = C (c*r.eval u)*y + C l*lifted r s u c

variable (f : Step q p r s u c)

omit [IsDomain R] in
theorem Step.rem_x (v w : R[X]) :
    remn (top v w u c) (bot w u) f.x f.y =
      pole u * (C (r.eval u)*remn v w q p - C (q.eval u)*remn v w r s) := by
  unfold remn top bot
  rw [mul_right_comm (pole u) w, f.hy, f.hx]
  ring

omit [IsDomain R] in
theorem Step.rem_a (v w : R[X]) :
    pole u * remn (top v w u c) (bot w u) f.a f.b =
      C (c*r.eval u)*remn (top v w u c) (bot w u) f.x f.y +
        C f.l*(pole u*(pole u*remn v w r s)) := by
  rw [← lifted_rem v w r s u c]
  unfold remn
  linear_combination (top v w u c) * f.ha - (bot w u) * f.hb

omit [IsDomain R] in
theorem Step.det_x (hd : q*s-r*p = C k) :
    f.x * lifted r s u c - (pole u*r)*f.y = pole u * C (r.eval u*k) := by
  rw [mul_right_comm (pole u) r, f.hy, f.hx, map_mul, ← hd]
  unfold lifted
  ring

theorem Step.det_a (hd : q*s-r*p = C k) :
    f.a * lifted r s u c - (pole u*r)*f.b = C (c * r.eval u * (r.eval u*k)) := by
  apply mul_left_cancel₀ (pole_ne u)
  rw [map_mul (C (R := R)) (c*r.eval u), mul_left_comm (pole u) (C _), ← f.det_x hd]
  linear_combination lifted r s u c * f.ha - (pole u*r) * f.hb

theorem Step.det_xa (hd : q*s-r*p = C k) :
    f.x * f.b - f.a*f.y = C (f.l * (r.eval u*k)) := by
  apply mul_left_cancel₀ (pole_ne u)
  rw [map_mul (C (R := R)) f.l, mul_left_comm (pole u) (C _), ← f.det_x hd]
  linear_combination f.x * f.hb - f.y * f.ha

end FloorAdelic.Approx
