module

public import FloorAdelic.Approximation

/-! Three transitions for a signed ternary index. Cubing triples both
the degree and the accuracy. A new simple pole accounts for the last
digit. The construction at the middle digit cancels one leading error. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Approx

open Polynomial

variable {R : Type} [CommRing R] [IsDomain R]
  {p q r s v w : R[X]} {n h : ℕ} {k u c : R}

variable (f : Step q p r s u c)

omit [IsDomain R] in
theorem Step.low_x (hq : Low q 0 h) (hr : Low r 0 h) : Low f.x 0 h := by
  rw [f.hx]
  exact (hq.const _).sub (hr.const _)

theorem Step.low_a (hq : Low q 0 h) (hr : Low r 1 h) : Low f.a 1 h := by
  have ht : Low (pole u*f.a) 0 h := by
    rw [f.ha]
    exact ((f.low_x hq (hr.weaken (by omega))).const _).add
      (((hr.pole_mul _).const _).weaken (by omega))
  exact ht.cancel

theorem Step.rem_low_x (hq : Low (remn v w q p) h n) (hr : Low (remn v w r s) h n) :
    Low (remn (top v w u c) (bot w u) f.x f.y) h (n+1) := by
  rw [f.rem_x]
  exact ((hq.const _).sub (hr.const _)).pole_mul _

theorem Step.rem_low_a (hq : Low (remn v w q p) (h+3) n)
    (hr : Low (remn v w r s) h n) :
    Low (remn (top v w u c) (bot w u) f.a f.b) h (n+1) := by
  have he : Low (pole u * remn (top v w u c) (bot w u) f.a f.b) h (n+2) := by
    rw [f.rem_a]
    exact (((f.rem_low_x (hq.weaken (by omega)) hr).const _).weaken (by omega)).add
      (((hr.pole_mul _).pole_mul _).const _)
  exact he.cancel.weaken (by omega)

/-- A positive digit. The retained row is the more accurate of the two. -/
def Step.plus (hd : q*s-r*p = C k) (hk : k ≠ 0) (hc : c ≠ 0) (hn : eval u r ≠ 0)
    (hq : Low q 3 h) (hr : Low r 0 h)
    (he : Low (remn v w q p) h n) (he' : Low (remn v w r s) (h+3) n) :
    Frame (top v w u c) (bot w u) (n+1) (h+1) where
  q := pole u*r
  p := lifted r s u c
  r := f.a
  s := f.b
  k := -(c * r.eval u * (r.eval u*k))
  hk := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hc hn) (mul_ne_zero hn hk))
  det := by rw [map_neg, ← f.det_a hd]; ring
  first := hr.pole_mul _
  second := by
    have ht : Low (pole u*f.a) 0 (h+1) := by
      rw [f.ha]
      exact (((f.low_x (hq.weaken (by omega)) hr).const _).weaken (by omega)).add
        ((hr.pole_mul _).const _)
    exact ht.cancel
  err₀ := by
    rw [lifted_rem]
    exact ((he'.pole_mul _).pole_mul _).weaken (by omega)
  err₁ := by
    have ht : Low (pole u * remn (top v w u c) (bot w u) f.a f.b) h (n+1) := by
      rw [f.rem_a]
      exact ((f.rem_low_x he (he'.weaken (by omega))).const _).add
        ((((he'.pole_mul _).pole_mul _).const _).weaken (by omega))
    exact ht.cancel

/-- A negative digit. Here the retained row has lower degree. -/
def Step.minus (hd : q*s-r*p = C k) (hk : k ≠ 0) (hc : c ≠ 0) (hn : eval u r ≠ 0)
    (hh : 0 < h) (hq : Low q 0 h) (hr : Low r 3 h)
    (he : Low (remn v w q p) (h+3) n) (he' : Low (remn v w r s) h n) :
    Frame (top v w u c) (bot w u) (n+1) (h-1) where
  q := f.a
  p := f.b
  r := pole u*r
  s := lifted r s u c
  k := c * r.eval u * (r.eval u*k)
  hk := mul_ne_zero (mul_ne_zero hc hn) (mul_ne_zero hn hk)
  det := f.det_a hd
  first := (f.low_a hq (hr.weaken (by omega))).weaken (by omega)
  second := (hr.pole_mul _).weaken (by omega)
  err₀ := (f.rem_low_a he he').weaken (by omega)
  err₁ := by
    rw [lifted_rem]
    exact ((he'.pole_mul _).pole_mul _).weaken (by omega)

omit [IsDomain R] in
theorem Step.middle_error (v w : R[X]) :
    pole u * remn (top v w u c) (bot w u)
        (C f.l * f.x + C (q.eval u)*f.a) (C f.l * f.y + C (q.eval u)*f.b) =
      C (f.l*r.eval u) * (pole u*(pole u*remn v w q p)) +
      C (q.eval u*(c*r.eval u)) * remn (top v w u c) (bot w u) f.x f.y := by
  rw [map_mul,map_mul (C (R := R)) (q.eval u)]
  have h1 := f.rem_x v w
  have h2 := f.rem_a v w
  unfold remn at *
  linear_combination (C f.l * pole u) * h1 + C (q.eval u) * h2

/-- A zero digit, also valid when the coefficient of the new pole is zero. -/
def Step.middle (hd : q*s-r*p = C k) (hk : k ≠ 0) (hn : eval u r ≠ 0)
    (hq : Low q 0 h) (hr : Low r 3 h)
    (he : Low (remn v w q p) (h+3) n) (he' : Low (remn v w r s) h n) :
    Frame (top v w u c) (bot w u) (n+1) h where
  q := C f.l * f.x + C (q.eval u)*f.a
  p := C f.l * f.y + C (q.eval u)*f.b
  r := f.a
  s := f.b
  k := f.l * (f.l * (r.eval u*k))
  hk := mul_ne_zero f.hl (mul_ne_zero f.hl (mul_ne_zero hn hk))
  det := by rw [map_mul (C (R := R)) f.l, ← f.det_xa hd]; ring
  first := ((f.low_x hq (hr.weaken (by omega))).const _).add
    (((f.low_a hq (hr.weaken (by omega))).const _).weaken (by omega))
  second := f.low_a hq (hr.weaken (by omega))
  err₀ := by
    apply Low.cancel (u := u)
    rw [f.middle_error]
    exact ((((he.pole_mul _).pole_mul _).const _).weaken (by omega)).add
      ((f.rem_low_x (he.weaken (by omega)) he').const _)
  err₁ := f.rem_low_a he he'


variable {S : Type} [CommRing S] [IsDomain S]

structure Extension (R S : Type) [CommRing R] [CommRing S] where
  e : R →+* S
  π : S →+* R
  u : S
  retract : ∀ z, π (e z) = z
  at_zero : π u = 0
  fresh : ∀ p : R[X], p ≠ 0 → eval u (cube e p) ≠ 0

variable (E : Extension R S)

omit [IsDomain R] [IsDomain S] in
theorem Extension.inj : Function.Injective E.e :=
  Function.LeftInverse.injective E.retract

omit [IsDomain R] [IsDomain S] in
theorem Extension.step (hd : q*s-r*p = C k) (hk : k ≠ 0) (c : S) :
    Nonempty (Step (cube E.e q) (cube E.e p) (cube E.e r) (cube E.e s) E.u c) := by
  have h := congrArg (cube E.e) hd
  rw [map_sub,map_mul,map_mul,cube_C] at h
  obtain ⟨l,x,y,a,b,hl,hx,hy,ha,hb⟩ :=
    divide_pair h E.π E.at_zero (by rwa [E.retract]) (cube_coeff_one _ _) (cube_coeff_one _ _) c
  exact ⟨⟨l,x,y,a,b,hl,hx,hy,ha,hb⟩⟩

def Advance (h j : ℕ) (c : S) :=
  j = 3*h ∨ (c ≠ 0 ∧ (j = 3*h+1 ∨ j+1 = 3*h))

theorem advance (g : Frame v w n h) (hw : w ≠ 0) (hd : w.natDegree = n) (hv : Low v 1 n)
    {j : ℕ} {c : S} (hj : Advance h j c) :
    Nonempty (Frame (top (cube E.e v) (cube E.e w) E.u c)
      (bot (cube E.e w) E.u) (3*n+1) j) := by
  have hq : Low (cube E.e g.q) 0 (3*h) := g.first.cube_bound E.e
  have hr : Low (cube E.e g.r) 3 (3*h) := g.second.cube_bound E.e
  have ht := g.err₀.cube_bound E.e
  have hb := g.err₁.cube_bound E.e
  rw [cube_rem,mul_add,mul_one] at ht
  rw [cube_rem] at hb
  have he := congrArg (cube E.e) g.det
  rw [map_sub,map_mul,map_mul,cube_C] at he
  have hk := (map_ne_zero_iff E.e E.inj).mpr g.hk
  have hplus (hc : c ≠ 0) : Nonempty (Frame (top (cube E.e v) (cube E.e w) E.u c)
      (bot (cube E.e w) E.u) (3*n+1) (3*h+1)) := by
    have hg : g.r*g.p-g.q*g.s = C (-g.k) := by rw [map_neg, ← g.det]; ring
    obtain ⟨f⟩ := E.step hg (neg_ne_zero.mpr g.hk) c
    have he' := congrArg (cube E.e) hg
    rw [map_sub,map_mul,map_mul,cube_C] at he'
    exact ⟨f.plus he' ((map_ne_zero_iff E.e E.inj).mpr (neg_ne_zero.mpr g.hk)) hc
      (E.fresh g.q (g.exact_degree hw hd).1) hr hq hb ht⟩
  by_cases hh : h = 0
  · subst h
    rcases hj with h0 | ⟨hc,hpos|hneg⟩
    · subst j
      have hw' : Low w 0 n := fun _ ↦ by omega
      exact ⟨start (((hv.cube_bound E.e).pole_mul _).weaken (by omega) |>.add
        (((hw'.cube_bound E.e).const _).weaken (by omega)))
        ((hw'.cube_bound E.e).pole_mul _)⟩
    · subst j; exact hplus hc
    · omega
  obtain ⟨f⟩ := E.step g.det g.hk c
  have hn := E.fresh _ (g.second_ne hw hd (Nat.pos_of_ne_zero hh))
  rcases hj with h0 | ⟨hc,hpos|hneg⟩
  · subst j
    exact ⟨f.middle he hk hn hq hr ht hb⟩
  · subst j; exact hplus hc
  · rw [show j = 3*h-1 by omega]
    exact ⟨f.minus he hk hc hn (by omega) hq hr ht hb⟩

end FloorAdelic.Approx
