module

public import FloorAdelic.Descent

/-! Extract independent columns with a common denominator and compare
their numbers across two cuts. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Projection
open FloorRigidity FloorRigidity.Relation MvPolynomial Finset Filter
open scoped Classical

variable {A : Base} {J R s t r : ℕ} {T S : Set ℕ}
attribute [local instance] cubicWeights

def Expansion (A : Base) (T : Set ℕ) (H : Form J) (M : Fin t → Fin r → Form J)
    (u : ℕ → Fin t → ℤ) (z : ℕ → Fin r → ℤ) :=
  ∀ m ∈ T, atPower A H m ≠ 0 ∧ ∀ a, atPower A H m * u m a = value A (M a) z m

theorem Expansion.represents {u : ℕ → Fin t → ℤ} {z : ℕ → Fin r → ℤ}
    {H : Form J} {M : Fin t → Fin r → Form J} (h : Expansion A T H M u z) :
    Represents A T M u z :=
  fun m hm ↦ ⟨_, h m hm⟩

theorem compress (A : Base) (J : ℕ) (ht : T.Infinite) (u : ℕ → Fin t → ℤ) :
    ∃ (S : Set ℕ) (r : ℕ) (e : Fin r → Fin t)
        (H : Form J) (M : Fin t → Fin r → Form J),
      S ⊆ T ∧ S.Infinite ∧ r ≤ t ∧ IndependentOn A J S (fun m ↦ u m ∘ e) ∧
      Expansion A S H M u (fun m ↦ u m ∘ e) := by
  induction t with
  | zero =>
    exact ⟨T,0,id,1,0,Set.Subset.rfl,ht,le_rfl,
      fun _ hn ↦ (hn (Subsingleton.elim _ _)).elim,
      fun m _ ↦ ⟨by simp [atPower],fun i ↦ Fin.elim0 i⟩⟩
  | succ t ih =>
    obtain ⟨U,r,e,H,M,hu,hi,hr,he,hM⟩ := ih (fun m i ↦ u m i.succ)
    let f := fun i ↦ (e i).succ
    let b : Fin (r+1) → Fin (t+1) := Fin.cons 0 f
    let w := fun m ↦ u m ∘ b
    by_cases hind : IndependentOn A J U w
    · refine ⟨U,r+1,b,H,Fin.cons (Fin.cons H 0) (fun j ↦ Fin.cons 0 (M j)),
        hu,hi,Nat.succ_le_succ hr,hind,fun m hm ↦ ⟨(hM m hm).1,?_⟩⟩
      intro j
      cases j using Fin.cases with
      | zero => simp [value,weighted,atPower,b,Fin.sum_univ_succ,mul_comm]
      | succ j =>
        simpa [value,weighted,b,f,Fin.sum_univ_succ] using (hM m hm).2 j
    have hind' : IndependentOn A J U (fun m i ↦ w m i.succ) := by
      simpa only [w,b,Function.comp_def,Fin.cons_succ,f] using he
    obtain ⟨S,g,hs,ht',_,_,hg,h0⟩ := exists_primitive_generator
      (fun _ h ↦ atPower_ne _ h) hind' hind
    refine ⟨S,r,f,H * g 0,Fin.cons (fun i ↦ -(H * g i.succ)) (fun j i ↦ g 0 * M j i),
      hs.trans hu,ht',hr.trans (Nat.le_succ _),he.mono hs,fun m hm ↦ ?_⟩
    obtain ⟨hn,hm'⟩ := hM m (hs hm)
    refine ⟨by rw [atPower,map_mul]; exact mul_ne_zero hn (h0 m hm),?_⟩
    intro j
    simp only [atPower,map_mul]
    cases j using Fin.cases with
    | zero =>
      have he := hg.1 m hm
      simp only [weighted,w,Function.comp_apply,b,Fin.cons_zero,Fin.cons_succ,
        Fin.sum_univ_succ] at he
      simp only [Fin.cons_zero,value,weighted,Function.comp_apply,map_neg,map_mul,mul_neg,
        sum_neg_distrib]
      rw [mul_assoc, mul_comm _ (u m 0 : ℚ), eq_neg_of_add_eq_zero_left he]
      simp only [mul_neg, mul_sum]
      congr 1
      exact sum_congr rfl fun _ _ ↦ by ring
    | succ j =>
      have h := hm' j
      unfold atPower at h
      rw [mul_comm (evalZ _ H), mul_assoc,h]
      simp only [value,weighted,mul_sum,Fin.cons_succ,map_mul,Function.comp_apply,f]
      exact sum_congr rfl fun _ _ ↦ by ring

variable {u : ℕ → Fin t → ℤ} {z : ℕ → Fin r → ℤ} {M : Fin t → Fin r → Form J}

theorem Represents.mono (h : Represents A T M u z) (hs : S ⊆ T) : Represents A S M u z :=
  fun m hm ↦ h m (hs hm)

theorem Represents.rows (h : Represents A T M u z) (e : Fin s → Fin t) :
    Represents A T (M ∘ e) (fun m ↦ u m ∘ e) z := by
  intro m hm
  obtain ⟨q,hq,he⟩ := h m hm
  exact ⟨q,hq,fun i ↦ he (e i)⟩

theorem Represents.compose {v : ℕ → Fin s → ℤ} {N : Fin r → Fin s → Form J}
    (h : Represents A T M u z) (hv : Represents A T N z v) :
    Represents A T (fun a i ↦ ∑ j, N j i * M a j) u v := by
  intro m hm
  obtain ⟨q,hq,he⟩ := h m hm
  obtain ⟨d,hd,hf⟩ := hv m hm
  refine ⟨d*q,mul_ne_zero hd hq,fun a ↦ ?_⟩
  rw [mul_assoc,he]
  exact recombine (M a) N _ _ _ _ hf

/-- Minimality can be imposed on actual subtuples. It forces every
representation of that length to use independent generators. -/
def Minimal (A : Base) (J r : ℕ) (T : Set ℕ) (u : ℕ → Fin t → ℤ) :=
  ∀ (S : Set ℕ), S ⊆ T → S.Infinite →
    ∀ (s : ℕ) (e : Fin s → Fin t) (H : Form J) (N : Fin t → Fin s → Form J),
      IndependentOn A J S (fun m ↦ u m ∘ e) →
      Expansion A S H N u (fun m ↦ u m ∘ e) → r ≤ s

theorem Minimal.bound (h : Minimal A J s T u) (ht : T.Infinite)
    (hr : Represents A T M u z) : s ≤ r := by
  obtain ⟨S,l,e,H,N,hs,hi,_,hind,he⟩ := compress A J ht u
  exact (h S hs hi l e H N hind he).trans (le_of_not_gt
    (fun hlt ↦ ((hr.mono hs).rows e).dependent hi hlt hind))

theorem Minimal.independent (h : Minimal A J r T u)
    (hr : Represents A T M u z) : IndependentOn A J T z := by
  intro g hg
  by_contra hinf
  let S := {m ∈ T | weighted g (z m) (original J (A.X m)) = 0}
  have hi : S.Infinite := hinf
  obtain ⟨U,l,e,H,N,hs,hu,hle,hind,he⟩ := compress A J hi z
  have hsub : U ⊆ T := fun _ hm ↦ (hs hm).1
  have hu' : Minimal A J r U u :=
    fun V hv ↦ h V (hv.trans hsub)
  have eq := le_antisymm hle (hu'.bound hu ((hr.mono hsub).compose he.represents))
  subst l
  have hinj : Function.Injective e := by
    intro i j hij
    by_contra hn
    let f (k) : Form J := (if k = i then 1 else 0) - if k = j then 1 else 0
    have hf : f ≠ 0 := fun h ↦ by simpa [f,hn] using congrFun h i
    apply hu
    refine (hind f hf).subset fun m hm ↦ ⟨hm,?_⟩
    simp [weighted,f,mul_sub,sum_sub_distrib,hij]
  let b := Equiv.ofBijective e (Finite.injective_iff_bijective.mp hinj)
  have hg' : g ∘ e ≠ 0 := fun h ↦ hg (funext fun i ↦ by
    obtain ⟨j,rfl⟩ := b.surjective i; exact congrFun h j)
  apply hu
  refine (hind _ hg').subset fun m hm ↦ ⟨hm,?_⟩
  exact (Equiv.sum_comp b (fun j ↦ (z m j : ℚ) * evalZ (original J (A.X m)) (g j))).trans
    (hs hm).2

end FloorAdelic.Projection
