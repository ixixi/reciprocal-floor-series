module

public import FloorAdelic.WindowTest

/-! Pigeonholing a finite block of letters and selecting a basis at
a cut where the number of generators is minimal. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Projection MvPolynomial Finset FloorRigidity Filter Real
open scoped Classical
attribute [local instance] cubicWeights

variable {r D t s J k L B R : ℕ} {e : Fin t ≃ Word r D} {A : Base}
  {T S : Set ℕ} {C : Set (Fin r → ℤ)}
  {P : ℕ → ℕ → (Fin t → ℤ) → Prop} {u w : ℕ → Fin t → ℤ}
  {v : ℕ → ℕ → Option (Fin r) → ℤ} {c : ℕ → Fin r → ℤ}

def Path (A : Base) (C : Set (Fin r → ℤ)) (m L : ℕ) (x : ℕ → Option (Fin r) → ℤ)
    (b : ℕ → Fin r → ℤ) := ∀ k < L, b k ∈ C ∧ denom A k m ≠ 0 ∧
    ∀ i, x (k+1) i = denom A k m * x k i + entry.pointInt (b k) i * x k none

theorem select_path (ht : T.Infinite) (hC : C.Finite)
    {Q : ℕ → (ℕ → Option (Fin r) → ℤ) → Prop}
    (h : ∀ m ∈ T, ∃ x b, Path A C m L x b ∧ Q m x) :
    ∃ S : Set ℕ, S ⊆ T ∧ S.Infinite ∧ ∃ v c, Chain A S L c v ∧
      ∀ m ∈ S, Q m (fun k ↦ v k m) := by
  choose! x b hp hx using h
  let := hC.fintype
  have he : ∃ a : Fin L → C, {m ∈ T | ∀ k : Fin L, b m k = (a k).val}.Infinite := by
    by_contra! hn
    have ht' : ∀ᶠ m in atTop, ∀ a : Fin L → C, ¬(m ∈ T ∧ ∀ k : Fin L, b m k = (a k).val) :=
      eventually_all.mpr fun a ↦ not_frequently.mp
        (fun h ↦ (Nat.frequently_atTop_iff_infinite.mp h) (hn a))
    obtain ⟨m,hm,hb⟩ := ((Nat.frequently_atTop_iff_infinite.mpr ht).and_eventually ht').exists
    exact hb (fun k ↦ ⟨b m k,(hp m hm k k.isLt).1⟩) ⟨hm,fun _ ↦ rfl⟩
  obtain ⟨a,ha⟩ := he
  refine ⟨_,fun _ h ↦ h.1,ha,fun k m ↦ x m k,
    fun k ↦ if hk : k < L then (a ⟨k,hk⟩).val else 0,?_,fun m h ↦ hx m h.1⟩
  intro k hk m hm
  simp only [dite_eq_left hk,← hm.2 ⟨k,hk⟩]
  exact (hp m hm.1 k hk).2

def Occurs (P : ℕ → ℕ → (Fin t → ℤ) → Prop) (B : ℕ) (T : Set ℕ) (u : ℕ → Fin t → ℤ) :=
  ∀ m ∈ T, P B m (u m)

theorem Occurs.mono (h : Occurs P B T u) (hs : S ⊆ T) : Occurs P B S u :=
  fun _ hm ↦ h _ (hs hm)

def RankAt (A : Base) (J : ℕ) (P : ℕ → ℕ → (Fin t → ℤ) → Prop) (s : ℕ) :=
  ∃ (B : ℕ) (T : Set ℕ) (u : ℕ → Fin t → ℤ) (b : Fin s → Fin t)
    (H : Form (J+B)) (M : Fin t → Fin s → Form (J+B)),
    T.Infinite ∧ Occurs P B T u ∧ s ≤ t ∧
    IndependentOn A (J+B) T (fun m ↦ u m ∘ b) ∧
    Expansion A T H M u (fun m ↦ u m ∘ b)

theorem choose_cut (A : Base) (J : ℕ) (ht : T.Infinite) (h : Occurs P 0 T u) :
    ∃ (B s : ℕ) (S : Set ℕ) (w : ℕ → Fin t → ℤ) (b : Fin s → Fin t)
      (H : Form (J+B)) (M : Fin t → Fin s → Form (J+B)),
      S.Infinite ∧ Occurs P B S w ∧ s ≤ t ∧
      IndependentOn A (J+B) S (fun m ↦ w m ∘ b) ∧
      Expansion A S H M w (fun m ↦ w m ∘ b) ∧
      ∀ (k : ℕ) (U : Set ℕ) (y : ℕ → Fin t → ℤ), Occurs P k U y →
        Minimal A (J+k) s U y := by
  have hr : ∃ s, RankAt A J P s := by
    obtain ⟨S,s,b,H,M,hs,hi,hle,hz,he⟩ := compress A (J+0) ht u
    exact ⟨s,0,S,u,b,H,M,hi,h.mono hs,hle,hz,he⟩
  obtain ⟨B,U,w,b,H,M,hi,hp,hle,hz,he⟩ := Nat.find_spec hr
  refine ⟨B,Nat.find hr,U,w,b,H,M,hi,hp,hle,hz,he,?_⟩
  intro k V y hv S hs hsi l f D N hn he
  rcases le_total (Nat.find hr) l with hl|hl
  · exact hl
  exact Nat.find_min' hr ⟨k,S,y,f,D,N,hsi,hv.mono hs,hl.trans hle,hn,he⟩

def Earlier (A : Base) (e : Fin t ≃ Word r D) (C : Set (Fin r → ℤ))
    (P : ℕ → ℕ → (Fin t → ℤ) → Prop) :=
  ∀ B R, ∀ᶠ m in atTop, ∀ y, P B m y →
    ∃ n x b, m = move R n ∧ Path A C n R x b ∧
      state e (x R) = y ∧ P (B+R) n (state e (x 0))

def Later (A : Base) (e : Fin t ≃ Word r D) (C : Set (Fin r → ℤ))
    (P : ℕ → ℕ → (Fin t → ℤ) → Prop) :=
  ∀ B m y, P B m y → ∃ x b, Path A C m B x b ∧
    state e (x 0) = y ∧ P 0 (move B m) (state e (x B))

theorem past_block (ht : T.Infinite) (hC : C.Finite) (hp : Occurs P B T u)
    (h : Earlier A e C P) (R : ℕ) :
    ∃ S v c, S.Infinite ∧ move R '' S ⊆ T ∧ Chain A S R c v ∧
      (∀ m ∈ S, stage e v R m = u (move R m)) ∧ Occurs P (B+R) S (stage e v 0) := by
  let Q := fun n (x : ℕ → Option (Fin r) → ℤ) ↦
    state e (x R) = u (move R n) ∧ P (B+R) n (state e (x 0))
  let U := {n | move R n ∈ T ∧ ∃ x b, Path A C n R x b ∧ Q n x}
  have hi : U.Infinite := by
    intro hf
    have ha : ∀ᶠ m in atTop, m ∉ move R '' U := not_frequently.mp
      (fun h ↦ (Nat.frequently_atTop_iff_infinite.mp h) (hf.image _))
    obtain ⟨m,hm,he,hn⟩ := ((Nat.frequently_atTop_iff_infinite.mpr ht).and_eventually
      ((h B R).and ha)).exists
    obtain ⟨n,x,b,rfl,hx,hs,hp⟩ := he _ (hp m hm)
    exact hn ⟨n,⟨hm,x,b,hx,hs,hp⟩,rfl⟩
  obtain ⟨S,hs,hi,v,c,hc,hx⟩ := select_path (Q := Q) hi hC (fun _ h ↦ h.2)
  refine ⟨S,v,c,hi,?_,hc,fun m hm ↦ (hx m hm).1,fun m hm ↦ (hx m hm).2⟩
  rintro _ ⟨m,hm,rfl⟩
  exact (hs hm).1

theorem future_block (ht : T.Infinite) (hC : C.Finite) (hp : Occurs P B T u)
    (h : Later A e C P) :
    ∃ S v c w, S ⊆ T ∧ S.Infinite ∧ Chain A S B c v ∧
      (∀ m ∈ S, stage e v 0 m = u m) ∧ (∀ m ∈ S, stage e v B m = w (move B m)) ∧
      Occurs P 0 (move B '' S) w := by
  let Q := fun m (x : ℕ → Option (Fin r) → ℤ) ↦
    state e (x 0) = u m ∧ P 0 (move B m) (state e (x B))
  obtain ⟨S,hs,hi,v,c,hc,hx⟩ := select_path (Q := Q) (L := B) (A := A)
    ht hC (fun m hm ↦ h _ _ _ (hp m hm))
  let w := stage e v B ∘ Function.invFun (move B)
  have he (m) : stage e v B m = w (move B m) := by simp [w,Function.leftInverse_invFun (move_inj B) m]
  refine ⟨S,v,c,w,hs,hi,hc,fun m hm ↦ (hx m hm).1,fun m _ ↦ he m,?_⟩
  rintro _ ⟨m,hm,rfl⟩
  rw [← he]
  exact (hx m hm).2

end FloorAdelic.Homogeneous
