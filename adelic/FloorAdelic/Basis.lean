module

public import FloorAdelic.Selection

/-! At the initial cut, the same selected subtuple is a rational basis
and is independent over the later power and floor variables. -/

@[expose] public section
noncomputable section

namespace FloorAdelic.Homogeneous
open Projection MvPolynomial Finset FloorRigidity Filter Real
open scoped Classical
attribute [local instance] cubicWeights

variable {r D t s J k L B R : ℕ} {e : Fin t ≃ Word r D} {A : Base}
  {T S : Set ℕ} {C : Set (Fin r → ℤ)} {b : ℝ}
  {P : ℕ → ℕ → (Fin t → ℤ) → Prop} {u w : ℕ → Fin t → ℤ}
  {v : ℕ → ℕ → Option (Fin r) → ℤ} {c : ℕ → Fin r → ℤ}

def Bounded (A : Base) (P : ℕ → ℕ → (Fin t → ℤ) → Prop) (b : ℝ) :=
  ∀ B T u, Occurs P B T u → Height A T u b

theorem fixed_at_cut (ht : T.Infinite) (hC : C.Finite) (hp : Occurs P B T u)
    (hb : Bounded A P b) (hr : Gap A (s+1) b R)
    (h : Earlier A e C P) {f : Fin s → Fin t}
    {H : Form (J+B)} {M : Fin t → Fin s → Form (J+B)}
    (he : Expansion A T H M u (fun m ↦ u m ∘ f))
    (hmin : ∀ k U y, Occurs P k U y → Minimal A (J+k) s U y) :
    ∃ U ⊆ T, U.Infinite ∧ Fixed U u (fun m ↦ u m ∘ f) := by
  obtain ⟨S,v,c,hi,hs,hc,hv,hu⟩ := past_block ht hC hp h R
  let W := fun a j ↦ liftWindow (J+B) R (M a j)
  let z := fun m ↦ u (move R m) ∘ f
  have hW : Represents A S W (u ∘ move R) z := by
    intro m hm
    obtain ⟨hn,hh⟩ := he _ (hs ⟨m,hm,rfl⟩)
    exact ⟨_,hn,fun a ↦ (hh a).trans (lift_value A R _ _ m).symm⟩
  have hv' : Represents A S W (stage e v R) z := by
    intro m hm
    obtain ⟨q,hn,hh⟩ := hW m hm
    exact ⟨q,hn,by rw [hv m hm]; exact hh⟩
  have hl : R ≤ J+B+R+1 := by omega
  have hre := rev_represents hc hl hv'
  have hm := hmin _ _ _ hu
  rw [← Nat.add_assoc] at hm
  have hz := hm.independent hre
  have hstep : Steps R (rev e R c W) :=
    rev_steps e c hl (fun i h a j ↦ lift_clear (M a j) R (some i) ⟨i,rfl,h⟩)
  have hlast : Represents A S (rev e R c W R) (u ∘ move R) z := by
    rw [rev_end]
    exact hW
  have hmul : ∀ a j, Multiple R (rev e R c W R a j) := by
    rw [rev_end]
    exact fun a j ↦ multiple_lift (M a j) R
  obtain ⟨q,N,hn,hh⟩ := fixed_after_gap (v := u ∘ move R) (e := f)
    hi hr (hb _ _ _ hu) hz hre hlast hstep hmul
  refine ⟨_,hs,hi.image (move_inj R).injOn,q,N,hn,?_⟩
  rintro _ ⟨m,hm,rfl⟩
  exact hh m hm

theorem basis_at_test (J : ℕ) (ht : T.Infinite) (hC : C.Finite) (hp : Occurs P 0 T u)
    (hb : Bounded A P b) (hn : 0 ≤ b) (h : Earlier A e C P) (hl : Later A e C P) :
    ∃ (S : Set ℕ) (w : ℕ → Fin t → ℤ) (s : ℕ) (f : Fin s → Fin t),
      S.Infinite ∧ Occurs P 0 S w ∧ s ≤ t ∧
      IndependentOn A J S (fun m ↦ w m ∘ f) ∧ Fixed S w (fun m ↦ w m ∘ f) := by
  obtain ⟨B,s,V,y,f,H,M,hi,hy,_,hz,he,hmin⟩ := choose_cut A J ht hp
  obtain ⟨R,hr⟩ := gap_exists A (s+1) hn
  obtain ⟨U,hu,hui,hfix⟩ := fixed_at_cut hi hC hy hb hr h he hmin
  obtain ⟨S,v,c,w,hs,hsi,hc,hv,hw,hp⟩ := future_block hui hC (hy.mono hu) hl
  obtain ⟨d,N,_,hN⟩ := hfix.represents A (J+B)
  let z := fun m ↦ y m ∘ f
  let W := fun a j ↦ (MvPolynomial.C (N a j) : Form (J+B))
  have h0 : Represents A S W (stage e v 0) z := by
    intro m hm
    obtain ⟨q,hn,hh⟩ := hN.represents m (hs hm)
    exact ⟨q,hn,by rw [hv m hm]; exact hh⟩
  have h1 := fwd_represents hc (show B ≤ J+B+1 by omega) h0
  have h2 : Represents A S (fwd e c W B) (w ∘ move B) z := by
    intro m hm
    obtain ⟨q,hn,hh⟩ := h1 m hm
    rw [hw m hm] at hh
    exact ⟨q,hn,hh⟩
  obtain ⟨Q,l,g,hq,hqi,hl',hind,hf⟩ := forward_basis (J := J) (R := B) hsi
    (hz.mono (hs.trans hu)) h2 (fwd_past e c N)
  exact ⟨Q,w,l,g,hqi,hp.mono hq,hl',hind,hf⟩

theorem exclude_paths (ht : T.Infinite) (hC : C.Finite) (hp : Occurs P 0 T u)
    (hb : Bounded A P b) (hn : 0 ≤ b) (h : Earlier A e C P) (hl : Later A e C P)
    (a : Fin t → ℤ) (hL : (t:ℝ)*b < 3^L - 1)
    (hne : ∀ m y, P 0 m y → ∑ i, a i * y i ≠ 0)
    {K : ℝ} (hend : ∀ m y, P 0 m y →
      ∃ x d, Path A C m L x d ∧ state e (x 0) = y ∧
        |((∑ i, a i * state e (x L) i : ℤ) : ℝ)| ≤
          K * exp (((cost D L:ℝ) + b - 3^L) * rate A * m)) : False := by
  obtain ⟨S,w,s,f,hi,hw,hle,hz,hf⟩ := basis_at_test L ht hC hp hb hn h hl
  let Q := fun m (x : ℕ → Option (Fin r) → ℤ) ↦ state e (x 0) = w m ∧
    |((∑ i, a i * state e (x L) i : ℤ) : ℝ)| ≤
      K * exp (((cost D L:ℝ) + b - 3^L) * rate A * m)
  obtain ⟨U,hs,hui,v,c,hc,hx⟩ := select_path (Q := Q) (A := A) (L := L)
    hi hC (fun m hm ↦ hend _ _ (hw m hm))
  have h0 (m) (hm : m ∈ U) : stage e v 0 m = w m := (hx m hm).1
  have he : Fixed U (stage e v 0) (fun m ↦ w m ∘ f) := by
    obtain ⟨d,N,hd,hN⟩ := hf
    exact ⟨d,N,hd,fun m hm ↦ by rw [h0 m hm]; exact hN m (hs hm)⟩
  have hh : Height A U (fun m ↦ w m ∘ f) b :=
    fun ε hε ↦ (hb _ _ _ hw ε hε).mono fun m hh hm i ↦ hh (hs hm) (f i)
  have hv (m) (hm : m ∈ U) : ∑ i, a i * stage e v 0 m i ≠ 0 := by
    rw [h0 m hm]
    exact hne _ _ (hw m (hs hm))
  have hk := window_test hc (Nat.le_succ L) hui (hz.mono hs) he hh a hv
    (K := K) (fun m hm ↦ (hx m hm).2)
  exact hL.not_ge (hk.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hn))

end FloorAdelic.Homogeneous
