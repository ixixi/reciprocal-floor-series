module

public import FloorAdelic.Spectrum

/-! Sharpness of the lower endpoint. One may delete length-k blocks
at an arbitrary infinite subset of the powers of two. -/

@[expose] public section
noncomputable section
namespace FloorAdelic
open ReciprocalFloorSeries Filter Finset
open scoped ENNReal Classical

variable {a : ℕ → ℚ} {k : ℕ}

theorem thin_infinite (h : ThinZeros a k) : ∃ᶠ n in atTop, a n ≠ 0 := by
  by_contra hf
  rw [not_frequently] at hf
  obtain ⟨N,hN⟩ := eventually_atTop.mp hf
  obtain ⟨n,hn,hb⟩ := ((eventually_ge_atTop N).and (h (k+1))).exists
  rw [filter_true_of_mem (fun i hi ↦ not_not.mp (hN i (hn.trans (mem_Ico.mp hi).1))),
    Nat.card_Ico] at hb
  omega

private theorem marker_unique {n L b c : ℕ} (hn : L + 2*k ≤ n)
    (hb : 2^b ≤ n+L) (hb' : n < 2^b + k)
    (hc : 2^c ≤ n+L) (hc' : n < 2^c + k) : b = c := by
  rcases lt_trichotomy b c with h|h|h
  · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ c from h)
    rw [pow_succ] at h'
    omega
  · exact h
  · have h' := Nat.pow_le_pow_right (by decide : 0 < 2) (show c+1 ≤ b from h)
    rw [pow_succ] at h'
    omega

theorem thin_of_dyadic (hs : ∀ j, a j = 0 → ∃ t : ℕ, 2^t ≤ j+1 ∧ j+1 < 2^t + k) :
    ThinZeros a k := by
  intro L
  filter_upwards [eventually_ge_atTop (L+2*k)] with n hn
  let S := (Ico n (n+L)).filter fun j ↦ a j = 0
  change S.card ≤ k
  by_cases h : S.Nonempty
  · obtain ⟨i,hi⟩ := h
    obtain ⟨hi,hz⟩ := mem_filter.mp hi
    obtain ⟨hil,hir⟩ := mem_Ico.mp hi
    obtain ⟨t,hl,hr⟩ := hs i hz
    have hsub : S ⊆ Ico (2^t-1) (2^t-1+k) := by
      intro j hj
      obtain ⟨hj,hj'⟩ := mem_filter.mp hj
      obtain ⟨hjl,hjr⟩ := mem_Ico.mp hj
      obtain ⟨u,hu,hu'⟩ := hs j hj'
      have he : t = u := marker_unique hn (by omega) (by omega) (by omega) (by omega)
      subst u
      rw [mem_Ico]
      omega
    exact (card_le_card hsub).trans (by simp)
  · rw [not_nonempty_iff_eq_empty.mp h]; simp

/-- Select deletions by a set of times T. The first stage has index one. -/
def deletions (T : Set ℕ) (k n : ℕ) : ℚ :=
  if ∃ t ∈ T, 2^t ≤ n+1 ∧ n+1 < 2^t+k then 0 else 1

theorem deletion_exponent {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1)
    {T : Set ℕ} (hT : T.Infinite) (k : ℕ) :
    exponent (series x (deletions T k)) = ENNReal.ofReal (2*3^k) := by
  have ht : ThinZeros (deletions T k) k := by
    apply thin_of_dyadic
    intro j hj
    unfold deletions at hj
    split at hj
    · rename_i h
      obtain ⟨t,_,hh⟩ := h
      exact ⟨t,hh⟩
    · contradiction
  have h0 : ¬ Covered (deletions T k) k := by
    intro h
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    obtain ⟨t,ht,hgt⟩ := hT.exists_gt N
    have hpow := Nat.lt_two_pow_self (n := t)
    obtain ⟨j,hl,hr,hne⟩ := hN (2^t-1) (by omega)
    apply hne
    exact ite_eq_left (show ∃ u ∈ T, 2^u ≤ j+1 ∧ j+1 < 2^u+k from ⟨t,ht,by omega,by omega⟩)
  have hf : (Set.range (deletions T k)).Finite := by
    apply (Set.finite_singleton (1:ℚ)).insert 0 |>.subset
    rintro _ ⟨n,rfl⟩
    unfold deletions
    split <;> simp
  have hi := thin_infinite ht
  rw [exponent_eq hx hb hf hi, ← growth_eq_subsequence hi]
  exact growth_sparse_blocks hi h0 ht

/-- The lower endpoint only needs a bound on omissions in each fixed window. -/
theorem thin_exponent {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) (hf : (Set.range a).Finite)
    (ht : ThinZeros a k) (h0 : ¬Covered a k) :
    exponent (series x a) = ENNReal.ofReal (2*3^k) := by
  have hi := thin_infinite ht
  rw [exponent_eq hx hb hf hi, ← growth_eq_subsequence hi]
  exact growth_sparse_blocks hi h0 ht

end FloorAdelic
