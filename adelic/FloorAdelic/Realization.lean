module

public import FloorAdelic.Orbit

/-! Realization by binary supports. From square k² to the next square
place k+1 ones followed by a reversed prefix of length k. -/

@[expose] public section
noncomputable section
namespace FloorAdelic
open ReciprocalFloorSeries Filter Function
open scoped Topology ENNReal Classical

variable {t : ℝ} {a : ℕ → ℚ} {k n : ℕ}

def cut (k : ℕ) := k^2 + (k+1)

theorem cut_add (k : ℕ) : cut k + k = (k+1)^2 := by unfold cut; ring

theorem block_sqrt (h : k^2 ≤ n) (h' : n < (k+1)^2) : n.sqrt = k :=
  le_antisymm (Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr h')) (Nat.le_sqrt'.mpr h)

/-- A zero digit in the reversed prefix requests an omission. -/
def omitAt (t : ℝ) (n : ℕ) : Prop :=
  cut n.sqrt ≤ n ∧ shift3^[(n.sqrt+1)^2 - (n+1)] t ≤ 1/3

theorem keep_front (t : ℝ) (h : k^2 ≤ n) (h' : n < cut k) : ¬omitAt t n := by
  have hs := block_sqrt h (h'.trans_le (by rw [← cut_add]; omega))
  simp [omitAt,hs,h'.not_ge]

theorem keep_square (t : ℝ) (k : ℕ) : ¬omitAt t (k^2) :=
  keep_front t le_rfl (by unfold cut; omega)

theorem omit_back (t : ℝ) {i : ℕ} (h : i < k) :
    omitAt t (cut k + i) ↔ shift3^[k-(i+1)] t ≤ 1/3 := by
  have hs := block_sqrt (k := k) (n := cut k+i) (by unfold cut; omega)
    (by rw [← cut_add]; omega)
  rw [omitAt,hs,← cut_add,show cut k+k-(cut k+i+1) = k-(i+1) by omega]
  simp

def Follows (a : ℕ → ℚ) (t : ℝ) : Prop := ∀ n, a n = 0 → omitAt t n

theorem Follows.square (h : Follows a t) (k : ℕ) : a (k^2) ≠ 0 :=
  fun hz ↦ keep_square t k (h _ hz)

theorem Follows.infinite (h : Follows a t) : ∃ᶠ n in atTop, a n ≠ 0 := by
  rw [frequently_atTop]
  intro N
  exact ⟨N^2,by nlinarith,h.square N⟩

private theorem past_front (h : Follows a t) (i : ℕ) (hi : i ≤ k+1) :
    past a (k^2) ≤ past a (k^2+i) ∧ 1 - (3^i:ℝ)⁻¹ ≤ past a (k^2+i) := by
  induction i with
  | zero => simpa using (cantorSet_subset_unitInterval (past_mem a (k^2))).1
  | succ i ih =>
    have hn : a (k^2+i) ≠ 0 :=
      fun hz ↦ keep_front t (Nat.le_add_right _ _) (by unfold cut; omega) (h _ hz)
    rw [← Nat.add_assoc,past_succ,ite_eq_right hn,pow_succ (3:ℝ) i,mul_inv]
    obtain ⟨hl,hr⟩ := ih (by omega)
    have h1 := (cantorSet_subset_unitInterval (past_mem a (k^2+i))).2
    constructor <;> linarith

private theorem digit_equation {x : ℝ} (hx : x ∈ cantorSet) :
    ((if x ≤ 1/3 then (0:ℝ) else 2) + shift3 x)/3 = x := by
  rw [cantorSet_eq_union_halves] at hx
  rcases hx with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
  · rw [ite_eq_left (by linarith [(cantorSet_subset_unitInterval hz).2]),shift3_zero hz]
    ring
  · rw [ite_eq_right (by linarith [(cantorSet_subset_unitInterval hz).1]),shift3_two hz]

private theorem past_back (ht : t ∈ cantorSet) (h : Follows a t)
    (i : ℕ) (hi : i ≤ k) :
    shift3^[k-i] t - (3^k:ℝ)⁻¹ ≤ past a (cut k+i) ∧
    ((∀ j < i, omitAt t (cut k+j) → a (cut k+j) = 0) →
      past a (cut k+i) ≤ shift3^[k-i] t + (3^i:ℝ)⁻¹) := by
  induction i with
  | zero =>
    rw [Nat.sub_zero,Nat.add_zero,pow_zero,inv_one]
    have h1 := (cantorSet_subset_unitInterval (shift3_mem ht k))
    constructor
    · have hb := (past_front (k := k) h (k+1) le_rfl).2
      have hinv := one_div_le_one_div_of_le (by positivity : (0:ℝ) < 3^k)
        (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) (Nat.le_succ k))
      rw [one_div,one_div] at hinv
      change (3 ^ (k+1):ℝ)⁻¹ ≤ (3 ^ k:ℝ)⁻¹ at hinv
      unfold cut
      linarith [h1.2]
    · intro _
      linarith [h1.1,(cantorSet_subset_unitInterval (past_mem a (cut k))).2]
  | succ i ih =>
    obtain ⟨hl,hu⟩ := ih (by omega)
    let x := shift3^[k-(i+1)] t
    have hd := digit_equation (show x ∈ cantorSet from shift3_mem ht _)
    have he : shift3^[k-i] t = shift3 x := by
      rw [show k-i = k-(i+1)+1 by omega,iterate_succ_apply']
    rw [he] at hl hu
    rw [← Nat.add_assoc,past_succ,pow_succ (3:ℝ) i,mul_inv]
    have ho : omitAt t (cut k+i) ↔ x ≤ 1/3 := omit_back t hi
    constructor
    · have hb : (if x ≤ 1/3 then (0:ℝ) else 2) ≤ (if a (cut k+i) = 0 then 0 else 2) := by
        split_ifs with hx hz hz
        · exact le_rfl
        · norm_num
        · exact (hx (ho.mp (h _ hz))).elim
        · exact le_rfl
      change x - _ ≤ _
      linarith only [hb,hd,hl,show (0:ℝ) ≤ (3^k:ℝ)⁻¹ by positivity]
    · intro hh
      have hb : a (cut k+i) = 0 ↔ x ≤ 1/3 := ⟨fun hz ↦ ho.mp (h _ hz),
        fun hx ↦ hh i (by omega) (ho.mpr hx)⟩
      simp only [hb]
      change _ ≤ x + _
      linarith only [hu (fun j hj ↦ hh j (by omega)),hd]


theorem Follows.growth_eq (h : Follows a t) (ht0 : 0 < t) (ht : t ∈ cantorSet)
    (hm : ∀ i : ℕ, t ≤ shift3^[i] t)
    (he : ∃ᶠ k in atTop, ∀ j < k, omitAt t (cut k+j) → a (cut k+j) = 0) :
    growth a = ENNReal.ofReal (2/t) := by
  have hzero : Tendsto (fun i : ℕ ↦ (3^i:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  choose b hb hb' using frequently_atTop.mp he
  have hbtop : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
  have hf : Tendsto (fun i ↦ (b i+1)^2) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ by nlinarith : ∀ i, b i ≤ (b i+1)^2) hbtop
  apply growth_of_past ht0 _ _ hf (fun i ↦ h.square _)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) (hzero.comp hbtop)
    obtain ⟨hl,hr⟩ := past_back (k := b i) ht h _ le_rfl
    specialize hr (hb' i)
    rw [Nat.sub_self,iterate_zero_apply,cut_add] at hl hr
    simp only [comp_apply,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  · intro c hc
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hzero.eventually (gt_mem_nhds (sub_pos.mpr hc)))
    filter_upwards [eventually_ge_atTop ((N+1)^2)] with n hn
    let k := n.sqrt
    have hk : N+1 ≤ k := Nat.le_sqrt'.mpr hn
    have h1 : k^2 ≤ n := Nat.sqrt_le' n
    have h2 : n < cut k + k := (cut_add k).symm ▸ Nat.lt_succ_sqrt' n
    by_cases hc' : cut k ≤ n
    · obtain ⟨i,heq⟩ := Nat.exists_eq_add_of_le hc'
      rw [heq]
      have hb0 : (3^k:ℝ)⁻¹ < t-c := hN k (by omega)
      have hh := (past_back (k := k) ht h i (by omega)).1
      exact le_trans (by linarith [hm (k-i)]) hh
    · obtain ⟨i,heq⟩ := Nat.exists_eq_add_of_le h1
      have hi : i ≤ k+1 := by unfold cut at hc'; omega
      rw [heq]
      apply le_trans _ (past_front h i hi).1
      obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ k by omega)
      have hb0 : (3^j:ℝ)⁻¹ < t-c := hN j (by omega)
      have hh := (past_back (k := j) ht h j le_rfl).1
      rw [Nat.sub_self,iterate_zero_apply,cut_add,← hj] at hh
      linarith

/-- A binary alphabet realizes every permitted exponent. -/
def template (t : ℝ) (n : ℕ) : ℚ := if omitAt t n then 0 else 1

theorem template_follows (t : ℝ) : Follows (template t) t := by
  intro n hn
  simpa [template] using hn

theorem template_exponent {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1)
    (ht0 : 0 < t) (ht : t ∈ cantorSet) (hm : ∀ k : ℕ, t ≤ shift3^[k] t) :
    exponent (series x (template t)) = ENNReal.ofReal (2/t) := by
  have hf : (Set.range (template t)).Finite := by
    apply (Set.finite_singleton (1:ℚ)).insert 0 |>.subset
    rintro _ ⟨n,rfl⟩
    unfold template
    split <;> simp
  have h := template_follows t
  rw [exponent_eq hx hb hf h.infinite,← growth_eq_subsequence h.infinite]
  exact h.growth_eq ht0 ht hm (Eventually.of_forall fun _ _ _ h ↦ by simp [template,h]).frequently

/-- Exact characterization of the finite exponent spectrum. -/
theorem spectrum_iff {x : ℚ} (hx : 1 < x) (hb : x.den ≠ 1) (ht0 : 0 < t) :
    (∃ a : ℕ → ℚ, (Set.range a).Finite ∧ (∃ᶠ n in atTop, a n ≠ 0) ∧
      exponent (series x a) = ENNReal.ofReal (2/t)) ↔
    t ∈ cantorSet ∧ ∀ k : ℕ, t ≤ shift3^[k] t := by
  constructor
  · rintro ⟨a,hf,ha,hg⟩
    rw [exponent_eq hx hb hf ha,← growth_eq_subsequence ha] at hg
    exact orbit_necessary ha ht0 hg
  · rintro ⟨ht,hm⟩
    refine ⟨template t,?_,(template_follows t).infinite,template_exponent hx hb ht0 ht hm⟩
    apply (Set.finite_singleton (1:ℚ)).insert 0 |>.subset
    rintro _ ⟨n,rfl⟩
    unfold template
    split <;> simp

end FloorAdelic
