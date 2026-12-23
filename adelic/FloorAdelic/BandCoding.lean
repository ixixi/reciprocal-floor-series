module

public import FloorAdelic.BandCover

/-! Coding a band by sequences of gaps. A long initial run of maximal gaps
and periodic separators force the starting point to be an orbit minimum. -/

@[expose] public section
noncomputable section
namespace FloorAdelic.Bands
open Function Real
open scoped Classical

variable {k b : ℕ}

abbrev Code (k : ℕ) := ℕ → Fin (k+1)

structure Tracks (w : Code k) (X : ℕ → ℝ) : Prop where
  mem : ∀ j, X j ∈ cantorSet
  next : ∀ j, X j = branch (w j) (X (j+1))

theorem Tracks.range {w : Code k} {X : ℕ → ℝ} (h : Tracks w X) (i : ℕ) :
    X i ∈ Set.Icc (0:ℝ) 1 := cantorSet_subset_unitInterval (h.mem i)

theorem branch_succ (a : ℕ) (y : ℝ) : branch (a+1) y = branch a y / 3 := by
  rw [branch,branch,pow_succ _ (a+1),div_div]

theorem branch_mem (a : ℕ) {y : ℝ} (hy : y ∈ cantorSet) : branch a y ∈ cantorSet := by
  induction a with
  | zero =>
    rw [cantorSet_eq_union_halves]
    exact Or.inr ⟨_,hy,by simp [branch]⟩
  | succ a ih =>
    rw [branch_succ,cantorSet_eq_union_halves]
    exact Or.inl ⟨_,ih,rfl⟩

private def approximate (w : Code k) (n : ℕ) : Set (ℕ → ℝ) :=
  {X | (∀ j, X j ∈ cantorSet) ∧ ∀ j < n, X j = branch (w j) (X (j+1))}

private theorem approximations (w : Code k) (n : ℕ) : (approximate w n).Nonempty := by
  induction n generalizing w with
  | zero => exact ⟨fun _ => 0,fun _ => zero_mem_cantorSet,by simp⟩
  | succ n ih =>
    obtain ⟨X,hX,h⟩ := ih (fun j => w (j+1))
    let Y : ℕ → ℝ
      | 0 => branch (w 0) (X 0)
      | j+1 => X j
    refine ⟨Y,?_,?_⟩
    · intro j
      cases j with
      | zero => exact branch_mem _ (hX 0)
      | succ j => exact hX j
    · intro j hj
      cases j with
      | zero => rfl
      | succ j => exact h j (by omega)

theorem tracks_exists (w : Code k) : ∃ X, Tracks w X := by
  have hc : IsCompact (approximate w 0) := by
    simpa [approximate] using
      (isCompact_pi_infinite (X := fun _ : ℕ => ℝ) (fun _ => isCompact_cantorSet))
  have hcl (n : ℕ) : IsClosed (approximate w n) := by
    have he : approximate w n = approximate w 0 ∩
        ⋂ j, ⋂ (_ : j < n), {X : ℕ → ℝ | X j = branch (w j) (X (j+1))} := by
      ext X; simp [approximate]
    rw [he]
    exact hc.isClosed.inter (isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply j) (by unfold branch; fun_prop))
  obtain ⟨X,hX⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (approximate w) (fun _ _ h => ⟨h.1,fun j hj => h.2 j (by omega)⟩)
    (approximations w) hc hcl
  have h := Set.mem_iInter.mp hX
  exact ⟨X,(h 0).1,fun j => (h (j+1)).2 j (by omega)⟩

theorem branch_shift (a : ℕ) {y : ℝ} (hy : y ∈ cantorSet) :
    shift3^[a+1] (branch a y) = y ∧
    ∀ i < a+1, branch a y ≤ shift3^[i] (branch a y) := by
  induction a with
  | zero =>
    constructor
    · simpa [branch] using shift3_two hy
    · intro i hi; rw [show i = 0 by omega]; exact le_rfl
  | succ a ih =>
    rw [branch_succ]
    have hm := branch_mem a hy
    constructor
    · rw [iterate_succ_apply,shift3_zero hm,ih.1]
    · intro i hi
      cases i with
      | zero => exact le_rfl
      | succ i =>
        rw [iterate_succ_apply,shift3_zero hm]
        exact le_trans (by linarith [(cantorSet_subset_unitInterval hm).1]) (ih.2 i (by omega))

theorem Tracks.minimal {w : Code k} {X : ℕ → ℝ} (h : Tracks w X)
    (hw : (w 0).val = k) (hmin : ∀ j, X 0 ≤ X j) : X 0 ∈ shiftBand k := by
  have he := h.next 0
  rw [hw,branch] at he
  have hp : 0 < X 0 := by rw [he]; have := (h.range 1).1; positivity
  refine ⟨⟨hp,h.mem 0,?_⟩,?_,?_⟩
  · suffices ∀ n j : ℕ, X 0 ≤ shift3^[n] (X j) from fun n => this n 0
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro j
      have ht := branch_shift (w j) (h.mem (j+1))
      by_cases hn : n < (w j).val+1
      · refine (hmin j).trans ?_
        rw [h.next j]
        exact ht.2 _ hn
      · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp hn)
        rw [Nat.add_comm,iterate_add_apply,h.next j,ht.1]
        exact ih m (by omega) _
  · rw [div_le_iff₀ (sub_pos.mpr (one_lt_pow₀ (by norm_num) (by omega)))]
    rw [eq_div_iff (by positivity)] at he
    linarith [hmin 1]
  · rw [le_div_iff₀ (by positivity)]
    rw [eq_div_iff (by positivity),pow_succ] at he
    linarith [(h.range 1).2]

theorem branch_sep {a b : ℕ} (hab : a < b) {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1)
    (hy : y ∈ Set.Icc (0:ℝ) 1) :
    branch b y + ((3:ℝ)^(b+1))⁻¹ ≤ branch a x := by
  have hs : (3:ℝ)^(a+1) * 3 ≤ 3^(b+1) := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [branch,branch,← one_div,← add_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [show 0 < (3:ℝ)^(a+1) by positivity, mul_nonneg hx.1 (show 0 ≤ (3:ℝ)^(b+1) by positivity),
    mul_le_mul_of_nonneg_right hy.2 (show 0 ≤ (3:ℝ)^(a+1) by positivity)]

def wrap (b : ℕ) (u : Code k) (n : ℕ) : Fin (k+1) :=
  if n < b+1 then Fin.last k else if (b+1) ∣ n then 0
    else u (n - n/(b+1) - (b+1))

theorem marker (b : ℕ) (u : Code k) (n : ℕ) (hn : 0 < n) (hd : (b+1) ∣ n) :
    wrap b u n = 0 := by simp [wrap, (Nat.le_of_dvd hn hd).not_gt,hd]

theorem Tracks.in_band (hk : 0 < k) {u : Code k} {X : ℕ → ℝ} (h : Tracks (wrap b u) X) :
    X 0 ∈ shiftBand k := by
  apply h.minimal (by simp [wrap])
  intro j
  by_cases hj : j = 0
  · simp [hj]
  let n := ((j-1)/(b+1)+1)*(b+1)
  have h₀ := Nat.mod_add_div (j-1) (b+1)
  have h₁ := Nat.mod_lt (j-1) (by omega : 0 < b+1)
  have hn : j ≤ n := by unfold n; nlinarith [Nat.sub_add_cancel (by omega : 1 ≤ j)]
  have hn' : n ≤ j+b := by
    unfold n; rw [Nat.add_mul,one_mul]; have := Nat.div_mul_le_self (j-1) (b+1); omega
  have hs (i : ℕ) (hi : i ≤ b) (hlt : X (j+i) < X i) :
      (wrap b u (j+i)).val = k ∧ X (j+i+1) < X (i+1) := by
    rw [h.next (j+i), h.next i,show wrap b u i = Fin.last k by simp [wrap,hi], Fin.val_last] at hlt
    by_cases he : (wrap b u (j+i)).val = k
    · rw [he,branch,branch,div_lt_div_iff_of_pos_right (by positivity)] at hlt
      exact ⟨he,by linarith⟩
    · have ht := branch_sep (show (wrap b u (j+i)).val < k by have := (wrap b u (j+i)).isLt; omega)
        (h.range (j+i+1)) (h.range (i+1))
      linarith [show 0 < ((3:ℝ)^(k+1))⁻¹ by positivity]
  by_contra! hh
  have aux (i : ℕ) (hi : i ≤ b) : X (j+i) < X i := by
    induction i with
    | zero => exact hh
    | succ i ih => exact (hs i (by omega) (ih (by omega))).2
  have ht := (hs (n-j) (by omega) (aux _ (by omega))).1
  rw [Nat.add_sub_of_le hn,marker _ _ n (by omega) (dvd_mul_left _ _),Fin.val_zero] at ht
  omega

def pos (b i : ℕ) := b+2+i+i/b

theorem free (hb : 0 < b) (u : Code k) (i : ℕ) :
    wrap b u (pos b i) = u i := by
  have h1 := Nat.div_mul_le_self i b
  have h2 := Nat.mod_add_div i b
  have h3 := Nat.mod_lt i hb
  have lo : (i/b+1)*(b+1) < pos b i := by unfold pos; nlinarith
  have hi : pos b i < (i/b+1+1)*(b+1) := by unfold pos; nlinarith
  have he := Nat.div_eq_of_lt_le lo.le hi
  have hnd : ¬ (b+1) ∣ pos b i := by
    intro hh
    have hv := Nat.div_mul_cancel hh
    rw [he] at hv
    exact lo.ne hv
  rw [wrap, ite_eq_right (show ¬pos b i < b+1 by unfold pos; generalize i/b = m; omega), ite_eq_right hnd, he]
  rw [show pos b i - (i/b+1) - (b+1) = i by unfold pos; generalize i/b = m; omega]

def digits (u : Code k) (n : ℕ) := ∑ i ∈ Finset.range n, ((u i).val+1)

theorem digits_ge (u : Code k) (n : ℕ) : n ≤ digits u n := by
  unfold digits
  simpa using Finset.sum_le_sum (s := Finset.range n)
    (f := fun _ => 1) (g := fun i => (u i).val+1) (fun i _ => Nat.succ_pos _)

theorem branch_dist (a : ℕ) (x y : ℝ) :
    (3:ℝ)^(a+1) * dist (branch a x) (branch a y) = dist x y := by
  rw [Real.dist_eq,Real.dist_eq,branch,branch,← sub_div,add_sub_add_left_eq_sub,abs_div,
    abs_of_pos (show (0:ℝ) < 3^(a+1) by positivity),mul_div_cancel₀ _ (by positivity)]

variable {u v : Code k} {X Y : ℕ → ℝ}

theorem advance (hx : Tracks (wrap b u) X) (hy : Tracks (wrap b v) Y)
    {i j a c : ℕ} (hi : wrap b u i = wrap b v i) (ha : (wrap b u i).val = a)
    (he : (3:ℝ)^c * dist (X 0) (Y 0) = dist (X i) (Y i)) (hj : j = i+1) :
    (3:ℝ)^(c+(a+1)) * dist (X 0) (Y 0) = dist (X j) (Y j) := by
  rw [hj,pow_add,mul_comm _ ((3:ℝ)^(a+1)),mul_assoc,he,hx.next i,hy.next i,← hi,ha,
    branch_dist]

theorem prefix_dist (hx : Tracks (wrap b u) X) (hy : Tracks (wrap b v) Y)
    (i : ℕ) (hi : i ≤ b+1) :
    (3:ℝ)^(i*(k+1)) * dist (X 0) (Y 0) = dist (X i) (Y i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul]
    have hi' : i < b+1 := by omega
    exact advance hx hy (by simp [wrap,hi']) (by simp [wrap,hi']) (ih (by omega)) rfl

def base (k b : ℕ) := (b+1)*(k+1)+1

theorem shared (hb : 0 < b) (hx : Tracks (wrap b u) X) (hy : Tracks (wrap b v) Y)
    (n : ℕ) (h : ∀ i < n, u i = v i) :
    (3:ℝ)^(base k b + digits u n + n/b) * dist (X 0) (Y 0) =
      dist (X (pos b n)) (Y (pos b n)) := by
  have hmark (i : ℕ) (h₁ : 0 < i) (h₂ : b+1 ∣ i) (c : ℕ)
      (he : (3:ℝ)^c * dist (X 0) (Y 0) = dist (X i) (Y i)) :
      (3:ℝ)^(c+1) * dist (X 0) (Y 0) = dist (X (i+1)) (Y (i+1)) :=
    advance hx hy ((marker _ _ _ h₁ h₂).trans (marker _ _ _ h₁ h₂).symm)
      (a := 0) (by rw [marker _ _ _ h₁ h₂]; rfl) he rfl
  induction n with
  | zero =>
    simp only [pos,digits,Finset.range_zero,Finset.sum_empty,Nat.zero_div,Nat.add_zero]
    exact hmark _ (by omega) dvd_rfl _ (prefix_dist hx hy (b+1) le_rfl)
  | succ n ih =>
    have he := advance hx hy (i := pos b n)
      (by rw [free hb,free hb,h n (by omega)]) (congrArg Fin.val (free hb u n))
      (ih (fun i hi => h i (by omega))) rfl
    rw [show digits u (n+1) = digits u n + ((u n).val+1) by
      simp [digits,Finset.sum_range_succ]]
    by_cases hd : b ∣ n+1
    · rw [Nat.succ_div_of_dvd hd]
      have hv := Nat.div_mul_cancel hd
      rw [Nat.succ_div_of_dvd hd] at hv
      have hm : b+1 ∣ pos b n + 1 := by
        refine ⟨n/b+2,?_⟩
        unfold pos
        nlinarith
      rw [show pos b (n+1) = pos b n + 1 + 1 by unfold pos; rw [Nat.succ_div_of_dvd hd]; omega]
      convert hmark _ (by positivity) hm _ he using 3
      omega
    · rw [Nat.succ_div_of_not_dvd hd,
        show pos b (n+1) = pos b n + 1 by unfold pos; rw [Nat.succ_div_of_not_dvd hd]; omega]
      convert he using 3
      omega

theorem Tracks.separated (hb : 0 < b) (hx : Tracks (wrap b u) X) (hy : Tracks (wrap b v) Y)
    (n : ℕ) (h : ∀ i < n, u i = v i) (hne : u n ≠ v n) :
    ((3:ℝ)^(base k b + digits u n + n/b + (k+1)))⁻¹ ≤ dist (X 0) (Y 0) := by
  have hsep (a d : Fin (k+1)) (ha : a < d) {x y : ℝ}
      (h₁ : x ∈ Set.Icc (0:ℝ) 1) (h₂ : y ∈ Set.Icc (0:ℝ) 1) :
      ((3:ℝ)^(k+1))⁻¹ ≤ dist (branch a x) (branch d y) := by
    have hl := branch_sep (show a.val < d.val from ha) h₁ h₂
    have hr : ((3:ℝ)^(k+1))⁻¹ ≤ ((3:ℝ)^(d.val+1))⁻¹ :=
      inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
    rw [Real.dist_eq]
    exact le_trans (by linarith) (le_abs_self _)
  rw [pow_add,mul_comm,mul_inv,← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_comm,
    shared hb hx hy n h, hx.next (pos b n), hy.next (pos b n), free hb,free hb]
  rcases lt_or_gt_of_ne hne with hl|hl
  · exact hsep _ _ hl (hx.range _) (hy.range _)
  · rw [dist_comm]
    exact hsep _ _ hl (hy.range _) (hx.range _)

end FloorAdelic.Bands
