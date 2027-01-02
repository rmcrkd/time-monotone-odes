/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.RandomArrivals.GridLines

/-!
# The order in which the field takes two values along a solution

Follow `f` along a solution, from a value between `c` and `b`. Does it come to `b` before `c`, or to
`c` before `b`? For the field of the motivating example, with any continuous path `w`, the values on
the lower and the upper polygons of `GridLines.lean` bound the answer. There is no probability here;
for a Brownian path, `Odds.lean` finds the probabilities.

## Main definitions

* `ComesToBefore f τ ξ b c`: along some solution from `(τ, ξ)`, `f` comes to `b` and not to `c`
  before.

## Main statements

* `eventually_exists_le_gridValue`: if `f` comes to `b` before `c < b`, then the values on the lower
  lines come to `b / q` or above before they fall to `c`, on every fine grid.
* `eventually_exists_gridValue_le`: if `f` comes to `c` before `b > c`, then the values on the upper
  lines come to `q c` or below before they rise to `b`, on every fine grid.
* `comesToBefore_or_gridIncrement_le`: one of the two happens, unless `σ w` rises by at most a fixed
  amount over each unit of level.

## References

* `maths/appendices/f-random-arrivals.md`, the remark on the odds
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ b c : ℝ}

/-- Along some solution from `(τ, ξ)`, the field comes to the value `b`, and not to `c` before. -/
def ComesToBefore (f : ℝ → ℝ → ℝ) (τ ξ b c : ℝ) : Prop :=
  ∃ T φ, IsSolution f τ ξ T φ ∧ ∃ t ∈ Ico τ T, f t (φ t) = b ∧ ∀ s ∈ Icc τ t, f s (φ s) ≠ c

/-- For `ComesToBefore`, a solution need only be defined up to the time when `f` is `b`. -/
theorem comesToBefore_of_hasDerivWithinAt (hf : Continuous (Function.uncurry f)) {t : ℝ}
    (ht : τ ≤ t) {φ : ℝ → ℝ} (hφ₀ : φ τ = ξ)
    (hφ : ∀ s ∈ Icc τ t, HasDerivWithinAt φ (f s (φ s)) (Icc τ t) s) (hb : f t (φ t) = b)
    (hc : ∀ s ∈ Icc τ t, f s (φ s) ≠ c) : ComesToBefore f τ ξ b c := by
  obtain ⟨r, hr, u, hut, hu⟩ := exists_solution_near hf t (φ t)
  have hsub : Icc t (t + r) ⊆ Icc (t - r) (t + r) := Icc_subset_Icc_left (by linarith)
  obtain ⟨χ, hχφ, -, hχ⟩ := exists_solution_join (G := f) (b := t + r) ⟨ht, by linarith⟩
    hut.symm hφ fun s hs ↦ (hu s (hsub hs)).mono hsub
  refine ⟨t + r, χ, ⟨(hχφ ⟨le_rfl, ht⟩).trans hφ₀, fun s hs ↦
    (hχ s (Ico_subset_Icc_self hs)).mono Ico_subset_Icc_self⟩, t, ⟨ht, by linarith⟩, ?_,
    fun s hs ↦ ?_⟩
  · rw [hχφ ⟨ht, le_rfl⟩, hb]
  · rw [hχφ hs]
    exact hc s hs

/-- If `f` starts between `c` and `b`, and comes to `b` before `c`, then it stays between them up to
the first time when it is `b`. -/
theorem ComesToBefore.exists_mem (hf : Continuous (Function.uncurry f))
    (h : ComesToBefore f τ ξ b c) (hτ : f τ ξ ∈ uIoo c b) :
    ∃ T φ, IsSolution f τ ξ T φ ∧ ∃ t ∈ Ico τ T, f t (φ t) = b ∧
      ∀ s ∈ Ico τ t, f s (φ s) ∈ uIoo c b := by
  obtain ⟨T, φ, hφ, t, ht, hb, hc⟩ := h
  have hsubT : Icc τ t ⊆ Ico τ T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hφc : ContinuousOn φ (Icc τ t) := fun s hs ↦
    (hφ.deriv s (hsubT hs)).continuousWithinAt.mono hsubT
  have hcont : ContinuousOn (fun s ↦ f s (φ s)) (Icc τ t) :=
    hf.comp_continuousOn (continuousOn_id.prodMk hφc)
  have hstart : f τ (φ τ) ∈ uIoo c b := by rwa [hφ.init]
  -- the first time when `f` is `b`
  have hclosed : IsCompact (Icc τ t ∩ (fun s ↦ f s (φ s)) ⁻¹' {b}) :=
    isCompact_Icc.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed isClosed_Icc
      isClosed_singleton) inter_subset_left
  obtain ⟨u, ⟨hu, hub⟩, hmin⟩ := hclosed.exists_isLeast ⟨t, ⟨ht.1, le_rfl⟩, hb⟩
  refine ⟨T, φ, hφ, u, ⟨hu.1, hu.2.trans_lt ht.2⟩, hub, fun s hs ↦ ?_⟩
  by_contra hcon
  have hsub : uIcc τ s ⊆ Icc τ t := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc_right (hs.2.le.trans hu.2)
  -- otherwise it is `b` or `c` at some time up to `s`
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ uIcc τ s, f r (φ r) = b ∨ f r (φ r) = c := by
    have hivt := intermediate_value_uIcc (hcont.mono hsub)
    simp only [uIoo, mem_Ioo, not_and_or, not_lt] at hcon hstart
    rcases le_total c b with hcb | hcb
    · rw [min_eq_left hcb, max_eq_right hcb] at hcon hstart
      rcases hcon with hcon | hcon
      · obtain ⟨r, hr, hr'⟩ := hivt (mem_uIcc.mpr (Or.inr ⟨hcon, hstart.1.le⟩))
        exact ⟨r, hr, Or.inr hr'⟩
      · obtain ⟨r, hr, hr'⟩ := hivt (mem_uIcc.mpr (Or.inl ⟨hstart.2.le, hcon⟩))
        exact ⟨r, hr, Or.inl hr'⟩
    · rw [min_eq_right hcb, max_eq_left hcb] at hcon hstart
      rcases hcon with hcon | hcon
      · obtain ⟨r, hr, hr'⟩ := hivt (mem_uIcc.mpr (Or.inr ⟨hcon, hstart.1.le⟩))
        exact ⟨r, hr, Or.inl hr'⟩
      · obtain ⟨r, hr, hr'⟩ := hivt (mem_uIcc.mpr (Or.inl ⟨hstart.2.le, hcon⟩))
        exact ⟨r, hr, Or.inr hr'⟩
  have hrs : r ≤ s := by
    rw [uIcc_of_le hs.1] at hr
    exact hr.2
  rcases hr' with hr' | hr'
  · exact absurd (hmin ⟨hsub hr, hr'⟩) (not_le.mpr (hrs.trans_lt hs.2))
  · exact hc r (hsub hr) hr'

variable {v κ θ σ : ℝ} {w : ℝ → ℝ} {q x₀ X r₀ t₀ T : ℝ} {φ : ℝ → ℝ}

/-- Each level of `[x₀, x₀ + X]` is between two neighbours of the grid `x₀ + n X / m`. -/
theorem exists_corner_le {m : ℕ} (hm : 0 < m) {y : ℝ} (hy : y ∈ Icc x₀ (x₀ + X)) :
    ∃ n < m, x₀ + n * (X / m) ≤ y ∧ y ≤ x₀ + (n + 1 : ℕ) * (X / m) := by
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hex : ∃ n : ℕ, y ≤ x₀ + (n + 1 : ℕ) * (X / m) :=
    ⟨m - 1, by rw [Nat.sub_add_cancel hm, mul_div_cancel₀ _ hm₀.ne']; exact hy.2⟩
  classical
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · have := Nat.find_min' hex (m := m - 1)
      (by rw [Nat.sub_add_cancel hm, mul_div_cancel₀ _ hm₀.ne']; exact hy.2)
    lia
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
    · rw [h]
      simpa using hy.1
    · have := Nat.find_min hex (m := Nat.find hex - 1) (by lia)
      rw [Nat.sub_add_cancel h] at this
      exact (not_le.mp this).le

/-- Let `f` come to `b` before `c < b` along a solution from `(t₀, x₀)`, at a level up to `x₀ + X`.
Then on every fine grid the values on the lower polygon come to `b / q` or above before they fall to
`c`. -/
theorem eventually_exists_le_gridValue (hw : Continuous w) (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ)
    (hq : 1 < q) (hX : 0 < X) (hc : 0 < c) (h₀ : v + κ * (θ * t₀ - x₀) + σ * w x₀ = r₀)
    (hφ : IsSolution (fun t x ↦ v + κ * (θ * t - x) + σ * w x) t₀ x₀ T φ) {t : ℝ}
    (ht : t ∈ Ico t₀ T) (hb : v + κ * (θ * t - φ t) + σ * w (φ t) = b)
    (hcs : ∀ s ∈ Icc t₀ t, c < v + κ * (θ * s - φ s) + σ * w (φ s)) (hφX : φ t ≤ x₀ + X) :
    ∀ᶠ m : ℕ in atTop, ∃ n ≤ m,
      b / q ≤ gridValue (κ * θ * q) κ (X / m) r₀ (gridIncrement w σ x₀ (X / m)) n ∧
        ∀ i ≤ n, c < gridValue (κ * θ * q) κ (X / m) r₀ (gridIncrement w σ x₀ (X / m)) i := by
  have hκθ := mul_pos hκ hθ
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦ v + κ * (θ * t - x) + σ * w x := ⟨_, rfl⟩
  have hf : TimeMonotone f := hfdef ▸ timeMonotone_pathField hw hκθ
  replace hcs : ∀ s ∈ Icc t₀ t, c < f s (φ s) := hfdef ▸ hcs
  replace hb : f t (φ t) = b := hfdef ▸ hb
  rw [← hfdef] at hφ
  have hsub : Icc t₀ t ⊆ Ico t₀ T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont : ContinuousOn φ (Icc t₀ t) := fun s hs ↦
    (hφ.deriv s (hsub hs)).continuousWithinAt.mono hsub
  have hmono : MonotoneOn φ (Icc t₀ t) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    hcont (fun s hs ↦ (hφ.deriv s (hsub (interior_subset hs))).mono (interior_subset.trans hsub))
    fun s hs ↦ (hc.trans (hcs s (interior_subset hs))).le
  have ht₀ : t₀ ∈ Icc t₀ t := left_mem_Icc.mpr ht.1
  have hφt : x₀ ≤ φ t := hφ.init ▸ hmono ht₀ (right_mem_Icc.mpr ht.1) ht.1
  filter_upwards [eventually_isLine hw hκ hθ hσ (inv_pos.mpr (zero_lt_one.trans hq)) hq hX hc h₀,
    eventually_gt_atTop 0] with m hm hm₀
  have hm₀' : (0 : ℝ) < m := by exact_mod_cast hm₀
  rw [div_inv_eq_mul] at hm
  obtain ⟨R, hR⟩ : ∃ R, R = gridValue (κ * θ * q) κ (X / m) r₀ (gridIncrement w σ x₀ (X / m)) :=
    ⟨_, rfl⟩
  rw [← hR]
  obtain ⟨p, hp⟩ : ∃ p, p = gridCorner q⁻¹ (X / m) t₀ x₀ R := ⟨_, rfl⟩
  have hp₀ : p 0 = (t₀, x₀) := by simp [hp, gridCorner]
  have hp₂ : ∀ i, (p i).2 = x₀ + i * (X / m) := fun i ↦ by rw [hp, gridCorner]
  obtain ⟨n, hnm, hn, hn'⟩ := exists_corner_le hm₀ ⟨hφt, hφX⟩
  -- up to the last corner below the solution, the values on the lines are above `c`
  have hval : ∀ i ≤ n, c < R i := fun i ↦ by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      rcases Nat.eq_zero_or_pos i with rfl | hi₀
      · have : f t₀ x₀ = R 0 := by rw [hfdef, hR, gridValue]; exact h₀
        rw [← this, ← hφ.init]
        exact hcs t₀ ht₀
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
      have hline : ∀ k < j + 1, IsLine f q q⁻¹ (p k) (p (k + 1)) := fun k hk ↦ by
        rw [hp, hfdef]
        exact hm R hR k (by lia) (ih k hk (by lia)).le
      obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc ht.1 hcont (show x₀ + (j + 1 : ℕ) * (X / m) ∈
          Icc (φ t₀) (φ t) by
        rw [hφ.init]
        refine ⟨by linarith [(by positivity : 0 ≤ ((j + 1 : ℕ) : ℝ) * (X / m))], le_trans ?_ hn⟩
        gcongr)
      have h := (lowerPolygon_last (T := T) (φ := φ) hf hq hline (by rw [hp₀]; exact hφ)
        (by rw [hp₀]; exact hsub hs)
        (by rw [hp₀]; exact fun r hr ↦ hc.trans (hcs r ⟨hr.1, hr.2.trans hs.2⟩)) j.lt_succ_self
        (right_mem_Icc.mpr (hline j j.lt_succ_self).lt.le)
        (by rw [hφs, ← hp₂, (hline j j.lt_succ_self).eq])).2
      have hval := field_gridCorner (k := q⁻¹) (X / m) h₀ (j + 1)
      rw [div_inv_eq_mul, ← hR, ← hp] at hval
      calc c < f s (φ s) := hcs s hs
        _ ≤ f (p (j + 1)).1 (φ s) := h
        _ = R (j + 1) := by rw [hφs, hfdef]; exact hval
  have hline : ∀ i ≤ n, IsLine f q q⁻¹ (p i) (p (i + 1)) := fun i hi ↦ by
    rw [hp, hfdef]
    exact hm R hR i (by lia) (hval i hi).le
  -- on the line across the level `φ t`, the field is at least `b` there
  obtain ⟨i, hi, s, hs, hsφ⟩ := exists_lineAt_eq hline (y := φ t)
    (by rw [hp₀, hp₂]; exact ⟨hφt, hn'⟩)
  have h := (lowerPolygon_last (T := T) (φ := φ) hf hq
    (fun k hk ↦ hline k (by lia) : ∀ k < n + 1, _)
    (by rw [hp₀]; exact hφ) (by rw [hp₀]; exact ht)
    (by rw [hp₀]; exact fun r hr ↦ hc.trans (hcs r hr))
    (Nat.lt_succ_of_le hi) hs hsφ.symm).2
  have hmem := ((hline i hi).mem s hs).2
  have hfi : f (p i).1 (p i).2 = R i := by
    have hval := field_gridCorner (k := q⁻¹) (X / m) h₀ i
    rw [div_inv_eq_mul, ← hR, ← hp] at hval
    rw [hp₂, hfdef]
    exact hval
  rw [hsφ, hfi] at hmem
  refine ⟨i, by lia, ?_, fun j hj ↦ hval j (hj.trans hi)⟩
  rw [div_le_iff₀ (by linarith), ← hb]
  linarith

/-- Let `f` come to `c` before `b > c` along a solution from `(t₀, x₀)`, at a level up to `x₀ + X`.
Then on every fine grid the values on the upper polygon come to `q c` or below before they rise to
`b`. -/
theorem eventually_exists_gridValue_le (hw : Continuous w) (hκ : 0 < κ) (hθ : 0 < θ) (hσ : 0 < σ)
    (hq : 1 < q) (hX : 0 < X) (hc : 0 < c) (h₀ : v + κ * (θ * t₀ - x₀) + σ * w x₀ = r₀)
    (hφ : IsSolution (fun t x ↦ v + κ * (θ * t - x) + σ * w x) t₀ x₀ T φ) {t : ℝ}
    (ht : t ∈ Ico t₀ T) (hct : v + κ * (θ * t - φ t) + σ * w (φ t) = c)
    (hs : ∀ s ∈ Icc t₀ t, v + κ * (θ * s - φ s) + σ * w (φ s) ∈ Ico c b) (hφX : φ t ≤ x₀ + X) :
    ∀ᶠ m : ℕ in atTop, ∃ n ≤ m,
      gridValue (κ * θ / q) κ (X / m) r₀ (gridIncrement w σ x₀ (X / m)) n ≤ q * c ∧
        ∀ i ≤ n, gridValue (κ * θ / q) κ (X / m) r₀ (gridIncrement w σ x₀ (X / m)) i < b := by
  have hκθ := mul_pos hκ hθ
  have hq₀ : 0 < q := by linarith
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦ v + κ * (θ * t - x) + σ * w x := ⟨_, rfl⟩
  have hf : TimeMonotone f := hfdef ▸ timeMonotone_pathField hw hκθ
  have hcs : ∀ s ∈ Icc t₀ t, c ≤ f s (φ s) := fun s h ↦ hfdef ▸ (hs s h).1
  have hbs : ∀ s ∈ Icc t₀ t, f s (φ s) < b := fun s h ↦ hfdef ▸ (hs s h).2
  replace hct : f t (φ t) = c := hfdef ▸ hct
  rw [← hfdef] at hφ
  have hsub : Icc t₀ t ⊆ Ico t₀ T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hcont : ContinuousOn φ (Icc t₀ t) := fun s hs ↦
    (hφ.deriv s (hsub hs)).continuousWithinAt.mono hsub
  have hmono : MonotoneOn φ (Icc t₀ t) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    hcont (fun s hs ↦ (hφ.deriv s (hsub (interior_subset hs))).mono (interior_subset.trans hsub))
    fun s hs ↦ hc.le.trans (hcs s (interior_subset hs))
  have ht₀ : t₀ ∈ Icc t₀ t := left_mem_Icc.mpr ht.1
  have hφt : x₀ ≤ φ t := hφ.init ▸ hmono ht₀ (right_mem_Icc.mpr ht.1) ht.1
  filter_upwards [eventually_isLine hw hκ hθ hσ hq₀ hq hX (mul_pos hq₀ hc) h₀,
    eventually_gt_atTop 0] with m hm hm₀
  have hm₀' : (0 : ℝ) < m := by exact_mod_cast hm₀
  obtain ⟨R, hR⟩ : ∃ R, R = gridValue (κ * θ / q) κ (X / m) r₀ (gridIncrement w σ x₀ (X / m)) :=
    ⟨_, rfl⟩
  rw [← hR]
  obtain ⟨p, hp⟩ : ∃ p, p = gridCorner q (X / m) t₀ x₀ R := ⟨_, rfl⟩
  have hp₀ : p 0 = (t₀, x₀) := by simp [hp, gridCorner]
  have hp₂ : ∀ i, (p i).2 = x₀ + i * (X / m) := fun i ↦ by rw [hp, gridCorner]
  have hfi : ∀ i, f (p i).1 (p i).2 = R i := fun i ↦ by
    have hval := field_gridCorner (k := q) (X / m) h₀ i
    rw [← hR, ← hp] at hval
    rw [hp₂, hfdef]
    exact hval
  obtain ⟨n, hnm, hn, hn'⟩ := exists_corner_le hm₀ ⟨hφt, hφX⟩
  have hline : ∀ i < m, q * c < R i → IsLine f q q (p i) (p (i + 1)) := fun i hi h ↦ by
    rw [hp, hfdef]
    exact hm R hR i hi h.le
  have hfirst : ∀ {j : ℕ}, (∀ i < j, IsLine f q q (p i) (p (i + 1))) → ∀ i < j,
      ∀ s ∈ Icc (p i).1 (p (i + 1)).1, ∀ r ∈ Icc t₀ t, φ r = lineAt f q (p i) s →
        f s (φ r) ≤ f r (φ r) := fun hl i hi s hs r hr h ↦
    (upperPolygon_first (t := r) (φ := φ) hf hq hl (by rw [hp₀, hφ.init]) (by rw [hp₀]; exact hr.1)
      (by
        rw [hp₀]
        exact fun u hu ↦ (hφ.deriv u (hsub ⟨hu.1, hu.2.trans hr.2⟩)).mono
          fun z hz ↦ hsub ⟨hz.1, hz.2.trans hr.2⟩) hi hs h).2
  -- up to the last corner below the solution, some value is at most `q c`
  obtain ⟨j, ⟨hjn, hj⟩, hjmin⟩ : ∃ j, (j ≤ n ∧ R j ≤ q * c) ∧ ∀ i < j, q * c < R i := by
    have hex : ∃ j, j ≤ n ∧ R j ≤ q * c := by
      by_contra! hcon
      have hl : ∀ i ≤ n, IsLine f q q (p i) (p (i + 1)) := fun i hi ↦
        hline i (by lia) (hcon i hi)
      obtain ⟨i, hi, s, hs, hsφ⟩ := exists_lineAt_eq hl (y := φ t)
        (by rw [hp₀, hp₂]; exact ⟨hφt, hn'⟩)
      have h := hfirst (j := n + 1) (fun k hk ↦ hl k (by lia)) i (by lia) s hs t
        (right_mem_Icc.mpr ht.1) hsφ.symm
      have hmem := ((hl i hi).mem s hs).1
      rw [hsφ, hfi, div_le_iff₀ hq₀] at hmem
      rw [hct] at h
      nlinarith [hcon i hi]
    classical
    refine ⟨Nat.find hex, Nat.find_spec hex, fun i hi ↦ ?_⟩
    have := Nat.find_min hex hi
    push Not at this
    exact this (hi.le.trans (Nat.find_spec hex).1)
  refine ⟨j, by lia, hj, fun i hi ↦ ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi₀
  · rw [← hfi, hp₀, ← hφ.init]
    exact hbs t₀ ht₀
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by lia⟩
  have hl : ∀ i < k + 1, IsLine f q q (p i) (p (i + 1)) := fun i hi' ↦
    hline i (by lia) (hjmin i (by lia))
  obtain ⟨s, hs, hφs⟩ := intermediate_value_Icc ht.1 hcont (show x₀ + (k + 1 : ℕ) * (X / m) ∈
      Icc (φ t₀) (φ t) by
    rw [hφ.init]
    refine ⟨by linarith [(by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) * (X / m))], le_trans ?_ hn⟩
    gcongr
    lia)
  have h := hfirst hl k k.lt_succ_self _ (right_mem_Icc.mpr (hl k k.lt_succ_self).lt.le) s hs
    (by rw [hφs, ← hp₂, (hl k k.lt_succ_self).eq])
  rw [← hfi, hp₂, ← hφs]
  exact h.trans_lt (hbs s hs)

/-- If `f` starts between `c` and `b`, then it comes to `b` before `c`, or to `c` before `b`, or it
stays between them; then `σ w` rises by at most `b - c + κ` over each unit of level. -/
theorem comesToBefore_or_gridIncrement_le (hw : Continuous w) (hκ : 0 < κ) (hθ : 0 < θ)
    (hc : 0 < c) (h₀ : v + κ * (θ * t₀ - x₀) + σ * w x₀ ∈ Ioo c b) (N : ℕ) :
    ComesToBefore (fun t x ↦ v + κ * (θ * t - x) + σ * w x) t₀ x₀ b c ∨
      ComesToBefore (fun t x ↦ v + κ * (θ * t - x) + σ * w x) t₀ x₀ c b ∨
        ∀ n < N, gridIncrement w σ x₀ 1 n ≤ b - c + κ := by
  have hκθ := mul_pos hκ hθ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Or.inr (Or.inr (by simp))
  obtain ⟨f, hfdef⟩ : ∃ f : ℝ → ℝ → ℝ, f = fun t x ↦ v + κ * (θ * t - x) + σ * w x := ⟨_, rfl⟩
  have hf : TimeMonotone f := hfdef ▸ timeMonotone_pathField hw hκθ
  replace h₀ : f t₀ x₀ ∈ Ioo c b := hfdef ▸ h₀
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨T, hT, φ, hφ₀, hφT, hle, hφ⟩ :=
    exists_climb (v := v) (σ := σ) (x₀ := x₀) hw hκ hθ hN₀ t₀
  rw [← hfdef] at hφ ⊢
  have hcont : ContinuousOn φ (Icc t₀ T) := fun t ht ↦ (hφ T t ht).continuousWithinAt
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun t ↦ f t (max x₀ (min (φ t) (x₀ + N))) := ⟨_, rfl⟩
  have hgc : ContinuousOn g (Icc t₀ T) := hg ▸ hf.continuous.comp_continuousOn
    (continuousOn_id.prodMk ((by fun_prop : Continuous fun y ↦ max x₀ (min y (x₀ + N)))
      |>.comp_continuousOn hcont))
  have hg₀ : g t₀ = f t₀ x₀ := by
    rw [hg]
    simp only
    rw [hφ₀, min_eq_left (by linarith), max_self]
  -- while `f` is positive, this is a solution for `f`
  have hsol : ∀ u ∈ Icc t₀ T, (∀ t ∈ Ico t₀ u, 0 ≤ g t) → MonotoneOn φ (Icc t₀ u) ∧
      ∀ t ∈ Icc t₀ u, g t = f t (φ t) := fun u hu hpos ↦ by
    have hsub : Icc t₀ u ⊆ Icc t₀ T := Icc_subset_Icc_right hu.2
    have hmono : MonotoneOn φ (Icc t₀ u) := monotoneOn_of_hasDerivWithinAt_nonneg
      (convex_Icc _ _) (hcont.mono hsub)
      (fun t ht ↦ (hφ u t (interior_subset ht)).mono interior_subset) fun t ht ↦ by
        rw [interior_Icc] at ht
        simpa only [hg] using hpos t ⟨ht.1.le, ht.2⟩
    refine ⟨hmono, fun t ht ↦ ?_⟩
    have h₁ : x₀ ≤ φ t := hφ₀ ▸ hmono (left_mem_Icc.mpr hu.1) ht ht.1
    rw [hg]
    simp only
    rw [min_eq_left (hle t (hsub ht)), max_eq_right h₁]
  by_cases hex : ∃ t ∈ Icc t₀ T, g t ∉ Ioo c b
  · -- `f` leaves `(c, b)`, for the first time at the time `u`
    have hclosed : IsCompact (Icc t₀ T ∩ g ⁻¹' (Ioo c b)ᶜ) :=
      isCompact_Icc.of_isClosed_subset (hgc.preimage_isClosed_of_isClosed isClosed_Icc
        isOpen_Ioo.isClosed_compl) inter_subset_left
    obtain ⟨t, ht, hgt⟩ := hex
    obtain ⟨u, ⟨hu, hgu⟩, hmin⟩ := hclosed.exists_isLeast ⟨t, ht, hgt⟩
    have hbefore : ∀ s ∈ Ico t₀ u, g s ∈ Ioo c b := fun s hs ↦ by
      by_contra hcon
      exact absurd (hmin ⟨⟨hs.1, hs.2.le.trans hu.2⟩, hcon⟩) (not_le.mpr hs.2)
    have hu₀ : t₀ < u := lt_of_le_of_ne hu.1 fun h ↦ hgu (by rw [← h, hg₀]; exact h₀)
    have hmem : g u ∈ Icc c b := by
      have h₁ : ContinuousWithinAt g (Ico t₀ u) u :=
        (hgc u hu).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hu.2))
      have h₂ := h₁.mem_closure (by rw [closure_Ico hu₀.ne]; exact right_mem_Icc.mpr hu₀.le)
        hbefore
      rwa [closure_Ioo (h₀.1.trans h₀.2).ne] at h₂
    obtain ⟨-, heq⟩ := hsol u hu fun s hs ↦ hc.le.trans (hbefore s hs).1.le
    have hder : ∀ s ∈ Icc t₀ u, HasDerivWithinAt φ (f s (φ s)) (Icc t₀ u) s := fun s hs ↦ by
      have := hφ u s hs
      rwa [← heq s hs, hg]
    have hu' : u ∈ Icc t₀ u := right_mem_Icc.mpr hu₀.le
    have hcb := h₀.1.trans h₀.2
    have hor : g u = b ∨ g u = c := by
      by_contra! hcon
      exact hgu ⟨lt_of_le_of_ne hmem.1 hcon.2.symm, lt_of_le_of_ne hmem.2 hcon.1⟩
    rcases hor with h | h
    · refine Or.inl (comesToBefore_of_hasDerivWithinAt hf.continuous hu₀.le hφ₀ hder
        ((heq u hu').symm.trans h) fun s hs ↦ ?_)
      rw [← heq s hs]
      rcases hs.2.lt_or_eq with h' | rfl
      · exact (hbefore s ⟨hs.1, h'⟩).1.ne'
      · rw [h]; exact hcb.ne'
    · refine Or.inr (Or.inl (comesToBefore_of_hasDerivWithinAt hf.continuous hu₀.le hφ₀ hder
        ((heq u hu').symm.trans h) fun s hs ↦ ?_))
      rw [← heq s hs]
      rcases hs.2.lt_or_eq with h' | rfl
      · exact (hbefore s ⟨hs.1, h'⟩).2.ne
      · rw [h]; exact hcb.ne
  · -- `f` stays in `(c, b)`, while time only pushes it up
    push Not at hex
    refine Or.inr (Or.inr fun n hn ↦ ?_)
    obtain ⟨hmono, heq⟩ := hsol T (right_mem_Icc.mpr hT.le) fun s hs ↦
      hc.le.trans (hex s (Ico_subset_Icc_self hs)).1.le
    have hlev : ∀ i ≤ N, ∃ t ∈ Icc t₀ T, φ t = x₀ + i * 1 := fun i hi ↦ by
      have hi' : (i : ℝ) ≤ N := by exact_mod_cast hi
      exact intermediate_value_Icc hT.le hcont (by
        rw [hφ₀, hφT]
        exact ⟨by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)], by linarith⟩)
    obtain ⟨t, ht, hφt⟩ := hlev n hn.le
    obtain ⟨t', ht', hφt'⟩ := hlev (n + 1) hn
    have htt' : t ≤ t' := by
      by_contra! hlt
      have := hmono ht' ht hlt.le
      rw [hφt, hφt'] at this
      push_cast at this
      linarith
    have h₁ := (hex t ht).1
    have h₂ := (hex t' ht').2
    rw [heq t ht, hφt, hfdef] at h₁
    rw [heq t' ht', hφt', hfdef] at h₂
    have h₃ := mul_le_mul_of_nonneg_left htt' hκθ.le
    rw [gridIncrement]
    push_cast at h₁ h₂ ⊢
    linarith
end TimeMonotoneODEs
