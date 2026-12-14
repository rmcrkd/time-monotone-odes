/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Defs

/-!
# Time-monotone ODEs: basic facts

Basic facts about the barrier, the bounds, the zero path and (Z): the field is positive below the
barrier and vanishes on it, the barrier is non-decreasing, a solution within the bounds is
non-decreasing, `f t x > 0` exactly when `t` is past the zero path of `x`, the zero path is upper
semicontinuous, and so (Z) is the inequality `ζ x ≤ essLimsup ζ x` (`zeroPathEqEssLimsup_iff_le`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

section barrier

theorem TimeMonotone.continuous_level (hf : TimeMonotone f) (t : ℝ) :
    Continuous fun x ↦ f t x :=
  hf.continuous.comp (continuous_const.prodMk continuous_id)

theorem TimeMonotone.continuous_time (hf : TimeMonotone f) (x : ℝ) : Continuous fun t ↦ f t x :=
  hf.continuous.comp (continuous_id.prodMk continuous_const)

/-- At each level `x`, the field is non-decreasing in time. -/
theorem TimeMonotone.mono (hf : TimeMonotone f) (x : ℝ) : Monotone fun t ↦ f t x :=
  fun _ _ hst ↦ hf.monotone hst x

/-- (P) as an interval: for some `δ > 0`, `f τ ·` is positive at almost every level of
`(ξ - δ, ξ)`. -/
theorem positiveBelowStart_iff :
    PositiveBelowStart f τ ξ ↔ ∃ δ > 0, ∀ᵐ x, x ∈ Ioo (ξ - δ) ξ → 0 < f τ x := by
  rw [PositiveBelowStart, eventually_inf]
  constructor
  · rintro ⟨s, hs, t, ht, h⟩
    obtain ⟨l, hl, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hs
    refine ⟨ξ - l, by linarith [mem_Iio.mp hl], ?_⟩
    filter_upwards [ht] with x hx hxI
    exact h x ⟨hsub (by simpa using hxI), hx⟩
  · rintro ⟨δ, hδ, h⟩
    exact ⟨Ioo (ξ - δ) ξ, Ioo_mem_nhdsLT (by linarith), _, h, fun x hx ↦ hx.2 hx.1⟩

/-- A field positive at every level just below the start satisfies (P). -/
theorem PositiveBelowStart.of_forall (h : ∀ᶠ x in 𝓝[<] ξ, 0 < f τ x) :
    PositiveBelowStart f τ ξ :=
  h.filter_mono inf_le_left

/-- Under (P), levels at which `f τ ·` is positive lie arbitrarily close below `ξ`. -/
theorem PositiveBelowStart.exists_pos (hP : PositiveBelowStart f τ ξ) {a : ℝ} (ha : a < ξ) :
    ∃ y ∈ Ioo a ξ, 0 < f τ y := by
  obtain ⟨δ, hδ, h⟩ := positiveBelowStart_iff.mp hP
  have hne : volume (Ioo (max a (ξ - δ)) ξ) ≠ 0 := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by simp [ha, hδ]) |>.ne'
  obtain ⟨y, hy, hpos⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hne
    (p := fun y ↦ 0 < f τ y) ((ae_restrict_iff' measurableSet_Ioo).mpr
      (h.mono fun x hx hxI ↦ hx ⟨(le_max_right _ _).trans_lt hxI.1, hxI.2⟩))
  exact ⟨y, ⟨(le_max_left _ _).trans_lt hy.1, hy.2⟩, hpos⟩

/-- (P) gives `f τ ξ ≥ 0`, by continuity from the levels just below `ξ`. -/
theorem PositiveBelowStart.nonneg (hP : PositiveBelowStart f τ ξ) (hf : TimeMonotone f) :
    0 ≤ f τ ξ := by
  by_contra hneg
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp
    ((hf.continuous_level τ).continuousAt.eventually (gt_mem_nhds (not_le.mp hneg)))
  obtain ⟨y, hy, hpos⟩ := hP.exists_pos (show ξ - ε < ξ by linarith)
  exact (hball (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2])).not_gt hpos

/-- Positivity at almost every level just below the start makes the start free below, with
`c = 0`. -/
theorem PositiveBelowStart.free_below (hP : PositiveBelowStart f τ ξ) :
    ∃ c ≥ 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (τ + c * s) (ξ - s) := by
  refine ⟨0, le_rfl, frequently_iff.mpr fun {U} hU ↦ ?_⟩
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hU
  obtain ⟨y, hy, hpos⟩ := hP.exists_pos (show ξ - u < ξ by linarith [mem_Ioi.mp hu])
  exact ⟨ξ - y, hsub ⟨by linarith [hy.2], by linarith [hy.1]⟩, by simpa using hpos⟩

/-- (P) gives `f τ ξ ≥ 0`, by continuity along the line. -/
theorem FreeBelowBlockedAbove.nonneg (hP : FreeBelowBlockedAbove f τ ξ) (hf : TimeMonotone f) :
    0 ≤ f τ ξ := by
  obtain ⟨c, -, hfreq⟩ := hP.free_below
  by_contra hneg
  have hline : Tendsto (fun s : ℝ ↦ ((τ + c * s, ξ - s) : ℝ × ℝ)) (𝓝 0) (𝓝 (τ, ξ)) := by
    simpa using ((continuous_const.add (continuous_const.mul continuous_id)).prodMk
      (continuous_const.sub continuous_id)).tendsto (0 : ℝ)
  have hlim : Tendsto (fun s : ℝ ↦ f (τ + c * s) (ξ - s)) (𝓝[>] 0) (𝓝 (f τ ξ)) :=
    ((hf.continuous.tendsto (τ, ξ)).comp hline).mono_left nhdsWithin_le_nhds
  exact hfreq ((hlim.eventually (gt_mem_nhds (not_le.mp hneg))).mono fun s hs ↦ hs.not_gt)

theorem isClosed_zeroLevels (hf : TimeMonotone f) (t : ℝ) : IsClosed (zeroLevels f ξ t) :=
  isClosed_Ici.inter (isClosed_le (hf.continuous_level t) continuous_const)

theorem bddBelow_zeroLevels (t : ℝ) : BddBelow (zeroLevels f ξ t) :=
  ⟨ξ, fun _ hx ↦ hx.1⟩

/-- Where some zero level exists, the barrier is one. -/
theorem barrier_mem_of_nonempty (hf : TimeMonotone f) {t : ℝ}
    (hne : (zeroLevels f ξ t).Nonempty) : barrier f ξ t ∈ zeroLevels f ξ t :=
  (isClosed_zeroLevels hf t).csInf_mem hne (bddBelow_zeroLevels t)

theorem barrier_mem (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) {t : ℝ} (ht : τ ≤ t) :
    barrier f ξ t ∈ zeroLevels f ξ t :=
  barrier_mem_of_nonempty hf (hB t ht)

theorem le_barrier (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) {t : ℝ} (ht : τ ≤ t) :
    ξ ≤ barrier f ξ t :=
  (barrier_mem hf hB ht).1

/-- Below the barrier the field is positive: `f t x > 0` for `ξ ≤ x < barrier t`. -/
theorem pos_of_lt_barrier {t x : ℝ} (hx : ξ ≤ x) (hxb : x < barrier f ξ t) : 0 < f t x := by
  by_contra h
  exact absurd (csInf_le (bddBelow_zeroLevels t) ⟨hx, not_lt.mp h⟩) (not_le.mpr hxb)

/-- Below every zero level, `f t ·` is positive at the levels in `[ξ, x)`. -/
theorem pos_of_lt_of_belowZeroLevels {t x y : ℝ} (hx : BelowZeroLevels f ξ t x) (hy : ξ ≤ y)
    (hyx : y < x) : 0 < f t y := by
  by_contra h
  exact absurd (hx y ⟨hy, not_lt.mp h⟩) (not_le.mpr hyx)

/-- At a level at or above `ξ` which lies below every zero level, `f t ·` is non-negative: by
continuity from the positive levels below it, or at `ξ` itself from `f τ ξ ≥ 0`. -/
theorem nonneg_of_belowZeroLevels (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) {t x : ℝ} (ht : τ ≤ t)
    (hξx : ξ ≤ x) (hx : BelowZeroLevels f ξ t x) : 0 ≤ f t x := by
  rcases eq_or_lt_of_le hξx with h | h
  · rw [← h]
    exact le_trans h₀ (hf.mono ξ ht)
  · by_contra hneg
    have hev : ∀ᶠ y in 𝓝 x, f t y < 0 :=
      (hf.continuous_level t).continuousAt.eventually (gt_mem_nhds (not_le.mp hneg))
    obtain ⟨y, ⟨hyneg, hyξ⟩, hyx⟩ :=
      (((hev.and (eventually_gt_nhds h)).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Iio x))).exists
    exact absurd (pos_of_lt_of_belowZeroLevels hx hyξ.le hyx) (not_lt.mpr hyneg.le)

/-- The field vanishes on the barrier, wherever the barrier is finite. -/
theorem apply_barrier_eq_zero (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ) (hB : FiniteBarrier f τ ξ)
    {t : ℝ} (ht : τ ≤ t) : f t (barrier f ξ t) = 0 := by
  have hmem := barrier_mem hf hB ht
  exact le_antisymm hmem.2 (nonneg_of_belowZeroLevels hf h₀ ht hmem.1
    (fun y hy ↦ csInf_le (bddBelow_zeroLevels t) hy))

/-- The barrier is non-decreasing: a zero level at a time is one at every earlier time. -/
theorem monotoneOn_barrier (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) :
    MonotoneOn (barrier f ξ) (Ici τ) := fun _ _ t ht hst ↦
  csInf_le_csInf (bddBelow_zeroLevels _) (hB t ht) fun x hx ↦
    ⟨hx.1, (hf.mono x hst).trans hx.2⟩

end barrier

section bounds

variable {T : ℝ} {φ : ℝ → ℝ}

/-- Where the barrier is finite, a solution within the bounds is at or below it. -/
theorem WithinBounds.le_barrier (hW : WithinBounds f τ ξ T φ) (hf : TimeMonotone f)
    (hB : FiniteBarrier f τ ξ) {t : ℝ} (ht : t ∈ Ico τ T) : φ t ≤ barrier f ξ t :=
  (hW t ht).2 _ (barrier_mem hf hB ht.1)

/-- Along a solution within the bounds the field is non-negative. -/
theorem nonneg_of_withinBounds (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ)
    (hW : WithinBounds f τ ξ T φ) {t : ℝ} (ht : t ∈ Ico τ T) : 0 ≤ f t (φ t) :=
  nonneg_of_belowZeroLevels hf h₀ ht.1 (hW t ht).1 (hW t ht).2

/-- A solution of `x' = g (t, x)` that does not fall below its start `ξ` has `g τ ξ ≥ 0`. -/
theorem IsSolution.nonneg_start {g : ℝ → ℝ → ℝ} (hφ : IsSolution g τ ξ T φ) (hT : τ < T)
    (hge : ∀ t ∈ Ico τ T, ξ ≤ φ t) : 0 ≤ g τ ξ := by
  have hd := ((hφ.deriv τ ⟨le_rfl, hT⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hT)).Ioi_of_Ici
  rw [hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl τ), hφ.init] at hd
  refine ge_of_tendsto hd ?_
  filter_upwards [Ioo_mem_nhdsGT hT] with t ht
  rw [slope_def_field, hφ.init]
  exact div_nonneg (sub_nonneg.mpr (hge t ⟨ht.1.le, ht.2⟩)) (sub_nonneg.mpr ht.1.le)

/-- A solution along which the field is non-negative is non-decreasing. -/
theorem IsSolution.monotoneOn (hφ : IsSolution f τ ξ T φ)
    (hnn : ∀ t ∈ Ico τ T, 0 ≤ f t (φ t)) : MonotoneOn φ (Ico τ T) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico τ T)
    (fun t ht ↦ (hφ.deriv t ht).continuousWithinAt) (f' := fun t ↦ f t (φ t)) ?_ ?_
  · intro t ht
    rw [interior_Ico] at ht ⊢
    exact (hφ.deriv t (Ioo_subset_Ico_self ht)).mono Ioo_subset_Ico_self
  · intro t ht
    rw [interior_Ico] at ht
    exact hnn t (Ioo_subset_Ico_self ht)

/-- A solution within the bounds is non-decreasing. -/
theorem monotoneOn_of_withinBounds (hf : TimeMonotone f) (h₀ : 0 ≤ f τ ξ)
    (hφ : IsSolution f τ ξ T φ) (hW : WithinBounds f τ ξ T φ) : MonotoneOn φ (Ico τ T) :=
  hφ.monotoneOn fun _ ht ↦ nonneg_of_withinBounds hf h₀ hW ht

end bounds

section zeroPath

theorem le_zeroPath {x t : ℝ} (h : f t x ≤ 0) : (t : EReal) ≤ zeroPath f x :=
  le_sSup ⟨t, h, rfl⟩

/-- `f t x > 0` exactly when `t` is past the zero path of `x`. -/
theorem zeroPath_lt_iff (hf : TimeMonotone f) {x t : ℝ} : zeroPath f x < t ↔ 0 < f t x := by
  constructor
  · intro h
    by_contra hle
    exact absurd (le_zeroPath (not_lt.mp hle)) (not_le.mpr h)
  · intro hpos
    -- `f · x` is already positive at a time `t' < t`, and stays so after it
    obtain ⟨t', ht'pos, ht't⟩ :=
      ((((hf.continuous_time x).continuousAt.eventually (lt_mem_nhds hpos)).filter_mono
        nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio t))).exists
    refine lt_of_le_of_lt (sSup_le ?_) (EReal.coe_lt_coe_iff.mpr ht't)
    rintro _ ⟨s, hs, rfl⟩
    refine EReal.coe_le_coe_iff.mpr (le_of_not_ge fun hts ↦ ?_)
    linarith [hf.mono x hts, show f s x ≤ 0 from hs]

/-- `f t x ≤ 0` exactly when `t` is not past the zero path of `x`. -/
theorem le_zeroPath_iff (hf : TimeMonotone f) {x t : ℝ} :
    (t : EReal) ≤ zeroPath f x ↔ f t x ≤ 0 := by
  rw [← not_lt, zeroPath_lt_iff hf, not_lt]

/-- The zero path is upper semicontinuous. -/
theorem upperSemicontinuous_zeroPath (hf : TimeMonotone f) :
    UpperSemicontinuous (zeroPath f) := by
  intro x y hy
  obtain ⟨y', hy'₁, hy'₂⟩ := EReal.lt_iff_exists_real_btwn.mp hy
  have hev : ∀ᶠ x' in 𝓝 x, 0 < f y' x' :=
    (hf.continuous_level y').continuousAt.eventually (lt_mem_nhds ((zeroPath_lt_iff hf).mp hy'₁))
  exact hev.mono fun x' hx' ↦ lt_trans ((zeroPath_lt_iff hf).mpr hx') hy'₂

end zeroPath

section essLimsup

/-- The essential upper limit is the larger of the two one-sided ones. -/
theorem essLimsup_eq_sup (ζ : ℝ → EReal) (x : ℝ) :
    essLimsup ζ x = limsup ζ (𝓝[<] x ⊓ ae volume) ⊔ limsup ζ (𝓝[>] x ⊓ ae volume) := by
  rw [essLimsup, ← nhdsLT_sup_nhdsGT, inf_sup_right, limsup_sup_filter]

/-- The essential upper limit of an upper semicontinuous function is at most its value. -/
theorem essLimsup_le_of_upperSemicontinuous {ζ : ℝ → EReal} (hζ : UpperSemicontinuous ζ)
    (x : ℝ) : essLimsup ζ x ≤ ζ x :=
  (limsup_le_limsup_of_le (inf_le_left.trans nhdsWithin_le_nhds)).trans (hζ.limsup_le x)

/-- The zero path being upper semicontinuous, (Z) is the inequality `ζ x ≤ essLimsup ζ x`. -/
theorem zeroPathEqEssLimsup_iff_le (hf : TimeMonotone f) :
    ZeroPathEqEssLimsup f τ ξ ↔ ∀ x, ξ < x → (τ : EReal) < zeroPath f x →
      zeroPath f x ≤ essLimsup (zeroPath f) x :=
  forall₃_congr fun x _ _ ↦ ⟨Eq.le, fun h ↦ le_antisymm h
    (essLimsup_le_of_upperSemicontinuous (upperSemicontinuous_zeroPath hf) x)⟩

end essLimsup

/-- (P) holds if `f τ ξ > 0`: the start is free below by continuity, and the level `ξ` is free. -/
theorem FreeBelowBlockedAbove.of_pos (hf : TimeMonotone f) (h : 0 < f τ ξ) :
    FreeBelowBlockedAbove f τ ξ :=
  ⟨(PositiveBelowStart.of_forall (nhdsWithin_le_nhds
    ((hf.continuous_level τ).continuousAt.eventually (lt_mem_nhds h)))).free_below,
    fun hτ ↦ absurd hτ (not_lt.mpr ((zeroPath_lt_iff hf).mpr h).le)⟩

end TimeMonotoneODEs
