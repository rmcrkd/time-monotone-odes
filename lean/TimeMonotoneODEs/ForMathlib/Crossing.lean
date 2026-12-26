/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# Crossings of continuous functions

General facts about where a continuous function on `[a, b]` first or last crosses a level, and
about a function with a negative derivative from the left. They are not specific to this work.
-/

@[expose] public section

open Set Filter Topology

namespace TimeMonotoneODEs

/-- A continuous function on `[a, b]` which is below `z` at `a` and not below it at `b` first
reaches `z` at a time `u > a`, before which it stays below `z`. -/
theorem exists_first_reach {g : ℝ → ℝ} {a b z : ℝ} (hg : ContinuousOn g (Icc a b))
    (ha : g a < z) (hb : z ≤ g b) (hab : a ≤ b) :
    ∃ u ∈ Ioc a b, g u = z ∧ ∀ t ∈ Icc a u, g t ≤ z := by
  have hK : IsCompact (Icc a b ∩ g ⁻¹' Ici z) := isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨u, ⟨hu, hzu⟩, hmin⟩ := hK.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc hu.1 (hg.mono (Icc_subset_Icc_right hu.2))
    ⟨ha.le, hzu⟩
  obtain rfl : t = u := ht.2.antisymm (hmin ⟨⟨ht.1, ht.2.trans hu.2⟩, htz.ge⟩)
  refine ⟨t, ⟨hu.1.lt_of_ne ?_, hu.2⟩, htz, fun s hs ↦ ?_⟩
  · rintro rfl
    exact ha.ne htz
  · by_contra! h
    exact h.ne' (hs.2.antisymm (hmin ⟨⟨hs.1, hs.2.trans hu.2⟩, h.le⟩) ▸ htz)

/-- A continuous function on `[a, b]` which is non-negative at `a` and negative at `b` has a
last zero `r < b`, after which it is negative. -/
theorem exists_last_crossing {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b))
    (ha : 0 ≤ g a) (hb : g b < 0) (hab : a ≤ b) :
    ∃ r ∈ Ico a b, g r = 0 ∧ ∀ t ∈ Ioc r b, g t < 0 := by
  have hK : IsCompact (Icc a b ∩ g ⁻¹' Ici 0) := isCompact_Icc.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici) inter_subset_left
  obtain ⟨r, ⟨hr, hr₀⟩, hmax⟩ := hK.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  obtain ⟨t, ht, ht₀⟩ := intermediate_value_Icc' hr.2 (hg.mono (Icc_subset_Icc_left hr.1))
    ⟨hb.le, hr₀⟩
  obtain rfl : t = r := (hmax ⟨⟨hr.1.trans ht.1, ht.2⟩, ht₀.ge⟩).antisymm ht.1
  refine ⟨t, ⟨hr.1, hr.2.lt_of_ne ?_⟩, ht₀, fun s hs ↦ ?_⟩
  · rintro rfl
    exact hb.ne ht₀
  · by_contra! h
    exact hs.1.not_ge (hmax ⟨⟨hr.1.trans hs.1.le, hs.2⟩, h⟩)

/-- A function with a negative derivative from the left at `u` exceeds its value at `u` just
before `u`. -/
theorem gt_left_of_deriv_neg {g : ℝ → ℝ} {d a u : ℝ} (hg : HasDerivWithinAt g d (Icc a u) u)
    (hd : d < 0) : ∃ ε > 0, ∀ t ∈ Ico a u, u - ε < t → g u < g t := by
  have hslope := (hasDerivWithinAt_iff_tendsto_slope.mp hg).eventually (gt_mem_nhds hd)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hslope
  refine ⟨ε, hε, fun t ht htε ↦ ?_⟩
  have hmem : t ∈ Metric.ball u ε ∩ (Icc a u \ {u}) := by
    refine ⟨?_, ⟨⟨ht.1, ht.2.le⟩, ne_of_lt ht.2⟩⟩
    rw [Metric.mem_ball, Real.dist_eq]
    exact abs_lt.mpr ⟨by linarith, by linarith [ht.2]⟩
  have hneg : slope g u t < 0 := hball hmem
  rw [slope_def_field] at hneg
  have hnum := mul_pos_of_neg_of_neg hneg (sub_neg.mpr ht.2)
  rw [div_mul_cancel₀ _ (sub_neg.mpr ht.2).ne] at hnum
  linarith

/-- A function with derivative `d` from the right at `a`, within `[a, b)`, stays above the line of
any smaller slope `k` through `(a, g a)`, just after `a`. -/
theorem gt_right_of_deriv_gt {g : ℝ → ℝ} {d k a b : ℝ} (hg : HasDerivWithinAt g d (Ico a b) a)
    (hk : k < d) (hab : a < b) : ∃ η > 0, ∀ t ∈ Ioo a (a + η), g a + k * (t - a) < g t := by
  have hslope := ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp
    (hg.mono_of_mem_nhdsWithin (Ico_mem_nhdsGT hab))).eventually (lt_mem_nhds hk)
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hslope
  refine ⟨u - a, sub_pos.mpr hu, fun t ht ↦ ?_⟩
  have hlt : k < slope g a t := hsub ⟨ht.1, by linarith [ht.2]⟩
  rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr ht.1)] at hlt
  linarith

end TimeMonotoneODEs
