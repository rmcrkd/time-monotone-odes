/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic

/-!
# The distance to the region where a field is not positive

For a time-monotone field `f`, `distNonpos f t x` is the distance from `(t, x)` to the region
`{f ≤ 0}`, capped at `1`. It is continuous and non-decreasing in time, and it vanishes exactly where
`f ≤ 0`. The fields of `Sharpness/BlockedLevel.lean` and `Sharpness/BlockedBelow.lean` are made from
it: each is not positive exactly where `f` is not, so it has the zero path of `f`
(`zeroPath_congr`).
-/

@[expose] public section

open Set Function Metric

namespace TimeMonotoneODEs

variable {f g : ℝ → ℝ → ℝ}

/-- The zero path depends only on where the field is not positive. -/
theorem zeroPath_congr (h : ∀ t x, g t x ≤ 0 ↔ f t x ≤ 0) : zeroPath g = zeroPath f := by
  funext x
  simp only [zeroPath, h]

/-- The distance from `(t, x)` to the region `{f ≤ 0}`, capped at `1`. -/
noncomputable def distNonpos (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  min 1 (infDist (t, x) {p : ℝ × ℝ | f p.1 p.2 ≤ 0})

theorem continuous_distNonpos : Continuous (uncurry (distNonpos f)) :=
  continuous_const.min (continuous_infDist_pt _)

theorem distNonpos_nonneg (t x : ℝ) : 0 ≤ distNonpos f t x := le_min zero_le_one infDist_nonneg

theorem distNonpos_le_one (t x : ℝ) : distNonpos f t x ≤ 1 := min_le_left _ _

theorem distNonpos_eq_zero {t x : ℝ} (h : f t x ≤ 0) : distNonpos f t x = 0 := by
  rw [distNonpos, infDist_zero_of_mem (show (t, x) ∈ {p : ℝ × ℝ | f p.1 p.2 ≤ 0} from h),
    min_eq_right zero_le_one]

/-- The capped distance is positive where `f` is, provided that `f ≤ 0` somewhere. -/
theorem distNonpos_pos (hf : TimeMonotone f) (hne : ∃ t x, f t x ≤ 0) {t x : ℝ}
    (h : 0 < f t x) : 0 < distNonpos f t x := by
  obtain ⟨t₀, x₀, h₀⟩ := hne
  have hcl : IsClosed {p : ℝ × ℝ | f p.1 p.2 ≤ 0} := isClosed_le hf.continuous continuous_const
  exact lt_min one_pos ((hcl.notMem_iff_infDist_pos ⟨(t₀, x₀), h₀⟩).mp (not_le.mpr h))

/-- The region `{f ≤ 0}` holds every earlier point at the same level, so the distance to it does not
decrease in time. -/
theorem monotone_distNonpos (hf : TimeMonotone f) (hne : ∃ t x, f t x ≤ 0) :
    Monotone (distNonpos f) := by
  intro s t hst x
  obtain ⟨t₀, x₀, h₀⟩ := hne
  refine min_le_min le_rfl ((le_infDist ⟨(t₀, x₀), h₀⟩).mpr fun p hp ↦ ?_)
  have hp' : (p.1 - (t - s), p.2) ∈ {p : ℝ × ℝ | f p.1 p.2 ≤ 0} :=
    (hf.mono p.2 (by linarith)).trans hp
  calc infDist (s, x) {p : ℝ × ℝ | f p.1 p.2 ≤ 0} ≤ dist (s, x) (p.1 - (t - s), p.2) :=
        infDist_le_dist_of_mem hp'
    _ = dist (t, x) p := by
        simp only [Prod.dist_eq, Real.dist_eq, show s - (p.1 - (t - s)) = t - p.1 by ring]

end TimeMonotoneODEs
