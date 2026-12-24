/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Uniqueness

/-!
# Solutions that rise

Two facts on solutions that rise, or do not fall.

## Main statements

* `IsSolution.ae_exists_pos`: a solution that rises from `ξ` to a higher level passes almost every
  level between them at a point where the field is positive.
* `eqOn_of_monotoneOn`: if the field is strictly increasing in time, two non-decreasing solutions
  from the same start agree, whatever the start.

## References

* `maths/3-uniqueness.md`
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ T T₁ T₂ : ℝ} {φ φ₁ φ₂ : ℝ → ℝ}

/-- A solution that rises from `ξ` to `φ s` passes almost every level between them at a point where
the field is positive: the other levels are critical values. -/
theorem IsSolution.ae_exists_pos (hφ : IsSolution f τ ξ T φ) {s : ℝ} (hs : s ∈ Ico τ T) :
    ∀ᵐ z, z ∈ Ioo ξ (φ s) → ∃ t ∈ Ioc τ s, φ t = z ∧ 0 < f t z := by
  have hsub : Icc τ s ⊆ Ico τ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hs.2⟩
  have cφ : ContinuousOn φ (Icc τ s) :=
    fun t ht ↦ (hφ.deriv t (hsub ht)).continuousWithinAt.mono hsub
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp (volume_critical_values hφ hsub)] with z hz hzI
  obtain ⟨u, hu, hφu, hbelow⟩ := exists_first_reach cφ (by rw [hφ.init]; exact hzI.1) hzI.2.le hs.1
  have h₀ := nonneg_of_arrives_from_below hφ (hsub (Ioc_subset_Icc_self hu)) le_rfl hu.1 hφu hbelow
  refine ⟨u, hu, hφu, lt_of_le_of_ne h₀ fun h ↦ hz ⟨u, ⟨Ioc_subset_Icc_self hu, ?_⟩, hφu⟩⟩
  rw [hφu, ← h]

/-- Along a non-decreasing solution the field is not negative. -/
theorem IsSolution.nonneg_of_monotoneOn (hφ : IsSolution f τ ξ T φ) (hm : MonotoneOn φ (Ico τ T))
    {t : ℝ} (ht : t ∈ Ico τ T) : 0 ≤ f t (φ t) := by
  have h := (hφ.deriv t ht).derivWithin
    (uniqueDiffOn_Ico τ T t ht)
  rw [← h]
  exact hm.derivWithin_nonneg

/-- If the field is strictly increasing in time, a non-decreasing solution is within the bounds. -/
theorem IsSolution.withinBounds_of_monotoneOn (hs : ∀ x, StrictMono fun t ↦ f t x)
    (hφ : IsSolution f τ ξ T φ) (hm : MonotoneOn φ (Ico τ T)) : WithinBounds f τ ξ T φ := by
  intro t ht
  have hτ : τ ∈ Ico τ T := ⟨le_rfl, ht.1.trans_lt ht.2⟩
  have hge : ξ ≤ φ t := hφ.init.ge.trans (hm hτ ht ht.1)
  refine ⟨hge, coe_le_barrier_iff.mpr fun y hy ↦ ?_⟩
  by_contra hcon
  -- it passes the zero level `y` at an earlier time, at which the field there is negative
  have hsub : Icc τ t ⊆ Ico τ T := fun r hr ↦ ⟨hr.1, hr.2.trans_lt ht.2⟩
  obtain ⟨r, hr, hφr⟩ := intermediate_value_Icc ht.1
    (fun r hr ↦ (hφ.deriv r (hsub hr)).continuousWithinAt.mono hsub)
    ⟨hφ.init.le.trans hy.1, (not_le.mp hcon).le⟩
  have hrt : r < t := lt_of_le_of_ne hr.2 fun h ↦ by
    rw [h] at hφr
    exact hcon hφr.le
  have h₁ := hφ.nonneg_of_monotoneOn hm (hsub hr)
  rw [hφr] at h₁
  linarith [hs y hrt, hy.2]

/-- **Non-decreasing solutions.** If the field is strictly increasing in time, then from every start
two non-decreasing solutions agree wherever both are defined. Another solution may still fall below
the start (`not_uniqueFrom_pathField`). -/
theorem eqOn_of_monotoneOn (hf : TimeMonotone f) (hs : ∀ x, StrictMono fun t ↦ f t x)
    (h₁ : IsSolution f τ ξ T₁ φ₁) (hm₁ : MonotoneOn φ₁ (Ico τ T₁)) (h₂ : IsSolution f τ ξ T₂ φ₂)
    (hm₂ : MonotoneOn φ₂ (Ico τ T₂)) : EqOn φ₁ φ₂ (Ico τ (min T₁ T₂)) := by
  intro t ht
  have hτ : τ ∈ Ico τ T₁ := ⟨le_rfl, ht.1.trans_lt (ht.2.trans_le (min_le_left _ _))⟩
  have h₀ := h₁.nonneg_of_monotoneOn hm₁ hτ
  rw [h₁.init] at h₀
  exact eqOn_of_withinBounds hf h₀ h₁ (h₁.withinBounds_of_monotoneOn hs hm₁) h₂
    (h₂.withinBounds_of_monotoneOn hs hm₂) ht

end TimeMonotoneODEs
