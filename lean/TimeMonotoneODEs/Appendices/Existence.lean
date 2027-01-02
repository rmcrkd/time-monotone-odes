/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic
public import TimeMonotoneODEs.ForMathlib.Peano

/-!
# Existence

## Main statements

* `exists_isSolution`: a solution exists from every start, for a short time (Peano's theorem).
* `ArrivesFromBelow.of_pos`: a solution arrives from below at every point where the field is
  positive.

## References

* `maths/2-uniqueness.md`, after Theorem 1
-/

@[expose] public section

open Set Filter Topology Function

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ : ℝ}

/-- Peano's theorem around a point: some solution of `x' = f (t, x)` passes through `(τ, ξ)`, from a
time before `τ` to a time after it. -/
theorem exists_solution_near (hf : Continuous (uncurry f)) (τ ξ : ℝ) :
    ∃ r > 0, ∃ φ : ℝ → ℝ, φ τ = ξ ∧
      ∀ t ∈ Icc (τ - r) (τ + r), HasDerivWithinAt φ (f t (φ t)) (Icc (τ - r) (τ + r)) t := by
  -- solve for the field capped at `± L`, with `L > |f τ ξ|`
  obtain ⟨L, hL⟩ := exists_gt |f τ ξ|
  have hL0 : 0 ≤ L := (abs_nonneg _).trans hL.le
  have hτ : τ ∈ Icc (τ - 1) (τ + 1) := ⟨by linarith, by linarith⟩
  obtain ⟨φ, hφτ, hφ⟩ := exists_solution_through (G := fun t y ↦ max (-L) (min (f t y) L))
    (continuous_const.max (hf.min continuous_const)) hτ
    (fun t _ y ↦ abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩) ξ
  -- near `τ` the cap is not active along the solution
  have hcont : ContinuousWithinAt (fun t ↦ |f t (φ t)|) (Icc (τ - 1) (τ + 1)) τ :=
    (hf.continuousAt.comp_continuousWithinAt
      (continuousWithinAt_id.prodMk (hφ τ hτ).continuousWithinAt)).abs
  have hev : ∀ᶠ t in 𝓝[Icc (τ - 1) (τ + 1)] τ, |f t (φ t)| < L :=
    hcont.eventually (gt_mem_nhds (by simpa only [hφτ] using hL))
  rw [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds (by linarith) (by linarith))] at hev
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min hε one_pos)
  have hsub : Icc (τ - r) (τ + r) ⊆ Icc (τ - 1) (τ + 1) :=
    Icc_subset_Icc (by linarith [min_le_right ε 1]) (by linarith [min_le_right ε 1])
  refine ⟨r, hr, φ, hφτ, fun t ht ↦ ?_⟩
  have hlt := abs_lt.mp (hball (y := t) (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2, min_le_left ε 1]))
  have h := (hφ t (hsub ht)).mono hsub
  rwa [min_eq_left hlt.2.le, max_eq_right hlt.1.le] at h

/-- Peano's theorem: a solution exists from every start, for a short time. -/
theorem exists_isSolution (hf : Continuous (uncurry f)) (τ ξ : ℝ) :
    ∃ T > τ, ∃ φ, IsSolution f τ ξ T φ := by
  obtain ⟨r, hr, φ, hφτ, hφ⟩ := exists_solution_near hf τ ξ
  have hsub : Ico τ (τ + r) ⊆ Icc (τ - r) (τ + r) := fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
  exact ⟨τ + r, by linarith, φ, hφτ, fun t ht ↦ (hφ t (hsub ht)).mono hsub⟩

/-- A solution arrives from below at every point where the field is positive: one through the point,
followed back in time. -/
theorem ArrivesFromBelow.of_pos (hf : Continuous (uncurry f)) (h : 0 < f τ ξ) :
    ArrivesFromBelow f τ ξ := by
  obtain ⟨r, hr, φ, hφτ, hφ⟩ := exists_solution_near hf τ ξ
  -- `φ' τ > 0`, so `φ` is below `ξ` just before `τ`
  have hd : HasDerivWithinAt (fun t ↦ -φ t) (-f τ ξ) (Icc (τ - r) τ) τ := by
    have := (hφ τ ⟨by linarith, by linarith⟩).mono (Icc_subset_Icc_right (by linarith))
    rw [hφτ] at this
    exact this.fun_neg
  obtain ⟨ε, hε, hlt⟩ := gt_left_of_deriv_neg hd (neg_neg_of_pos h)
  obtain ⟨t₀, ht₀, ht₀τ⟩ := exists_between (max_lt (sub_lt_self τ hr) (sub_lt_self τ hε))
  have ht₀r : τ - r < t₀ := (le_max_left _ _).trans_lt ht₀
  have hsub : Ico t₀ (τ + r) ⊆ Icc (τ - r) (τ + r) := fun t ht ↦ ⟨by linarith [ht.1], ht.2.le⟩
  have hφt₀ := hlt t₀ ⟨ht₀r.le, ht₀τ⟩ ((le_max_right _ _).trans_lt ht₀)
  exact ⟨t₀, φ t₀, τ + r, φ, ⟨rfl, fun t ht ↦ (hφ t (hsub ht)).mono hsub⟩,
    ⟨ht₀τ, by linarith⟩, by linarith, hφτ⟩

end TimeMonotoneODEs
