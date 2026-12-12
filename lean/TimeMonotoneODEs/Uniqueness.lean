/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Uniqueness.Comparison
public import TimeMonotoneODEs.Uniqueness.WithinBounds

/-!
# Forward uniqueness under (P) and (Z)

## Main statements

* `uniqueness`: if `f` is time-monotone, positive at almost every level just below the start, and
  satisfies (Z), then any two solutions from `(τ, ξ)` agree wherever both are defined.
* `monotoneOn_solution`: under the same hypotheses, every solution is non-decreasing.
* `positiveBelowStart_of_reaches`: every start that a solution reaches from below satisfies (P).

## Implementation notes

The barrier need not be finite. Every solution is within the bounds
(`IsSolution.withinBounds`, in `Uniqueness/WithinBounds.lean`), and two solutions within the bounds
agree (`eqOn_of_withinBounds`, in `Uniqueness/Comparison.lean`).

## References

* `maths/uniqueness.md`, Theorem 1 and Proposition 1
-/

@[expose] public section

open Set MeasureTheory

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ T T₁ T₂ : ℝ} {φ φ₁ φ₂ : ℝ → ℝ}

/-- Forward uniqueness: under (P) and (Z), two solutions agree wherever both are defined. -/
theorem uniqueness (hf : TimeMonotone f) (hP : PositiveBelowStart f τ ξ) (hZ : ConditionZ f τ ξ)
    (h₁ : IsSolution f τ ξ T₁ φ₁) (h₂ : IsSolution f τ ξ T₂ φ₂) :
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂)) :=
  eqOn_of_withinBounds hf (hP.nonneg hf) h₁ (h₁.withinBounds hf hP hZ) h₂
    (h₂.withinBounds hf hP hZ)

/-- Under (P) and (Z), every solution is non-decreasing. -/
theorem monotoneOn_solution (hf : TimeMonotone f) (hP : PositiveBelowStart f τ ξ)
    (hZ : ConditionZ f τ ξ) (hφ : IsSolution f τ ξ T φ) : MonotoneOn φ (Ico τ T) :=
  monotoneOn_of_withinBounds hf (hP.nonneg hf) hφ (hφ.withinBounds hf hP hZ)

/-- Every start that a solution reaches from below satisfies (P): if a solution from `(t₀, x₀)` is
above `x₀` at a later time `τ`, then (P) holds at `(τ, φ τ)`. -/
theorem positiveBelowStart_of_reaches (hf : TimeMonotone f) {t₀ x₀ : ℝ}
    (hφ : IsSolution f t₀ x₀ T φ) (hτ : τ ∈ Ioo t₀ T) (hx₀ : x₀ < φ τ) :
    PositiveBelowStart f τ (φ τ) := by
  have hsub : Icc t₀ τ ⊆ Ico t₀ T := fun t ht ↦ ⟨ht.1, ht.2.trans_lt hτ.2⟩
  have cφ : ContinuousOn φ (Icc t₀ τ) :=
    fun t ht ↦ (hφ.deriv t (hsub ht)).continuousWithinAt.mono hsub
  -- a level `y` with `f τ y ≤ 0` is a critical value: where the solution first reaches `y`,
  -- `0 ≤ f u y ≤ f τ y ≤ 0`
  have hnull : volume {y | y ∈ Ioo x₀ (φ τ) ∧ f τ y ≤ 0} = 0 := by
    refine measure_mono_null (fun y hy ↦ ?_) (volume_critical_values hφ hsub)
    obtain ⟨u, hu, hφu, hbelow⟩ :=
      exists_first_reach cφ (by rw [hφ.init]; exact hy.1.1) hy.1.2.le hτ.1.le
    have h0 := nonneg_of_arrives_from_below hφ (hsub ⟨hu.1.le, hu.2⟩) le_rfl hu.1 hφu hbelow
    refine ⟨u, ⟨⟨hu.1.le, hu.2⟩, ?_⟩, hφu⟩
    rw [hφu]
    linarith [hf.mono y hu.2, hy.2]
  refine positiveBelowStart_iff.mpr ⟨φ τ - x₀, by linarith, ?_⟩
  rw [sub_sub_cancel]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy hyI
  exact not_le.mp fun hle ↦ hy ⟨hyI, hle⟩

end TimeMonotoneODEs
