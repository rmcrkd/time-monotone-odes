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

* `uniqueness`: if `f` is time-monotone, positive just below the start, and satisfies (Z), then
  any two solutions from `(τ, ξ)` agree wherever both are defined.
* `monotoneOn_solution`: under the same hypotheses, every solution is non-decreasing.

## Implementation notes

The barrier need not be finite. Every solution is within the bounds
(`IsSolution.withinBounds`, in `Uniqueness/WithinBounds.lean`), and two solutions within the bounds
agree (`eqOn_of_withinBounds`, in `Uniqueness/Comparison.lean`).

## References

* `maths/uniqueness.md`, Theorem 1
-/

@[expose] public section

open Set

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

end TimeMonotoneODEs
