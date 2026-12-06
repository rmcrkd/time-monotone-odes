module

public import TimeMonotoneODEs.Comparison
public import TimeMonotoneODEs.WithinBounds

/-!
# Forward uniqueness under (P) and (Z)

If `f` is in the class, positive just below the start, and satisfies (Z), then any two solutions
from `(τ, ξ)` agree wherever both are defined, and every solution is non-decreasing. The barrier
need not be finite. Every solution is within the bounds (`withinBounds_of_PZ`), and uniqueness
within the bounds (`eqOn_of_withinBounds`) applies.
-/

@[expose] public section

open Set

namespace TimeMonotoneODEs

variable {f : ℝ → ℝ → ℝ} {τ ξ T T₁ T₂ : ℝ} {φ φ₁ φ₂ : ℝ → ℝ}

/-- Forward uniqueness: under (P) and (Z), two solutions agree wherever both are defined. -/
theorem uniqueness (hf : InClass f τ ξ) (hP : PositiveBelowStart f τ ξ) (hZ : ConditionZ f τ ξ)
    (h₁ : IsSolution f τ ξ T₁ φ₁) (h₂ : IsSolution f τ ξ T₂ φ₂) :
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂)) :=
  eqOn_of_withinBounds hf h₁ (withinBounds_of_PZ hf hP hZ h₁) h₂ (withinBounds_of_PZ hf hP hZ h₂)

/-- Under (P) and (Z), every solution is non-decreasing. -/
theorem monotoneOn_solution (hf : InClass f τ ξ) (hP : PositiveBelowStart f τ ξ)
    (hZ : ConditionZ f τ ξ) (hφ : IsSolution f τ ξ T φ) : MonotoneOn φ (Ico τ T) :=
  monotoneOn_of_withinBounds hf hφ (withinBounds_of_PZ hf hP hZ hφ)

end TimeMonotoneODEs
