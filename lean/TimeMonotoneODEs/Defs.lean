/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# Time-monotone ODEs: definitions

The objects of `maths/setting.md`, in its order. The field is `f t x`, at time `t` and level `x`;
the start is `(τ, ξ)`.

## Main definitions

* `TimeMonotone f`: `f` is continuous and non-decreasing in time, (N).
* `IsSolution f τ ξ T φ`: `φ` solves `x' = f (t, x)`, `x (τ) = ξ` on `[τ, T)`.
* `UniqueFrom f τ ξ`: any two solutions from `(τ, ξ)` agree wherever both are defined.
* `ArrivesFromBelow f τ ξ`: a solution from an earlier time and a lower level passes `(τ, ξ)`.
* `zeroPath f x`: the last time at which `f · x` is not positive, in `EReal`.
* `barrier f ξ t`: the first level at or above `ξ` at which `f t ·` is not positive.
* `WithinBounds f τ ξ T φ`: `ξ ≤ φ ≤ barrier` on `[τ, T)`.
* `BlockedBelowAbove f τ ξ`, `ZeroPathEqEssLimsup f τ ξ`, `FiniteBarrier f τ ξ`: the hypotheses
  (P), (Z), (B).
* `PositiveBelowStart f τ ξ`: the conclusion of Proposition 1.

## Implementation notes

In Lean `sInf ∅ = 0`, so the barrier is `0`, not `+∞`, at a time with no zero level.
`WithinBounds` therefore reads `φ ≤ barrier` as "`φ` lies at or below every zero level"
(`BelowZeroLevels`), which is right also there; results that use the value of the barrier assume
`FiniteBarrier`.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TimeMonotoneODEs

variable (f : ℝ → ℝ → ℝ) (τ ξ : ℝ)

/-- A time-monotone field: `f` is continuous, and non-decreasing in time, (N). In the pointwise
order on `ℝ → ℝ`, `Monotone f` says `f s x ≤ f t x` for `s ≤ t` and every level `x`. -/
structure TimeMonotone : Prop where
  continuous : Continuous (Function.uncurry f)
  monotone : Monotone f

/-- A solution of `x' = f (t, x)`, `x (τ) = ξ` on `[τ, T)`; the derivative at `τ` is one-sided. -/
structure IsSolution (T : ℝ) (φ : ℝ → ℝ) : Prop where
  init : φ τ = ξ
  deriv : ∀ t ∈ Ico τ T, HasDerivWithinAt φ (f t (φ t)) (Ico τ T) t

/-- Solutions are unique from `(τ, ξ)`: any two agree wherever both are defined. -/
def UniqueFrom : Prop :=
  ∀ ⦃T₁ T₂ : ℝ⦄ ⦃φ₁ φ₂ : ℝ → ℝ⦄, IsSolution f τ ξ T₁ φ₁ → IsSolution f τ ξ T₂ φ₂ →
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂))

/-- A solution arrives at `(τ, ξ)` from below: one from an earlier start `(t₀, x₀)` with `x₀ < ξ`
passes through `(τ, ξ)`. -/
def ArrivesFromBelow : Prop :=
  ∃ (t₀ x₀ T : ℝ) (φ : ℝ → ℝ), IsSolution f t₀ x₀ T φ ∧ τ ∈ Ioo t₀ T ∧ x₀ < ξ ∧ φ τ = ξ

/-- The zero path: the last time at which `f · x` is not positive, in the extended reals;
`-∞` if `f · x` is positive throughout and `+∞` if it is never positive. -/
noncomputable def zeroPath (x : ℝ) : EReal :=
  sSup ((fun t : ℝ ↦ (t : EReal)) '' {t | f t x ≤ 0})

/-- The zero levels at time `t`: the levels at or above `ξ` at which `f t ·` is not positive. -/
def zeroLevels (t : ℝ) : Set ℝ := {x | ξ ≤ x ∧ f t x ≤ 0}

/-- The barrier: the first zero level at time `t`. Where there is no zero level the barrier is
`+∞`; in Lean `sInf ∅ = 0`, so statements about its value assume `FiniteBarrier`. -/
noncomputable def barrier (t : ℝ) : ℝ := sInf (zeroLevels f ξ t)

/-- The level `x` lies at or below every zero level at time `t`: `x ≤ barrier t`, read so that it
holds vacuously where the barrier is `+∞`. -/
def BelowZeroLevels (t x : ℝ) : Prop := ∀ y ∈ zeroLevels f ξ t, x ≤ y

/-- A solution is within the bounds if `ξ ≤ φ` and `φ` lies below every zero level, at every time
of its domain. This reads `ξ ≤ φ ≤ barrier` without assuming the barrier finite. -/
def WithinBounds (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico τ T, ξ ≤ φ t ∧ BelowZeroLevels f ξ t (φ t)

/-- (P): the start is blocked below, and blocked above if `τ < ζ ξ`. On paper both parts are limits
of `ζ`; here they are stated in terms of `f`. Blocked below: some line going down from the start has
points arbitrarily close to it at which `f > 0`. Blocked above: at every time `s < ζ ξ`, `f s ·` is
not positive on a set of positive measure in every interval `(ξ, ξ + ε)`. -/
structure BlockedBelowAbove : Prop where
  blocked_below : ∃ c ≥ 0, ∃ᶠ s in 𝓝[>] (0 : ℝ), 0 < f (τ + c * s) (ξ - s)
  blocked_above : (τ : EReal) < zeroPath f ξ → ∀ s : ℝ, (s : EReal) < zeroPath f ξ →
    ∀ ε > 0, 0 < volume {y | y ∈ Ioo ξ (ξ + ε) ∧ f s y ≤ 0}

/-- `f τ ·` is positive at almost every level just below the start: the conclusion of Proposition 1,
at a start where a solution arrives from below. Under (Z) at `ξ`, it gives (P)
(`PositiveBelowStart.blockedBelowAbove`). -/
def PositiveBelowStart : Prop := ∀ᶠ x in 𝓝[<] ξ ⊓ ae volume, 0 < f τ x

/-- The essential upper limit of `ζ` at `x`: the upper limit of `ζ y` as `y → x`, `y ≠ x`, in
which null sets of levels are ignored. -/
noncomputable def essLimsup (ζ : ℝ → EReal) (x : ℝ) : EReal :=
  limsup ζ (𝓝[≠] x ⊓ ae volume)

/-- (Z), at the levels that Theorem 1 uses: at every level `x > ξ` whose zero path is past `τ`, the
zero path equals its essential upper limit. -/
def ZeroPathEqEssLimsup (f : ℝ → ℝ → ℝ) (τ ξ : ℝ) : Prop :=
  ∀ x, ξ < x → (τ : EReal) < zeroPath f x → zeroPath f x = essLimsup (zeroPath f) x

/-- The barrier is finite: at every time `t ≥ τ` some zero level exists. -/
def FiniteBarrier : Prop := ∀ t ≥ τ, (zeroLevels f ξ t).Nonempty

end TimeMonotoneODEs
