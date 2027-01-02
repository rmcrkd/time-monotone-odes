/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import Mathlib

/-!
# Time-monotone ODEs: definitions

The objects of `maths/1-setting.md`, in its order. The field is `f t x`, at time `t` and level `x`;
the start is `(τ, ξ)`.

## Main definitions

* `TimeMonotone f`: `f` is continuous and non-decreasing in time, (N).
* `IsSolution f τ ξ T φ`: `φ` solves `x' = f (t, x)`, `x (τ) = ξ` on `[τ, T)`.
* `IsMaximalSolution f τ ξ φ`: the same for all `t ≥ τ`, with `φ` infinite from a blow-up on.
* `UniqueFrom f τ ξ`: any two solutions from `(τ, ξ)` agree wherever both are defined.
* `ArrivesFromBelow f τ ξ`: a solution from an earlier time and a lower level passes `(τ, ξ)`.
* `zeroPath f x`: the last time at which `f · x` is not positive, in `EReal`.
* `strictZeroPath f x`: the last time at which `f · x` is negative, in `EReal`.
* `barrier f ξ t`: the first level at or above `ξ` at which `f t ·` is not positive, in `EReal`.
* `strictBarrier f ξ t`: the first level at or above `ξ` at which `f t ·` is negative, in `EReal`.
* `WithinBounds f τ ξ T φ`: `ξ ≤ φ ≤ barrier` on `[τ, T)`.
* `essLimsup ζ x`: the essential upper limit of `ζ` at `x`.
* `ZeroPathEqEssLimsup f`: the hypothesis (Z).
* `EssLimsupEqLimsupStrict f`: the hypothesis (C).
* `SingularFamily f τ ξ g φ`: the setting of the singular limit, `ε x' = g ε (t, x)` with `g ε → f`.
-/

@[expose] public noncomputable section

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
  deriv : IsIntegralCurveOn φ f (Ico τ T)

/-- A maximal solution of `x' = f (t, x)`, `x (τ) = ξ`, as a path on `[τ, ∞)` with values in the
extended reals: it is continuous, solves the equation wherever it is finite, and stays infinite once
it has blown up. -/
structure IsMaximalSolution (φ : ℝ → EReal) : Prop where
  init : φ τ = ξ
  continuousOn : ContinuousOn φ (Ici τ)
  deriv : ∀ t ≥ τ, ∀ x : ℝ, φ t = x → HasDerivWithinAt (fun s ↦ (φ s).toReal) (f t x) (Ici τ) t
  blowUp : ∀ s ≥ τ, φ s = ⊤ ∨ φ s = ⊥ → ∀ t ≥ s, φ t = φ s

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
def zeroPath (x : ℝ) : EReal := ⨆ (t : ℝ) (_ : f t x ≤ 0), (t : EReal)

/-- The strict zero path: the last time at which `f · x` is negative, in the extended reals. -/
def strictZeroPath (x : ℝ) : EReal := ⨆ (t : ℝ) (_ : f t x < 0), (t : EReal)

/-- The barrier: the first *zero level* at time `t`, that is, the first level at or above `ξ` at
which `f t ·` is not positive, in the extended reals; `+∞` if there is none. -/
def barrier (t : ℝ) : EReal := ⨅ (x : ℝ) (_ : ξ ≤ x ∧ f t x ≤ 0), (x : EReal)

/-- The strict barrier: the first level at or above `ξ` at which `f t ·` is negative, in the
extended reals; `+∞` if there is none. -/
def strictBarrier (t : ℝ) : EReal := ⨅ (x : ℝ) (_ : ξ ≤ x ∧ f t x < 0), (x : EReal)

/-- A solution is within the bounds if `ξ ≤ φ ≤ barrier` at every time of its domain. -/
def WithinBounds (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico τ T, ξ ≤ φ t ∧ (φ t : EReal) ≤ barrier f ξ t

/-- The essential upper limit of `ζ` at `x`: the upper limit of `ζ y` as `y → x`, `y ≠ x`, in
which null sets of levels are ignored. -/
def essLimsup (ζ : ℝ → EReal) (x : ℝ) : EReal := limsup ζ (𝓝[≠] x ⊓ ae volume)

/-- (Z): at every level, the zero path equals its essential upper limit. -/
def ZeroPathEqEssLimsup : Prop := ∀ x, zeroPath f x = essLimsup (zeroPath f) x

/-- (C): at every level, the essential upper limit of the zero path equals the upper limit of the
strict zero path. -/
def EssLimsupEqLimsupStrict : Prop :=
  ∀ x, essLimsup (zeroPath f) x = limsup (strictZeroPath f) (𝓝 x)

/-- The setting of the singular limit: time-monotone fields `g ε` that converge to `f` uniformly on
compact sets as `ε → 0`, and for each `ε > 0` a maximal solution `φ ε` of `ε x' = g ε (t, x)`,
`x (τ) = ξ`, between `ξ` and the barrier of `g ε`. -/
structure SingularFamily (g : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → EReal) : Prop where
  timeMonotone : ∀ ε > 0, TimeMonotone (g ε)
  tendsto : TendstoLocallyUniformly (fun ε ↦ Function.uncurry (g ε)) (Function.uncurry f) (𝓝[>] 0)
  solution : ∀ ε > 0, IsMaximalSolution (fun t x ↦ g ε t x / ε) τ ξ (φ ε)
  bounds : ∀ ε > 0, ∀ t ≥ τ, φ ε t ∈ Icc (ξ : EReal) (barrier (g ε) ξ t)

end TimeMonotoneODEs
