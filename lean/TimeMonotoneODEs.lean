/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic
public import TimeMonotoneODEs.Defs
public import TimeMonotoneODEs.ForMathlib.Crossing
public import TimeMonotoneODEs.ForMathlib.Polya
public import TimeMonotoneODEs.Sharpness
public import TimeMonotoneODEs.Sharpness.Approximation
public import TimeMonotoneODEs.Sharpness.Field
public import TimeMonotoneODEs.Sharpness.Profile
public import TimeMonotoneODEs.SingularLimit
public import TimeMonotoneODEs.SingularLimit.ArcTime
public import TimeMonotoneODEs.SingularLimit.Scaled
public import TimeMonotoneODEs.Uniqueness
public import TimeMonotoneODEs.Uniqueness.Comparison
public import TimeMonotoneODEs.Uniqueness.WithinBounds

/-!
# Time-monotone ODEs

Two results on `x' = f (t, x)`, `x (τ) = ξ`, for a field `f` that is continuous and non-decreasing
in time (`TimeMonotone`), with no regularity in the level `x`. The definitions are in
`TimeMonotoneODEs/Defs.lean`. The mathematics, with proofs on paper, is in `maths/` of the
repository.

## Main statements

* `TimeMonotoneODEs.uniqueness`: if the start is free below, and blocked above if `τ < ζ ξ`
  (`FreeBelowBlockedAbove`, (P)), and the zero path satisfies (Z) (`ZeroPathEqEssLimsup`), any two
  solutions agree wherever both are defined. `TimeMonotoneODEs.monotoneOn_solution`: every solution
  is then non-decreasing.
* `TimeMonotoneODEs.positiveBelowStart_of_reaches` and
  `TimeMonotoneODEs.PositiveBelowStart.freeBelowBlockedAbove`: under (Z), every start that a
  solution reaches from below satisfies (P).
* `TimeMonotoneODEs.sharpness`: (Z) is sharp. Where it fails, some time-monotone field with the
  same zero path has two different solutions from a start at which it is positive.
* `TimeMonotoneODEs.singularLimit_pointwise`: if the barrier is finite (`FiniteBarrier`), the
  solutions of `ε x' = f (t, x)` within the bounds converge to the barrier as `ε → 0`, at every
  time after the start.
* `TimeMonotoneODEs.singularLimit_hausdorff`: their graphs converge in Hausdorff distance to the
  completed graph of the barrier (`completedGraph`).

## Layout

Each main result has a file at the top level, and the lemmas that only it uses are in the folder
of the same name. `Defs.lean` and `Basic.lean` hold the shared definitions and facts, and
`ForMathlib/` general lemmas that are not specific to this work.
-/
