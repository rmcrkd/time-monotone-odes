/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic
public import TimeMonotoneODEs.Defs
public import TimeMonotoneODEs.ForMathlib.Crossing
public import TimeMonotoneODEs.ForMathlib.Peano
public import TimeMonotoneODEs.Further.Existence
public import TimeMonotoneODEs.Further.LimitSharpness
public import TimeMonotoneODEs.Further.Sharpness
public import TimeMonotoneODEs.Further.Sharpness.BlockedBelow
public import TimeMonotoneODEs.Further.Sharpness.BlockedLevel
public import TimeMonotoneODEs.Further.Sharpness.Field
public import TimeMonotoneODEs.Further.Sharpness.Profile
public import TimeMonotoneODEs.SingularLimit
public import TimeMonotoneODEs.SingularLimit.Bounds
public import TimeMonotoneODEs.SingularLimit.Graph
public import TimeMonotoneODEs.Uniqueness
public import TimeMonotoneODEs.Uniqueness.Comparison
public import TimeMonotoneODEs.Uniqueness.WithinBounds

/-!
# Time-monotone ODEs

Two results on `x' = f (t, x)`, `x (τ) = ξ`, for a field `f` that is continuous and non-decreasing
in time (`TimeMonotone`), with no regularity in the level `x`. The definitions are in
`TimeMonotoneODEs/Defs.lean`. The mathematics, with proofs on paper, is in `maths/` of the
repository.

## Main results

* **Result 1, forward uniqueness**, in `Uniqueness.lean`. Under (Z), solutions are unique from every
  start at which the field is positive (`TimeMonotoneODEs.uniqueness_of_pos`), and from every start
  where a solution arrives from below (`TimeMonotoneODEs.uniqueness_of_arrives`).
* **Result 2, the singular limit**, in `SingularLimit.lean`. As `g ε → f`, the solutions of
  `ε x' = g ε (t, x)` lie between the barrier and the strict barrier of `f`, in the limit
  (`TimeMonotoneODEs.singularLimit_bounds`). Under (C), they tend to the barrier wherever it is
  continuous (`TimeMonotoneODEs.singularLimit_tendsto`), and their graphs converge in Attouch–Wets
  distance to its completed graph (`TimeMonotoneODEs.singularLimit_graph`).

## Further results

Nothing in the main results depends on these. They are in `Further/`.

* `Further/Sharpness.lean`: the hypotheses of Result 1 are sharp (`TimeMonotoneODEs.sharpness`,
  `TimeMonotoneODEs.sharpness_start`, `TimeMonotoneODEs.zeroPath_eq_essLimsup_tfae`).
* `Further/LimitSharpness.lean`: the hypothesis (C) of Result 2 is sharp
  (`TimeMonotoneODEs.sharpness_limit`).
* `Further/Existence.lean`: solutions exist (`TimeMonotoneODEs.exists_isSolution`,
  `TimeMonotoneODEs.exists_isSolution_forall`).

## Layout

Each main result has a file at the top level, and the lemmas that only it uses are in the folder
of the same name. `Defs.lean` and `Basic.lean` hold the shared definitions and facts, and
`ForMathlib/` general lemmas that are not specific to this work.
-/
