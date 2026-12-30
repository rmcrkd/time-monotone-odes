/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Basic
public import TimeMonotoneODEs.Defs
public import TimeMonotoneODEs.ForMathlib.Crossing
public import TimeMonotoneODEs.ForMathlib.FractionalDerivative
public import TimeMonotoneODEs.ForMathlib.FractionalIntegral
public import TimeMonotoneODEs.ForMathlib.GaussianProcess
public import TimeMonotoneODEs.ForMathlib.GaussianRecords
public import TimeMonotoneODEs.ForMathlib.GaussianStep
public import TimeMonotoneODEs.ForMathlib.HolderPath
public import TimeMonotoneODEs.ForMathlib.IntegralL2
public import TimeMonotoneODEs.ForMathlib.Peano
public import TimeMonotoneODEs.ForMathlib.Polya
public import TimeMonotoneODEs.ForMathlib.TaylorBounds
public import TimeMonotoneODEs.Further.ArrivalTest
public import TimeMonotoneODEs.Further.BrownianArrivals
public import TimeMonotoneODEs.Further.BrownianLevels
public import TimeMonotoneODEs.Further.ComesToBefore
public import TimeMonotoneODEs.Further.EssLimsup
public import TimeMonotoneODEs.Further.Examples
public import TimeMonotoneODEs.Further.Existence
public import TimeMonotoneODEs.Further.FastReversion
public import TimeMonotoneODEs.Further.FractionalBrownian
public import TimeMonotoneODEs.Further.FractionalPaths
public import TimeMonotoneODEs.Further.GridChain
public import TimeMonotoneODEs.Further.GridLines
public import TimeMonotoneODEs.Further.HausdorffLimit
public import TimeMonotoneODEs.Further.LimitExamples
public import TimeMonotoneODEs.Further.LimitSharpness
public import TimeMonotoneODEs.Further.LimitZeroPath
public import TimeMonotoneODEs.Further.MaximalSolution
public import TimeMonotoneODEs.Further.Monotone
public import TimeMonotoneODEs.Further.Odds
public import TimeMonotoneODEs.Further.ParabolaTest
public import TimeMonotoneODEs.Further.RoughArrivals
public import TimeMonotoneODEs.Further.ScaleDensity
public import TimeMonotoneODEs.Further.ScaledDerivative
public import TimeMonotoneODEs.Further.SelfSimilarGaussian
public import TimeMonotoneODEs.Further.Sharpness
public import TimeMonotoneODEs.Further.Sharpness.BlockedBelow
public import TimeMonotoneODEs.Further.Sharpness.BlockedLevel
public import TimeMonotoneODEs.Further.Sharpness.Field
public import TimeMonotoneODEs.Further.Sharpness.Profile
public import TimeMonotoneODEs.Further.SlowFastLines
public import TimeMonotoneODEs.Further.SolutionSpace
public import TimeMonotoneODEs.Further.SolutionSpace.Field
public import TimeMonotoneODEs.Further.StartExamples
public import TimeMonotoneODEs.Further.Starts
public import TimeMonotoneODEs.Further.UniformLimit
public import TimeMonotoneODEs.Further.ZeroPath
public import TimeMonotoneODEs.Further.ZeroPathExamples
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
`TimeMonotoneODEs/Defs.lean`, with the hypotheses (Z), `ZeroPathEqEssLimsup`, and (C),
`StrictBarrierEqRightLim`. The mathematics, with proofs, is in `maths/` of the
repository.

## Main results

* **Result 1, forward uniqueness**, in `Uniqueness.lean`. Under (Z), solutions are unique
  from every start at which the field is positive
  (`TimeMonotoneODEs.uniqueness_of_pos`), and from every start where a solution arrives from below
  (`TimeMonotoneODEs.uniqueness_of_arrives`).
* **Result 2, the singular limit**, in `SingularLimit.lean`. As `g ε → f`, the solutions of
  `ε x' = g ε (t, x)` lie between the barrier and the strict barrier of `f`, in the limit
  (`TimeMonotoneODEs.singularLimit_bounds`). Under (C), they tend to the barrier wherever it is
  continuous (`TimeMonotoneODEs.singularLimit_tendsto`), and their graphs converge in Attouch–Wets
  distance to its completed graph (`TimeMonotoneODEs.singularLimit_graph`).

## Further results

Nothing in the main results depends on these. They are in `Further/`.

* `Further/ZeroPath.lean`: the zero paths are exactly the upper semicontinuous functions
  (`TimeMonotoneODEs.upperSemicontinuous_iff_exists_zeroPath`).
* `Further/Monotone.lean`: from the starts of Result 1, every solution is non-decreasing, with no
  need of (Z) (`TimeMonotoneODEs.IsSolution.monotoneOn_of_ge`).
* `Further/Starts.lean`: uniqueness from all other starts, under a condition (P) at the start
  (`TimeMonotoneODEs.uniqueness_of_blocked`).
* `Further/Sharpness.lean`: (Z) and (P) are sharp (`TimeMonotoneODEs.sharpness`,
  `TimeMonotoneODEs.sharpness_start`, `TimeMonotoneODEs.zeroPathEqEssLimsup_tfae`).
* `Further/MaximalSolution.lean`: a maximal solution exists
  (`TimeMonotoneODEs.exists_isMaximalSolution`), and under (P) and (Z) it is the only one
  (`TimeMonotoneODEs.IsMaximalSolution.eqOn`).
* `Further/LimitSharpness.lean`: the hypothesis (C) of Result 2 is sharp
  (`TimeMonotoneODEs.strictBarrierEqRightLim_iff`).
* `Further/LimitZeroPath.lean`: the limit without (C), if the zero paths converge.
* `Further/UniformLimit.lean`: uniform convergence of the solutions, or of their inverses
  (`TimeMonotoneODEs.singularLimit_uniform`, `TimeMonotoneODEs.singularLimit_firstTime`).
* `Further/HausdorffLimit.lean`: Hausdorff convergence of the graphs up to a fixed time.
* `Further/FastReversion.lean`: the fast-reversion limit (`TimeMonotoneODEs.fastReversion`).
* `Further/ArrivalTest.lean`: a solution arrives at a point from below if and only if a curve with
  slope at most `f` does (`TimeMonotoneODEs.arrivesFromBelow_iff_slowCurve`).
* `Further/ParabolaTest.lean`, `Further/SlowFastLines.lean`: two ways to use that test.
* `Further/BrownianArrivals.lean`: for the integral of a square-root diffusion, solutions arrive on
  the zero path in every interval of levels, or nowhere, by Feller's condition
  (`TimeMonotoneODEs.ae_exists_arrivesFromBelow_of_brownian`,
  `TimeMonotoneODEs.ae_not_arrivesFromBelow_of_brownian`). `Further/GridLines.lean` and
  `Further/GridChain.lean` are its two halves, without and with probability.
* `Further/Odds.lean`: along a solution on a Brownian path, the probability that `f` comes to one
  value before another, and its limit close to the zero path (`TimeMonotoneODEs.tendsto_odds`).
  `Further/ComesToBefore.lean` is its part without probability, and `Further/ScaleDensity.lean` the
  integrals.
* `Further/FractionalBrownian.lean`, `Further/FractionalPaths.lean`: on fractional Brownian paths,
  and on fractional derivatives and integrals of a Brownian path, solutions arrive in every interval
  of levels if the path is rougher than a Brownian one, and nowhere if it is smoother, for all
  parameters (`TimeMonotoneODEs.IsFractionalBrownian.ae_exists_arrivesFromBelow`,
  `TimeMonotoneODEs.ae_exists_arrivesFromBelow_of_fracDeriv`). The proof is in
  `Further/SelfSimilarGaussian.lean` and `Further/RoughArrivals.lean`.
* `Further/BrownianLevels.lean`: near a given level, a Brownian path falls below every line at once.
  So a start with zero variance has unique solutions, and at a given level no solution arrives
  (`TimeMonotoneODEs.ae_uniqueFrom_of_brownian_below`,
  `TimeMonotoneODEs.ae_not_arrivesFromBelow_of_brownian_level`).
* `Further/EssLimsup.lean`: the essential upper limit of an upper semicontinuous function is the
  smallest upper semicontinuous function that equals it at almost every level
  (`TimeMonotoneODEs.isLeast_essLimsup`).
* `Further/SolutionSpace.lean`: every non-decreasing `C¹` path is the unique solution for some field
  with (Z), and the zero path can be continuous if and only if the path is strictly increasing once
  it has left its start (`TimeMonotoneODEs.IsMonotonePath.exists_field`,
  `TimeMonotoneODEs.IsMonotonePath.exists_continuous_zeroPath_iff`).
* `Further/ScaledDerivative.lean`: in the singular limit, the graphs of the scaled derivative
  `ε φ'` converge too: to `0`, with a vertical segment at each jump of the barrier
  (`TimeMonotoneODEs.singularLimit_scaledDeriv`).
* `Further/Examples.lean`, `Further/ZeroPathExamples.lean`, `Further/LimitExamples.lean`,
  `Further/StartExamples.lean`: examples for Result 1, for (Z), for Result 2, and for the kinds of
  starts.

## Layout

Each main result has a file at the top level, and the lemmas that only it uses are in the folder
of the same name. `Defs.lean` and `Basic.lean` hold the shared definitions and facts, and
`ForMathlib/` general lemmas that are not specific to this work.
-/
