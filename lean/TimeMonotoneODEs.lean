/-
Copyright (c) 2026 Ryan McCrickerd. All rights reserved.
Released under MIT license as described in the file LICENSE.
Authors: Ryan McCrickerd
-/
module

public import TimeMonotoneODEs.Appendices.ArrivalTest
public import TimeMonotoneODEs.Appendices.Chain
public import TimeMonotoneODEs.Appendices.Compositions
public import TimeMonotoneODEs.Appendices.Conditions
public import TimeMonotoneODEs.Appendices.EssLimsup
public import TimeMonotoneODEs.Appendices.Examples
public import TimeMonotoneODEs.Appendices.Existence
public import TimeMonotoneODEs.Appendices.FastReversion
public import TimeMonotoneODEs.Appendices.HausdorffLimit
public import TimeMonotoneODEs.Appendices.LimitExamples
public import TimeMonotoneODEs.Appendices.LimitSharpness
public import TimeMonotoneODEs.Appendices.LimitSpace
public import TimeMonotoneODEs.Appendices.LimitStarts
public import TimeMonotoneODEs.Appendices.LimitZeroPath
public import TimeMonotoneODEs.Appendices.MaximalSolution
public import TimeMonotoneODEs.Appendices.Monotone
public import TimeMonotoneODEs.Appendices.ParabolaTest
public import TimeMonotoneODEs.Appendices.Polygons
public import TimeMonotoneODEs.Appendices.RandomArrivals.BrownianArrivals
public import TimeMonotoneODEs.Appendices.RandomArrivals.BrownianLevels
public import TimeMonotoneODEs.Appendices.RandomArrivals.ComesToBefore
public import TimeMonotoneODEs.Appendices.RandomArrivals.FractionalBrownian
public import TimeMonotoneODEs.Appendices.RandomArrivals.FractionalPaths
public import TimeMonotoneODEs.Appendices.RandomArrivals.GridChain
public import TimeMonotoneODEs.Appendices.RandomArrivals.GridLines
public import TimeMonotoneODEs.Appendices.RandomArrivals.Odds
public import TimeMonotoneODEs.Appendices.RandomArrivals.RoughArrivals
public import TimeMonotoneODEs.Appendices.RandomArrivals.ScaleDensity
public import TimeMonotoneODEs.Appendices.RandomArrivals.SelfSimilarGaussian
public import TimeMonotoneODEs.Appendices.Sharpness
public import TimeMonotoneODEs.Appendices.Sharpness.BlockedBelow
public import TimeMonotoneODEs.Appendices.Sharpness.BlockedLevel
public import TimeMonotoneODEs.Appendices.Sharpness.Field
public import TimeMonotoneODEs.Appendices.Sharpness.Profile
public import TimeMonotoneODEs.Appendices.SolutionSpace
public import TimeMonotoneODEs.Appendices.SolutionSpace.Field
public import TimeMonotoneODEs.Appendices.Stability
public import TimeMonotoneODEs.Appendices.StartExamples
public import TimeMonotoneODEs.Appendices.Starts
public import TimeMonotoneODEs.Appendices.UniformLimit
public import TimeMonotoneODEs.Appendices.ZeroPath
public import TimeMonotoneODEs.Appendices.ZeroPathExamples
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
public import TimeMonotoneODEs.SingularLimit
public import TimeMonotoneODEs.SingularLimit.Barriers
public import TimeMonotoneODEs.SingularLimit.Bounds
public import TimeMonotoneODEs.SingularLimit.Graph
public import TimeMonotoneODEs.Uniqueness
public import TimeMonotoneODEs.Uniqueness.Comparison
public import TimeMonotoneODEs.Uniqueness.WithinBounds

/-!
# Time-monotone ODEs

Two results on `x' = f (t, x)`, `x (τ) = ξ`, for a field `f` that is continuous and non-decreasing
in time (`TimeMonotone`), with no regularity in the level `x`. The definitions are in
`TimeMonotoneODEs/Defs.lean`. The two hypotheses on `f`, (Z) and (C), are the equalities in a chain
of two inequalities that always holds (`TimeMonotoneODEs.limsup_le_essLimsup_le`): (Z),
`ZeroPathEqEssLimsup`, in the second, and (C), `EssLimsupEqLimsupStrict`, in the first. The
mathematics, with proofs, is in `maths/` of the repository.

## Main results

* **Result 1, forward uniqueness**, in `Uniqueness.lean`. Under (Z), solutions are unique
  from every start at which the field is positive
  (`TimeMonotoneODEs.uniqueness_of_pos`), and from every start where a solution arrives from below
  (`TimeMonotoneODEs.uniqueness_of_arrives`).
* **Result 2, the singular limit**, in `SingularLimit.lean`. As `g ε → f`, the solutions of
  `ε x' = g ε (t, x)` lie between the barrier and the strict barrier of `f`, in the limit
  (`TimeMonotoneODEs.singularLimit_bounds`). Under (Z) and (C), from the starts of Result 1, they
  tend to the barrier wherever it is continuous (`TimeMonotoneODEs.singularLimit_tendsto`), and
  their graphs converge in Attouch–Wets distance to its completed graph
  (`TimeMonotoneODEs.singularLimit_graph`).

## Appendices

The main results do not depend on anything in `Appendices/`.

* `Appendices/ZeroPath.lean`: the zero paths are exactly the upper semicontinuous functions
  (`TimeMonotoneODEs.upperSemicontinuous_iff_exists_zeroPath`).
* `Appendices/Monotone.lean`: from the starts of Result 1, every solution is non-decreasing, with no
  need of (Z) (`TimeMonotoneODEs.IsSolution.monotoneOn_of_ge`).
* `Appendices/Starts.lean`: uniqueness from all other starts, under a condition (P) at the start
  (`TimeMonotoneODEs.uniqueness_of_blocked`).
* `Appendices/Sharpness.lean`: (Z) and (P) are sharp (`TimeMonotoneODEs.sharpness`,
  `TimeMonotoneODEs.sharpness_start`, `TimeMonotoneODEs.zeroPathEqEssLimsup_tfae`).
* `Appendices/MaximalSolution.lean`: a maximal solution exists
  (`TimeMonotoneODEs.exists_isMaximalSolution`), and under (P) and (Z) it is the only one
  (`TimeMonotoneODEs.IsMaximalSolution.eqOn`).
* `Appendices/Stability.lean`: (Z) and (C) are jointly sharp: they hold if and only if the region
  `{f ≤ 0}` is stable (`TimeMonotoneODEs.zeroPathEqEssLimsup_and_iff_stable`), or the closure of
  `{f < 0}` (`TimeMonotoneODEs.zeroPathEqEssLimsup_and_iff_closure`).
* `Appendices/LimitSharpness.lean`, `Appendices/LimitStarts.lean`: the exact condition for the limit
  from one start (`TimeMonotoneODEs.strictBarrierEqRightLim_iff_tendsto`), from the starts of
  Result 2 (`TimeMonotoneODEs.singularLimit_iff_localMax`), and from every start where the field is
  not negative (`TimeMonotoneODEs.singularLimit_iff_above`).
* `Appendices/LimitZeroPath.lean`: the limit without (Z) and (C), if the zero paths
  converge, or for a fixed field.
* `Appendices/UniformLimit.lean`: uniform convergence of the solutions, or of their inverses
  (`TimeMonotoneODEs.singularLimit_uniform`, `TimeMonotoneODEs.singularLimit_firstTime`).
* `Appendices/HausdorffLimit.lean`: Hausdorff convergence of the graphs up to a fixed time.
* `Appendices/FastReversion.lean`: the fast-reversion limit (`TimeMonotoneODEs.fastReversion`).
* `Appendices/ArrivalTest.lean`: a solution arrives at a point from below if and only if a
  lower solution does (`TimeMonotoneODEs.arrivesFromBelow_iff_lowerSolution`).
* `Appendices/ParabolaTest.lean`, `Appendices/Polygons.lean`: two ways to use that test.
* `Appendices/RandomArrivals/BrownianArrivals.lean`: for the integral of a square-root diffusion,
  solutions arrive on the zero path in every interval of levels, or nowhere, by Feller's condition
  (`TimeMonotoneODEs.ae_exists_arrivesFromBelow_of_brownian`,
  `TimeMonotoneODEs.ae_not_arrivesFromBelow_of_brownian`).
  `Appendices/RandomArrivals/GridLines.lean` and `Appendices/RandomArrivals/GridChain.lean` are its
  two halves, without and with probability.
* `Appendices/RandomArrivals/Odds.lean`: along a solution on a Brownian path, the probability that
  `f` comes to one value before another, and its limit close to the zero path
  (`TimeMonotoneODEs.tendsto_odds`). `Appendices/RandomArrivals/ComesToBefore.lean` is its part
  without probability, and `Appendices/RandomArrivals/ScaleDensity.lean` the integrals.
* `Appendices/RandomArrivals/FractionalBrownian.lean`,
  `Appendices/RandomArrivals/FractionalPaths.lean`: on fractional Brownian paths, and on fractional
  derivatives and integrals of a Brownian path, solutions arrive in every interval of levels if the
  path is rougher than a Brownian one, and nowhere if it is smoother, for all parameters
  (`TimeMonotoneODEs.IsFractionalBrownian.ae_exists_arrivesFromBelow`,
  `TimeMonotoneODEs.ae_exists_arrivesFromBelow_of_fracDeriv`). The proof is in
  `Appendices/RandomArrivals/SelfSimilarGaussian.lean` and
  `Appendices/RandomArrivals/RoughArrivals.lean`.
* `Appendices/RandomArrivals/BrownianLevels.lean`: near a given level, a Brownian path falls below
  every line at once. So a start with zero variance has unique solutions, and at a given level no
  solution arrives (`TimeMonotoneODEs.ae_uniqueFrom_of_brownian_below`,
  `TimeMonotoneODEs.ae_not_arrivesFromBelow_of_brownian_level`).
* `Appendices/Chain.lean`: neither of (Z) and (C) gives the other (`TimeMonotoneODEs.exists_chain`),
  and a longer chain.
* `Appendices/EssLimsup.lean`: the essential upper limit of an upper semicontinuous function is the
  smallest upper semicontinuous function that equals it at almost every level
  (`TimeMonotoneODEs.isLeast_essLimsup`).
* `Appendices/SolutionSpace.lean`: every non-decreasing `C¹` path is the unique solution for some
  field with (Z), and the zero path can be continuous if and only if the path is strictly increasing
  (`TimeMonotoneODEs.IsMonotonePath.exists_field`,
  `TimeMonotoneODEs.IsMonotonePath.exists_continuous_zeroPath_iff`).
* `Appendices/LimitSpace.lean`: every non-decreasing path is a singular limit, for a field that is
  Lipschitz in the level (`TimeMonotoneODEs.exists_singularLimit_eq`).
* `Appendices/Compositions.lean`: in the singular limit, the graphs of continuous functions of the
  time and the solution converge too (`TimeMonotoneODEs.singularLimit_comp`). One example is the
  scaled derivative `ε φ'`, which tends to `0`, with a vertical segment at each jump of the barrier
  (`TimeMonotoneODEs.singularLimit_scaledDeriv`).
* `Appendices/Conditions.lean`: conditions at one start. For uniqueness it is (M)
  (`TimeMonotoneODEs.uniqueness_of_supEqEssSup`), which is sharp
  (`TimeMonotoneODEs.sharpness_of_not_supEqEssSup`).
* `Appendices/Examples.lean`, `Appendices/ZeroPathExamples.lean`, `Appendices/LimitExamples.lean`,
  `Appendices/StartExamples.lean`: examples for Result 1, for (Z), for Result 2, and for the kinds
  of starts.

## Layout

Each main result has a file at the top level, and the lemmas that only it uses are in the folder
of the same name. `Defs.lean` and `Basic.lean` hold the shared definitions and facts, and
`ForMathlib/` general lemmas that are not specific to this work.
-/
