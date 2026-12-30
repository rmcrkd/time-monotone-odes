# Mathematics

Statements and proofs, with figures. Every symbol and term, with its meaning and whether it is standard, is in [notation.md](notation.md).

The files are numbered in reading order. 1 to 3 give the two main results, and 4 and 5 the example that motivated them.

| File | Contents |
| --- | --- |
| [1-setting.md](1-setting.md) | the field, solutions, the zero path, the barrier, and the hypothesis (Z) |
| [2-uniqueness.md](2-uniqueness.md) | Result 1, forward uniqueness, and the sharpness of (Z) |
| [3-singular-limit.md](3-singular-limit.md) | Result 2, the singular limit, uniform convergence, and sharpness |
| [4-motivating-example.md](4-motivating-example.md) | the motivating example: the integrated square-root diffusion |
| [5-fast-reversion.md](5-fast-reversion.md) | the fast-reversion limit as a corollary |
| [6-literature.md](6-literature.md) | prior work and connections |

The appendices, a to h, can be read in any order, except that f uses e.

| Appendix | Contents |
| --- | --- |
| [a-zero-path.md](a-zero-path.md) | the zero path: what time-monotonicity gives, and what (Z) adds |
| [b-ess-lim-sup.md](b-ess-lim-sup.md) | (Z): what it means, in pictures, what it gives, and where it appears elsewhere |
| [c-other-starts.md](c-other-starts.md) | uniqueness from all other starts, under a condition (P) at the start |
| [d-examples.md](d-examples.md) | examples and counterexamples |
| [e-arrival-test.md](e-arrival-test.md) | at which points a solution arrives from below |
| [f-random-arrivals.md](f-random-arrivals.md) | the same in the motivating example, on Brownian, rougher and smoother paths |
| [g-solution-space.md](g-solution-space.md) | which paths are solutions, and how regular the zero path can be |
| [h-scaled-derivative.md](h-scaled-derivative.md) | the derivative of the solutions in the singular limit: a spike at each jump |

## Results

| Result | Text | Lean |
| --- | --- | --- |
| [Theorem 1](2-uniqueness.md#statement): forward uniqueness | proved | [`uniqueness_of_pos`, `uniqueness_of_arrives`](../lean/TimeMonotoneODEs/Uniqueness.lean) |
| [Theorem 1′](2-uniqueness.md#z-is-sharp): (Z) is sharp | proved | [`sharpness`](../lean/TimeMonotoneODEs/Further/Sharpness.lean) |
| [Proposition 2](b-ess-lim-sup.md#what-z-gives): (Z) holds exactly when every field with this zero path has unique solutions from every start where one of its solutions arrives from below | proved | [`zeroPathEqEssLimsup_tfae`](../lean/TimeMonotoneODEs/Further/Sharpness.lean) |
| [Remark](2-uniqueness.md#statement): a solution that rises passes almost every level at a point where $f > 0$ | proved | [`IsSolution.ae_exists_pos`](../lean/TimeMonotoneODEs/Uniqueness/WithinBounds.lean) |
| [Remark](2-uniqueness.md#solutions-that-stay-at-or-above-the-start): solutions that stay at or above the start are unique if $f(\cdot, \xi) > 0$ after $\tau$ | proved | [`uniqueness_of_ge`](../lean/TimeMonotoneODEs/Uniqueness.lean) |
| [Remark](2-uniqueness.md#solutions-that-stay-at-or-above-the-start): from the starts of Theorem 1, every solution is non-decreasing, with no need of (Z) | proved | [`IsSolution.monotoneOn_of_ge`](../lean/TimeMonotoneODEs/Further/Monotone.lean) |
| [Existence](2-uniqueness.md#statement) of a maximal solution within the bounds, and under (P) and (Z) there is only one | proved | [`exists_isMaximalSolution`, `IsMaximalSolution.eqOn`](../lean/TimeMonotoneODEs/Further/MaximalSolution.lean) |
| [Remark](2-uniqueness.md#solutions-that-stay-at-or-above-the-start): in the same case, exactly one maximal solution stays at or above the start | proved | [`existsUnique_isMaximalSolution_of_ge`](../lean/TimeMonotoneODEs/Further/MaximalSolution.lean) |
| [Theorem 2](3-singular-limit.md#statement): the singular limit, first as bounds, then under (C) at each time and as graphs | proved | [`singularLimit_bounds`, `singularLimit_tendsto`, `singularLimit_graph`](../lean/TimeMonotoneODEs/SingularLimit.lean) |
| [Theorem 2′](3-singular-limit.md#c-is-sharp): (C) is sharp | proved | [`strictBarrierEqRightLim_iff`](../lean/TimeMonotoneODEs/Further/LimitSharpness.lean) |
| [Corollary](3-singular-limit.md#uniform-convergence): uniform convergence if the barrier is continuous, and of the inverses if it is strictly increasing | proved | [`singularLimit_uniform`, `singularLimit_firstTime`](../lean/TimeMonotoneODEs/Further/UniformLimit.lean) |
| [Corollary](5-fast-reversion.md#statement): the fast-reversion limit, for every continuous $w$ | proved | [`fastReversion`](../lean/TimeMonotoneODEs/Further/FastReversion.lean) |
| [Proposition 6](a-zero-path.md#zero-paths-are-the-upper-semicontinuous-functions): the zero paths are exactly the upper semicontinuous functions | proved | [`upperSemicontinuous_iff_exists_zeroPath`](../lean/TimeMonotoneODEs/Further/ZeroPath.lean) |
| [Theorem 4](c-other-starts.md#uniqueness-and-sharpness): uniqueness from every start with (P), and (P) is sharp | proved | [`uniqueness_of_blocked`](../lean/TimeMonotoneODEs/Further/Starts.lean), [`sharpness_start`](../lean/TimeMonotoneODEs/Further/Sharpness.lean) |
| [Proposition 1](c-other-starts.md#which-starts-have-p): just below a start where a solution arrives, $f(\tau, \cdot) > 0$ at almost every level; under (Z), (P) follows | proved | [`positiveBelowStart_of_arrives`, `PositiveBelowStart.blockedBelowAbove`](../lean/TimeMonotoneODEs/Further/Starts.lean) |
| [Theorem 3](e-arrival-test.md#the-test): a solution arrives at a point from below if and only if a slow curve does: one with slope at most $f$ | proved | [`arrivesFromBelow_iff_slowCurve`](../lean/TimeMonotoneODEs/Further/ArrivalTest.lean) |
| [Proposition 3](e-arrival-test.md#freeze-time): the test with time frozen | proved | [`ArrivesFromBelow.of_finiteClimb`, `ArrivesFromBelow.finiteClimb`](../lean/TimeMonotoneODEs/Further/ArrivalTest.lean) |
| [Proposition 4](e-arrival-test.md#a-simple-zero-path-a-parabola): the arrival test on zero paths compared with a parabola, with the exact constant | proved | [`ArrivesFromBelow.of_parabola`, `not_arrivesFromBelow_of_parabola`](../lean/TimeMonotoneODEs/Further/ParabolaTest.lean) |
| [Proposition 5](e-arrival-test.md#slow-and-fast-lines): every solution runs between slow and fast lines | proved | [`slowLines_last`, `fastLines_first`](../lean/TimeMonotoneODEs/Further/SlowFastLines.lean) |
| [Corollary](f-random-arrivals.md#brownian-zero-paths): on a Brownian zero path, solutions arrive in every interval of levels if $2\kappa\theta < \sigma^2$, and otherwise nowhere | proved | [`ae_exists_arrivesFromBelow_of_brownian`, `ae_not_arrivesFromBelow_of_brownian`](../lean/TimeMonotoneODEs/Further/BrownianArrivals.lean) |
| [Corollary](f-random-arrivals.md#rougher-and-smoother-paths): on a rougher zero path ($H < 1/2$), solutions arrive in every interval of levels for all parameters; on a smoother one, nowhere | proved | [`IsFractionalBrownian.ae_exists_arrivesFromBelow`, `IsFractionalBrownian.ae_forall_not_arrivesFromBelow`](../lean/TimeMonotoneODEs/Further/FractionalBrownian.lean), [`ae_exists_arrivesFromBelow_of_fracDeriv`, `ae_forall_not_arrivesFromBelow_of_fracIntegral`](../lean/TimeMonotoneODEs/Further/FractionalPaths.lean) |
| [Remark](f-random-arrivals.md#rougher-and-smoother-paths): on random zero paths, at a given level, almost surely no solution arrives | proved | [`ae_not_arrivesFromBelow_of_brownian_level`](../lean/TimeMonotoneODEs/Further/BrownianLevels.lean), [`SelfSimilarGaussian.ae_not_arrivesFromBelow`](../lean/TimeMonotoneODEs/Further/RoughArrivals.lean) |
| [Remark](f-random-arrivals.md#brownian-zero-paths): along a solution on a Brownian path, the probability that $f$ comes to one value before another | proved | [`measure_comesToBefore`, `tendsto_odds`](../lean/TimeMonotoneODEs/Further/Odds.lean) |
| [Theorem 5](g-solution-space.md#statement): every non-decreasing $\mathrm{C}^1$ path is the unique solution for some field with (Z); the zero path can be continuous if and only if the path is strictly increasing once it has left its start | proved | [`IsMonotonePath.exists_field`, `IsMonotonePath.exists_continuous_zeroPath_iff`, `IsMaximalSolution.isMonotonePath`](../lean/TimeMonotoneODEs/Further/SolutionSpace.lean) |
| [Proposition 7](g-solution-space.md#a-continuous-zero-path): where a solution rises to a level and is then constant for some time, the zero path jumps | proved | [`IsSolution.not_continuousWithinAt_zeroPath`](../lean/TimeMonotoneODEs/Further/SolutionSpace.lean) |
| [Proposition 8](g-solution-space.md#fields-of-the-form-varthetat---wx): fields of the form $\vartheta(t) - w(x)$ | proved | [`exists_separable_field`](../lean/TimeMonotoneODEs/Further/SolutionSpace.lean) |
| [Theorem 6](h-scaled-derivative.md#statement): the limit of the scaled derivative, at each time, as graphs, and as a function of the level | proved | [`singularLimit_scaledDeriv_tendsto`, `singularLimit_scaledDeriv`, `singularLimit_scaledDeriv_level`](../lean/TimeMonotoneODEs/Further/ScaledDerivative.lean) |
| [Corollary](h-scaled-derivative.md#the-fast-reversion-limit): in the fast-reversion limit, the scaled variance tends to a drawdown | proved | [`fastReversion_scaledDeriv`](../lean/TimeMonotoneODEs/Further/ScaledDerivative.lean) |
| [Remark](h-scaled-derivative.md#the-fast-reversion-limit): for a Brownian path, the spikes form a Poisson point process | from the literature | |
