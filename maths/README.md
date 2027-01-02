# Mathematics

Statements and proofs, with figures. The files 1 to 4 are in reading order: 1 to 3 give the two main results, and 4 the example that motivated them. Every other result is in [appendices/](appendices/).

| File | Contents |
| --- | --- |
| [1-setting.md](1-setting.md) | the field, solutions, the zero path, the barrier, and the hypothesis (Z) |
| [2-uniqueness.md](2-uniqueness.md) | Result 1, forward uniqueness, and the sharpness of (Z) |
| [3-singular-limit.md](3-singular-limit.md) | Result 2, the singular limit, uniform convergence, and sharpness |
| [4-fast-reversion.md](4-fast-reversion.md) | the example that motivated the results, the integrated square-root diffusion, and its fast-reversion limit |
| [literature.md](literature.md) | prior work and connections |
| [notation.md](notation.md) | every symbol and term, and whether it is standard |
| [references.bib](references.bib) | every cited work, with a link |

The appendices can be read in any order, except that f uses e.

| Appendix | Contents |
| --- | --- |
| [a-zero-path.md](appendices/a-zero-path.md) | the zero path: what time-monotonicity gives, and what (Z) adds |
| [b-ess-lim-sup.md](appendices/b-ess-lim-sup.md) | (Z): what it means, in pictures, what it gives, and where it appears elsewhere |
| [c-other-starts.md](appendices/c-other-starts.md) | uniqueness from all other starts, under a condition (P) at the start |
| [d-examples.md](appendices/d-examples.md) | examples and counterexamples |
| [e-arrival-test.md](appendices/e-arrival-test.md) | at which points a solution arrives from below |
| [f-random-arrivals.md](appendices/f-random-arrivals.md) | the same in the motivating example, on Brownian, rougher and smoother paths |
| [g-solution-space.md](appendices/g-solution-space.md) | which paths are solutions, how regular the zero path can be, and which paths are singular limits |
| [h-compositions.md](appendices/h-compositions.md) | functions of the solution in the singular limit, such as its derivative: an excursion at each jump |
| [i-conditions.md](appendices/i-conditions.md) | how (Z) and (C) are related, and the condition behind both |

## Results

| Result | Text | Lean |
| --- | --- | --- |
| [Theorem 1](2-uniqueness.md#statement): forward uniqueness | proved | [`uniqueness_of_pos`, `uniqueness_of_arrives`](../lean/TimeMonotoneODEs/Uniqueness.lean) |
| [Theorem 1′](2-uniqueness.md#z-is-sharp): (Z) is sharp | proved | [`sharpness`](../lean/TimeMonotoneODEs/Appendices/Sharpness.lean) |
| [Proposition 2](appendices/b-ess-lim-sup.md#what-z-gives): (Z) holds exactly when every field with this zero path has unique solutions from every start where one of its solutions arrives from below | proved | [`zeroPathEqEssLimsup_tfae`](../lean/TimeMonotoneODEs/Appendices/Sharpness.lean) |
| [Remark](2-uniqueness.md#statement): a solution that rises passes almost every level at a point where $f > 0$ | proved | [`IsSolution.ae_exists_pos`](../lean/TimeMonotoneODEs/Uniqueness/WithinBounds.lean) |
| [Remark](2-uniqueness.md#solutions-that-stay-at-or-above-the-start): solutions that stay at or above the start are unique if $f(\cdot, \xi) > 0$ after $\tau$ | proved | [`uniqueness_of_ge`](../lean/TimeMonotoneODEs/Uniqueness.lean) |
| [Remark](2-uniqueness.md#solutions-that-stay-at-or-above-the-start): from the starts of Theorem 1, every solution is non-decreasing, with no need of (Z) | proved | [`IsSolution.monotoneOn_of_ge`](../lean/TimeMonotoneODEs/Appendices/Monotone.lean) |
| [Existence](2-uniqueness.md#statement) of a maximal solution within the bounds, and under (P) and (Z) there is only one | proved | [`exists_isMaximalSolution`, `IsMaximalSolution.eqOn`](../lean/TimeMonotoneODEs/Appendices/MaximalSolution.lean) |
| [Remark](2-uniqueness.md#solutions-that-stay-at-or-above-the-start): in the same case, exactly one maximal solution stays at or above the start | proved | [`existsUnique_isMaximalSolution_of_ge`](../lean/TimeMonotoneODEs/Appendices/MaximalSolution.lean) |
| [Theorem 2](3-singular-limit.md#statement): the singular limit, first as bounds, then under (C) at each time and as graphs | proved | [`singularLimit_bounds`, `singularLimit_tendsto`, `singularLimit_graph`](../lean/TimeMonotoneODEs/SingularLimit.lean) |
| [Theorem 2′](3-singular-limit.md#c-is-sharp): (C) is sharp | proved | [`strictBarrierEqRightLim_iff`](../lean/TimeMonotoneODEs/Appendices/LimitSharpness.lean) |
| [Corollary](3-singular-limit.md#uniform-convergence): uniform convergence if the barrier is continuous, and of the inverses if it is strictly increasing | proved | [`singularLimit_uniform`, `singularLimit_firstTime`](../lean/TimeMonotoneODEs/Appendices/UniformLimit.lean) |
| [Corollary](4-fast-reversion.md#the-limit): the fast-reversion limit, for every continuous $w$ | proved | [`fastReversion`](../lean/TimeMonotoneODEs/Appendices/FastReversion.lean) |
| [Proposition 6](appendices/a-zero-path.md#zero-paths-are-the-upper-semicontinuous-functions): the zero paths are exactly the upper semicontinuous functions | proved | [`upperSemicontinuous_iff_exists_zeroPath`](../lean/TimeMonotoneODEs/Appendices/ZeroPath.lean) |
| [Theorem 4](appendices/c-other-starts.md#uniqueness-and-sharpness): uniqueness from every start with (P), and (P) is sharp | proved | [`uniqueness_of_blocked`](../lean/TimeMonotoneODEs/Appendices/Starts.lean), [`sharpness_start`](../lean/TimeMonotoneODEs/Appendices/Sharpness.lean) |
| [Proposition 1](appendices/c-other-starts.md#which-starts-have-p): just below a start where a solution arrives, $f(\tau, \cdot) > 0$ at almost every level; under (Z), (P) follows | proved | [`positiveBelowStart_of_arrives`, `PositiveBelowStart.blockedBelowAbove`](../lean/TimeMonotoneODEs/Appendices/Starts.lean) |
| [Theorem 3](appendices/e-arrival-test.md#the-test): a solution arrives at a point from below if and only if a lower solution does: a curve with slope at most $f$ | proved | [`arrivesFromBelow_iff_lowerSolution`](../lean/TimeMonotoneODEs/Appendices/ArrivalTest.lean) |
| [Proposition 3](appendices/e-arrival-test.md#freeze-time): the test with time frozen | proved | [`ArrivesFromBelow.of_finiteClimb`, `ArrivesFromBelow.finiteClimb`](../lean/TimeMonotoneODEs/Appendices/ArrivalTest.lean) |
| [Proposition 4](appendices/e-arrival-test.md#a-simple-zero-path-a-parabola): the arrival test on zero paths compared with a parabola, with the exact constant | proved | [`ArrivesFromBelow.of_parabola`, `not_arrivesFromBelow_of_parabola`](../lean/TimeMonotoneODEs/Appendices/ParabolaTest.lean) |
| [Proposition 5](appendices/e-arrival-test.md#lower-and-upper-polygons): every solution runs between lower and upper polygons | proved | [`lowerPolygon_last`, `upperPolygon_first`](../lean/TimeMonotoneODEs/Appendices/Polygons.lean) |
| [Corollary](appendices/f-random-arrivals.md#brownian-zero-paths): on a Brownian zero path, solutions arrive in every interval of levels if $2\kappa\theta < \sigma^2$, and otherwise nowhere | proved | [`ae_exists_arrivesFromBelow_of_brownian`, `ae_not_arrivesFromBelow_of_brownian`](../lean/TimeMonotoneODEs/Appendices/RandomArrivals/BrownianArrivals.lean) |
| [Corollary](appendices/f-random-arrivals.md#rougher-and-smoother-paths): on a rougher zero path ($H < 1/2$), solutions arrive in every interval of levels for all parameters; on a smoother one, nowhere | proved | [`IsFractionalBrownian.ae_exists_arrivesFromBelow`, `IsFractionalBrownian.ae_forall_not_arrivesFromBelow`](../lean/TimeMonotoneODEs/Appendices/RandomArrivals/FractionalBrownian.lean), [`ae_exists_arrivesFromBelow_of_fracDeriv`, `ae_forall_not_arrivesFromBelow_of_fracIntegral`](../lean/TimeMonotoneODEs/Appendices/RandomArrivals/FractionalPaths.lean) |
| [Remark](appendices/f-random-arrivals.md#rougher-and-smoother-paths): on random zero paths, at a given level, almost surely no solution arrives | proved | [`ae_not_arrivesFromBelow_of_brownian_level`](../lean/TimeMonotoneODEs/Appendices/RandomArrivals/BrownianLevels.lean), [`SelfSimilarGaussian.ae_not_arrivesFromBelow`](../lean/TimeMonotoneODEs/Appendices/RandomArrivals/RoughArrivals.lean) |
| [Remark](appendices/f-random-arrivals.md#brownian-zero-paths): along a solution on a Brownian path, the probability that $f$ comes to one value before another | proved | [`measure_comesToBefore`, `tendsto_odds`](../lean/TimeMonotoneODEs/Appendices/RandomArrivals/Odds.lean) |
| [Theorem 5](appendices/g-solution-space.md#statement): every non-decreasing $\mathrm{C}^1$ path is the unique solution for some field with (Z); the zero path can be continuous if and only if the path is strictly increasing | proved | [`IsMonotonePath.exists_field`, `IsMonotonePath.exists_continuous_zeroPath_iff`, `IsMaximalSolution.isMonotonePath`](../lean/TimeMonotoneODEs/Appendices/SolutionSpace.lean) |
| [Proposition 7](appendices/g-solution-space.md#a-continuous-zero-path): where a solution rises to a level and is then constant for some time, the zero path jumps | proved | [`IsSolution.not_continuousWithinAt_zeroPath`](../lean/TimeMonotoneODEs/Appendices/SolutionSpace.lean) |
| [Proposition 8](appendices/g-solution-space.md#fields-of-the-form-varthetat---wx): fields of the form $\vartheta(t) - w(x)$ | proved | [`exists_separable_field`](../lean/TimeMonotoneODEs/Appendices/SolutionSpace.lean) |
| [Proposition 9](appendices/g-solution-space.md#which-paths-are-singular-limits): every non-decreasing path is a singular limit, for a field that is Lipschitz in the level | proved | [`exists_field_barrier_eq`, `exists_singularLimit_eq`](../lean/TimeMonotoneODEs/Appendices/LimitSpace.lean) |
| [Theorem 6](appendices/h-compositions.md#statement): the limit of functions of the time and the solution, as graphs | proved | [`singularLimit_comp`](../lean/TimeMonotoneODEs/Appendices/Compositions.lean) |
| [Corollary](appendices/h-compositions.md#the-scaled-derivative): the limit of the scaled derivative, at each time, as graphs, and as a function of the level | proved | [`singularLimit_scaledDeriv_tendsto`, `singularLimit_scaledDeriv`, `singularLimit_scaledDeriv_level`](../lean/TimeMonotoneODEs/Appendices/Compositions.lean) |
| [Corollary](appendices/h-compositions.md#the-fast-reversion-limit): in the fast-reversion limit, the scaled variance tends to a drawdown | proved | [`fastReversion_scaledDeriv`](../lean/TimeMonotoneODEs/Appendices/Compositions.lean) |
| [Remark](appendices/h-compositions.md#the-fast-reversion-limit): for a Brownian path, the spikes form a Poisson point process | from the literature | |
| [Proposition 10](appendices/i-conditions.md#a-condition-at-one-start): (Z) and (C) both give (M) at the start, and (M) gives uniqueness and is sharp | proved | [`uniqueness_of_supEqEssSup`, `uniqueness_of_strictBarrier`](../lean/TimeMonotoneODEs/Appendices/Conditions.lean), [`sharpness_of_not_supEqEssSup`](../lean/TimeMonotoneODEs/Appendices/Sharpness.lean) |
