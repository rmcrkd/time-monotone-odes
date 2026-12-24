# Mathematics

Statements and proofs on paper, with figures. Notation is in [1-setting.md](1-setting.md), and the hypotheses in [2-hypotheses.md](2-hypotheses.md).

The files are numbered in reading order. 1 to 4 give the two main results, and 5 and 6 the example that motivated them.

| File | Contents |
| --- | --- |
| [1-setting.md](1-setting.md) | the field, solutions, the zero path and the barrier |
| [2-hypotheses.md](2-hypotheses.md) | the hypotheses (P), (Z) and (C), and which starts give uniqueness |
| [3-uniqueness.md](3-uniqueness.md) | Result 1, forward uniqueness, and its sharpness |
| [4-singular-limit.md](4-singular-limit.md) | Result 2, the singular limit, uniform convergence, and sharpness |
| [5-motivating-example.md](5-motivating-example.md) | the motivating example: the integrated square-root diffusion |
| [6-fast-reversion.md](6-fast-reversion.md) | the fast-reversion limit as a corollary |
| [7-literature.md](7-literature.md) | prior work and connections |
| [8-open-questions.md](8-open-questions.md) | open questions |

The appendices, a to e, can be read in any order, except that e uses d.

| Appendix | Contents |
| --- | --- |
| [a-zero-path.md](a-zero-path.md) | the zero path: what time-monotonicity gives, and what (Z) adds |
| [b-ess-lim-sup.md](b-ess-lim-sup.md) | (Z): what it means, in pictures, what it gives, and where it appears elsewhere |
| [c-examples.md](c-examples.md) | examples and counterexamples |
| [d-arrival-test.md](d-arrival-test.md) | at which points a solution arrives from below |
| [e-random-arrivals.md](e-random-arrivals.md) | the same in the motivating example, on Brownian, rougher and smoother paths |

## Results

| Result | Paper | Lean |
| --- | --- | --- |
| [Theorem 1](3-uniqueness.md#statement): forward uniqueness, and the solution is non-decreasing | proved | [`uniqueness`, `uniqueness_of_pos`](../lean/TimeMonotoneODEs/Uniqueness.lean) |
| [Theorem 1′](3-uniqueness.md#p-and-z-are-sharp), part 1: (Z) is sharp | proved | [`sharpness`](../lean/TimeMonotoneODEs/Further/Sharpness.lean) |
| [Theorem 1′](3-uniqueness.md#p-and-z-are-sharp), part 2: (P) is sharp | proved | [`sharpness_start`](../lean/TimeMonotoneODEs/Further/Sharpness.lean) |
| [Proposition 1](3-uniqueness.md#starts-where-a-solution-arrives-from-below): at a start where a solution arrives from below, $f(\tau, \cdot) > 0$ at almost every level just below $\xi$; under (Z), (P) follows | proved | [`positiveBelowStart_of_arrives`, `PositiveBelowStart.blockedBelowAbove`, `uniqueness_of_arrives`](../lean/TimeMonotoneODEs/Uniqueness.lean) |
| [Proposition 2](b-ess-lim-sup.md#what-z-gives): (Z) holds exactly when every field with this zero path has unique solutions from every start where one of its solutions arrives from below | proved | [`zeroPath_eq_essLimsup_tfae`](../lean/TimeMonotoneODEs/Further/Sharpness.lean) |
| [Remark](3-uniqueness.md#starts-where-a-solution-arrives-from-below): a solution that rises passes almost every level at a point where $f > 0$ | proved | [`IsSolution.ae_exists_pos`](../lean/TimeMonotoneODEs/Further/MonotoneSolutions.lean) |
| [Remark](3-uniqueness.md#non-decreasing-solutions): if $f$ is strictly increasing in time, there is at most one non-decreasing solution from every start; others may fall below it | proved | [`eqOn_of_monotoneOn`](../lean/TimeMonotoneODEs/Further/MonotoneSolutions.lean) |
| [Existence](3-uniqueness.md#statement) of a maximal solution within the bounds, and under (P) and (Z) there is only one | proved | [`exists_isMaximalSolution`, `IsMaximalSolution.eqOn`](../lean/TimeMonotoneODEs/Further/MaximalSolution.lean) |
| [Theorem 2](4-singular-limit.md#statement): the singular limit, first as bounds, then under (C) at each time and as graphs | proved | [`singularLimit_bounds`, `singularLimit_tendsto`, `singularLimit_graph`](../lean/TimeMonotoneODEs/SingularLimit.lean) |
| [Theorem 2′](4-singular-limit.md#c-is-sharp): (C) is sharp | proved | [`strictBarrierEqRightLim_iff`](../lean/TimeMonotoneODEs/Further/LimitSharpness.lean) |
| [Corollary](4-singular-limit.md#uniform-convergence): uniform convergence if the barrier is continuous, and of the inverses if it is strictly increasing | proved | [`singularLimit_uniform`, `singularLimit_firstTime`](../lean/TimeMonotoneODEs/Further/UniformLimit.lean) |
| [Corollary](6-fast-reversion.md#statement): the fast-reversion limit, for every continuous $w$ | proved | [`fastReversion`](../lean/TimeMonotoneODEs/Further/FastReversion.lean) |
| [Proposition 6](a-zero-path.md#zero-paths-are-the-upper-semicontinuous-functions): the zero paths are exactly the upper semicontinuous functions | proved | [`upperSemicontinuous_iff_exists_zeroPath`](../lean/TimeMonotoneODEs/Further/ZeroPath.lean) |
| [Theorem 3](d-arrival-test.md#the-test): a solution arrives at a point from below if and only if a slow curve does: one with slope at most $f$ | proved | [`arrivesFromBelow_iff_slowCurve`](../lean/TimeMonotoneODEs/Further/ArrivalTest.lean) |
| [Proposition 3](d-arrival-test.md#freeze-time): the test with time frozen | proved | [`ArrivesFromBelow.of_finiteClimb`, `ArrivesFromBelow.finiteClimb`](../lean/TimeMonotoneODEs/Further/ArrivalTest.lean) |
| [Proposition 4](d-arrival-test.md#a-simple-zero-path-a-parabola): the arrival test on zero paths compared with a parabola, with the exact constant | proved | [`ArrivesFromBelow.of_parabola`, `not_arrivesFromBelow_of_parabola`](../lean/TimeMonotoneODEs/Further/ParabolaTest.lean) |
| [Proposition 5](d-arrival-test.md#slow-and-fast-lines): every solution runs between slow and fast lines | proved | [`slowLines_last`, `fastLines_first`](../lean/TimeMonotoneODEs/Further/SlowFastLines.lean) |
| [Corollary](e-random-arrivals.md#brownian-zero-paths): on a Brownian zero path, solutions arrive in every interval of levels if $2\kappa\theta < \sigma^2$, and otherwise nowhere | proved | [`ae_exists_arrivesFromBelow_of_brownian`, `ae_not_arrivesFromBelow_of_brownian`](../lean/TimeMonotoneODEs/Further/BrownianArrivals.lean) |
| [Corollary](e-random-arrivals.md#rougher-and-smoother-paths): on a rougher zero path ($H < 1/2$), solutions arrive in every interval of levels for all parameters; on a smoother one, nowhere | proved | smoother: [`not_arrivesFromBelow_of_holderOnWith`](../lean/TimeMonotoneODEs/Further/ParabolaTest.lean) |
