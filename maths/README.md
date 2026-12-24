# Mathematics

Statements and proofs on paper, with figures. Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md).

| File | Contents |
| --- | --- |
| [setting.md](setting.md) | the field, solutions, the zero path and the barrier |
| [zero-path.md](zero-path.md) | the zero path: what time-monotonicity gives, and what (Z) adds |
| [hypotheses.md](hypotheses.md) | the hypotheses (P), (Z) and (C), and which starts give uniqueness |
| [ess-lim-sup.md](ess-lim-sup.md) | (Z): what it means, in pictures, what it gives, and where it appears elsewhere |
| [uniqueness.md](uniqueness.md) | Result 1, forward uniqueness, and its sharpness |
| [singular-limit.md](singular-limit.md) | Result 2, the singular limit, uniform convergence, and sharpness |
| [examples.md](examples.md) | examples and counterexamples |
| [motivating-example.md](motivating-example.md) | the motivating example: the integrated square-root diffusion |
| [fast-reversion.md](fast-reversion.md) | the fast-reversion limit as a corollary |
| [arrival-test.md](arrival-test.md) | at which points a solution arrives from below |
| [random-paths.md](random-paths.md) | the same on Brownian, rougher and smoother zero paths |
| [open-questions.md](open-questions.md) | open questions |
| [literature.md](literature.md) | prior work and connections |

## Results

| Result | Paper | Lean |
| --- | --- | --- |
| [Theorem 1](uniqueness.md#statement): forward uniqueness, and the solution is non-decreasing | proved | [`uniqueness`, `uniqueness_of_pos`](../lean/TimeMonotoneODEs/Uniqueness.lean) |
| [Theorem 1′](uniqueness.md#p-and-z-are-sharp), part 1: (Z) is sharp | proved | [`sharpness`](../lean/TimeMonotoneODEs/Further/Sharpness.lean) |
| [Theorem 1′](uniqueness.md#p-and-z-are-sharp), part 2: (P) is sharp | proved | [`sharpness_start`](../lean/TimeMonotoneODEs/Further/Sharpness.lean) |
| [Proposition 1](uniqueness.md#starts-where-a-solution-arrives-from-below): at a start where a solution arrives from below, $f(\tau, \cdot) > 0$ at almost every level just below $\xi$; under (Z), (P) follows | proved | [`positiveBelowStart_of_arrives`, `PositiveBelowStart.blockedBelowAbove`, `uniqueness_of_arrives`](../lean/TimeMonotoneODEs/Uniqueness.lean) |
| [Proposition 2](ess-lim-sup.md#what-z-gives): (Z) holds exactly when every field with this zero path has unique solutions from every start where one of its solutions arrives from below | proved | [`zeroPath_eq_essLimsup_tfae`](../lean/TimeMonotoneODEs/Further/Sharpness.lean) |
| [Existence](uniqueness.md#statement) of a maximal solution within the bounds, and under (P) and (Z) there is only one | proved | [`exists_isMaximalSolution`, `IsMaximalSolution.eqOn`](../lean/TimeMonotoneODEs/Further/MaximalSolution.lean) |
| [Theorem 2](singular-limit.md#statement): the singular limit, first as bounds, then under (C) at each time and as graphs | proved | [`singularLimit_bounds`, `singularLimit_tendsto`, `singularLimit_graph`](../lean/TimeMonotoneODEs/SingularLimit.lean) |
| [Theorem 2′](singular-limit.md#c-is-sharp): (C) is sharp | proved | [`strictBarrierEqRightLim_iff`](../lean/TimeMonotoneODEs/Further/LimitSharpness.lean) |
| [Corollary](singular-limit.md#uniform-convergence): uniform convergence if the barrier is continuous, and of the inverses if it is strictly increasing | proved | [`singularLimit_uniform`, `singularLimit_firstTime`](../lean/TimeMonotoneODEs/Further/UniformLimit.lean) |
| [Corollary](fast-reversion.md#statement): the fast-reversion limit, for every continuous $w$ | proved | [`fastReversion`](../lean/TimeMonotoneODEs/Further/FastReversion.lean) |
| [Proposition 6](zero-path.md#zero-paths-are-the-upper-semicontinuous-functions): the zero paths are exactly the upper semicontinuous functions | proved | [`upperSemicontinuous_iff_exists_zeroPath`](../lean/TimeMonotoneODEs/Further/ZeroPath.lean) |
| [Theorem 3](arrival-test.md#the-test): a solution arrives at a point from below if and only if a slow curve does: one with slope at most $f$ | proved | [`arrivesFromBelow_iff_slowCurve`](../lean/TimeMonotoneODEs/Further/ArrivalTest.lean) |
| [Proposition 3](arrival-test.md#freeze-time): the test with time frozen | proved | [`ArrivesFromBelow.of_finiteClimb`, `ArrivesFromBelow.finiteClimb`](../lean/TimeMonotoneODEs/Further/ArrivalTest.lean) |
| [Proposition 4](arrival-test.md#a-simple-zero-path-a-parabola): the arrival test on zero paths compared with a parabola, with the exact constant | proved | [`ArrivesFromBelow.of_parabola`, `not_arrivesFromBelow_of_parabola`](../lean/TimeMonotoneODEs/Further/ParabolaTest.lean) |
| [Proposition 5](arrival-test.md#slow-and-fast-lines): every solution runs between slow and fast lines | proved | [`slowLines_last`, `fastLines_first`](../lean/TimeMonotoneODEs/Further/SlowFastLines.lean) |
| [Corollary](random-paths.md#brownian-zero-paths): on a Brownian zero path, solutions arrive in every interval of levels if $2\kappa\theta < \sigma^2$, and otherwise nowhere | proved | not yet |
| [Corollary](random-paths.md#rougher-and-smoother-paths): on a rougher zero path ($H < 1/2$), solutions arrive in every interval of levels for all parameters; on a smoother one, nowhere | proved | smoother: [`not_arrivesFromBelow_of_holderOnWith`](../lean/TimeMonotoneODEs/Further/ParabolaTest.lean) |
