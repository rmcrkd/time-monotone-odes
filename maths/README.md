# Mathematics

Statements and proofs on paper, with figures. Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md).

| File | Contents |
| --- | --- |
| [setting.md](setting.md) | the field, solutions, the zero path and the barrier |
| [hypotheses.md](hypotheses.md) | the hypotheses (P), (Z) and (B) |
| [ess-lim-sup.md](ess-lim-sup.md) | (Z): what it means, in pictures, what it gives, and where it appears elsewhere |
| [uniqueness.md](uniqueness.md) | Result 1, forward uniqueness, and its sharpness |
| [starting-points.md](starting-points.md) | which starts give uniqueness, and which are reached |
| [singular-limit.md](singular-limit.md) | Result 2, the singular limit, also for moving fields |
| [examples.md](examples.md) | examples and counterexamples |
| [motivating-example.md](motivating-example.md) | the motivating example, and which of its starts have a real past |
| [fast-reversion.md](fast-reversion.md) | the fast-reversion limit as a corollary |
| [open-questions.md](open-questions.md) | open questions |
| [literature.md](literature.md) | prior work and connections |

## Results

| Result | Paper | Lean |
| --- | --- | --- |
| [Theorem 1](uniqueness.md#statement): forward uniqueness, and the solution is non-decreasing | proved | [`uniqueness`](../lean/TimeMonotoneODEs/Uniqueness.lean) |
| [Theorem 1′](uniqueness.md#p-and-z-are-sharp), part 1: (Z) is sharp | proved | [`sharpness`](../lean/TimeMonotoneODEs/Sharpness.lean) |
| [Theorem 1′](uniqueness.md#p-and-z-are-sharp), part 2: (P) is sharp | proved | not yet |
| [Proposition 1](uniqueness.md#starts-reached-from-below): at a start reached from below, $f(\tau, \cdot) > 0$ at almost every level just below $\xi$; under (Z), (P) follows | proved | [`positiveBelowStart_of_reaches`, `PositiveBelowStart.blockedBelowAbove`, `uniqueness_of_reaches`](../lean/TimeMonotoneODEs/Uniqueness.lean) |
| [Proposition 2](starting-points.md#which-starts-are-reached): which starts a solution reaches from below | proved, not yet checked | not yet |
| [Proposition 3](ess-lim-sup.md#what-z-gives): (Z) holds exactly when every field with this zero path has unique solutions from every start that it reaches from below | proved | in Lean except one step, which needs Peano's theorem |
| [Proposition 4](motivating-example.md#which-starts-on-the-zero-path-are-reached): which starts on the zero path are reached, for fields $a(t - \zeta(x))$ | proved, not yet checked | not yet |
| Existence of solutions (Peano) | classical | waits for Peano's theorem in Mathlib ([PR #42148](https://github.com/leanprover-community/mathlib4/pull/42148)) |
| [Theorem 2](singular-limit.md#statement): the singular limit, pointwise and in Hausdorff distance | proved | [`singularLimit_pointwise`, `singularLimit_hausdorff`](../lean/TimeMonotoneODEs/SingularLimit.lean) |
| [Theorem 2′](singular-limit.md#moving-fields): the same for moving fields | proved | not yet |
| [Corollary](fast-reversion.md#statement): the fast-reversion limit, for every continuous $w$ | proved | not yet |
