# The zero path

Notation is in [1-setting.md](../1-setting.md). Both results read a field mainly through its zero path

$$\zeta(x) := \sup\lbrace t : f(t, x) \le 0 \rbrace \in [-\infty, \infty].$$

This file says what time-monotonicity alone gives for $\zeta$, and what is left for a hypothesis to add.

## One time for each level

Fix a level $x$. As $f(\cdot, x)$ is non-decreasing, it can become positive only once, and then it stays positive. The time at which this happens is $\zeta(x)$. By continuity $f$ is not yet positive at that time, so

$$f(t, x) > 0 \quad \text{exactly when} \quad t > \zeta(x).$$

So the level $x$ is *blocked* up to and including the time $\zeta(x)$, and *open* after it. If $\zeta(x) = -\infty$, it is always open; if $\zeta(x) = \infty$, always blocked. The zero path keeps the sign of $f$, positive or not, and forgets its size: $f$ and $f^3$ have the same zero path. It also forgets where $f$ is zero and where negative. That is what the strict zero path adds: $f(t, x) < 0$ exactly when $t < \zeta^\ast(x)$.

## Zero paths are the upper semicontinuous functions

**Proposition 6.** The zero path of a time-monotone field is upper semicontinuous:

$$\limsup_{y \to x} \zeta(y) \le \zeta(x) \quad \text{at every level } x.$$

Conversely, every upper semicontinuous $\zeta : \mathbb{R} \to [-\infty, \infty]$ is the zero path of some time-monotone field.

*Status:* proved in Lean ([statement](#in-lean)).

*Proof.* If $t > \zeta(x)$, then $f(t, x) > 0$. By continuity $f(t, y) > 0$ for all $y$ near $x$, so $\zeta(y) < t$ there. Conversely, let $K$ be the hypograph of $\zeta$, the set where $t \le \zeta(x)$. It is closed. If it is empty, take $f = 1$. If not, take for $f(t, x)$ the distance from $(t, x)$ to $K$. It is zero exactly on $K$, and it is non-decreasing in time, because $K$ contains every earlier point at the same level. ∎

<p align="center"><img alt="Left: a zero path with a jump and a removable discontinuity, both allowed. Middle: one level open among blocked ones, impossible. Right: the running maximum of the zero path is the barrier" src="../../figures/zero_path.svg"></p>

In words: a level cannot open alone. If it is open, all levels near it are open too. But a level can stay blocked alone, when almost every level near it has opened. So $\zeta$ can have a removable discontinuity, with its larger value at the level itself. At a jump, $\zeta$ takes the larger value. As the converse holds, time-monotonicity gives nothing more about $\zeta$.

## The barrier is its running maximum, read as a function of time

The barrier is above a level $x \ge \xi$ at the time $t$ exactly when every level from $\xi$ to $x$ is open:

$$x < \overline{\varphi}(t) \quad \text{exactly when} \quad \max_{[\xi, x]} \zeta < t.$$

The maximum exists, as $\zeta$ is upper semicontinuous. So the barrier and the running maximum of $\zeta$ are inverse to each other (right panel). Where the running maximum is constant, the barrier jumps; where it jumps, the barrier is constant. The barrier first comes to the level $x$ at the time

$$\overline{\varphi}^{-1}(x) := \inf\lbrace t \ge \tau : \overline{\varphi}(t) \ge x \rbrace = \max\Big(\tau,\ \sup_{[\xi, x)} \zeta\Big).$$

In the same way, the strict barrier comes from $\zeta^\ast$: for $x > \xi$, $\overline\varphi^\ast(t) < x$ exactly when $t < \sup_{[\xi, x)} \zeta^\ast$.

*Status:* proved in Lean ([statement](#in-lean)).

## Fields that are strictly increasing in time

If each $f(\cdot, x)$ is strictly increasing, then $f < 0$ before the time $\zeta(x)$, so $\zeta^\ast = \zeta$. The argument above also holds with the signs exchanged, so $\zeta$ is continuous. Then all three quantities of the [chain](../1-setting.md#the-hypotheses-z-and-c) are equal, and (Z) and (C) hold. If also $f(t, \xi) > 0$ for $t > \tau$, the barrier is strictly increasing as long as it is finite. The [motivating example](../4-fast-reversion.md) is of this kind.

*Status:* proved in Lean ([statement](#in-lean)).

## What (Z) adds

Upper semicontinuity bounds $\zeta$ near $x$ from above by $\zeta(x)$. Lower semicontinuity bounds it from below, and with it $\zeta$ would be continuous. (Z) asks for much less than that:

| At the level $x$ | Says | |
| --- | --- | --- |
| upper semicontinuous | $\limsup_{y \to x} \zeta(y) \le \zeta(x)$ | always true |
| lower semicontinuous | $\liminf_{y \to x} \zeta(y) \ge \zeta(x)$ | not assumed |
| (Z) | $\mathrm{ess\ lim\ sup}_{y \to x}\ \zeta(y) \ge \zeta(x)$ | the hypothesis of Result 1, and one of the two of Result 2 |

Lower semicontinuity says that all levels near $x$ stay blocked almost until $\zeta(x)$. (Z) says that enough of them do: a set of positive measure, in every interval around $x$. So (Z) allows jumps and oscillations, and forbids only a level that stays blocked for some time after almost every level near it has opened. It holds wherever $\zeta$ is continuous from one side (proved in Lean).

What (Z) means, and why it is the right condition: [b-ess-lim-sup.md](b-ess-lim-sup.md).

## In Lean

In [Basic.lean](../../lean/TimeMonotoneODEs/Basic.lean): `zeroPath_lt_iff` (one time for each level) and `upperSemicontinuous_zeroPath`. In [ZeroPath.lean](../../lean/TimeMonotoneODEs/Appendices/ZeroPath.lean): `upperSemicontinuous_iff_exists_zeroPath` (Proposition 6), `lt_barrier_iff` (the barrier and the running maximum; the formula for $\overline{\varphi}^{-1}$ is `coe_firstTime_barrier` in [UniformLimit.lean](../../lean/TimeMonotoneODEs/Appendices/UniformLimit.lean)), `eq_essLimsup_of_tendsto` ((Z) where $\zeta$ is continuous from one side), `strictBarrier_lt_iff` (the strict barrier), and, for fields strictly increasing in time (`StrictInTime`), `StrictInTime.strictZeroPath_eq`, `StrictInTime.continuous_zeroPath`, `StrictInTime.zeroPathEqEssLimsup`, `StrictInTime.essLimsupEqLimsupStrict` and `StrictInTime.strictMonoOn_barrier`.
