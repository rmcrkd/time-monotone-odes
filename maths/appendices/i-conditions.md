# How (Z) and (C) are related

Result 1 assumes (Z), and Result 2 assumes (C). They look different: (Z) is about the zero path alone, at every level, while (C) is about the sign of the field at the barrier of one start. This file shows what they have in common: each of them gives uniqueness from a start of Theorem 1, through a third condition that is weaker than both. Notation is in [1-setting.md](../1-setting.md), and (C) is in [3-singular-limit.md](../3-singular-limit.md#statement).

## A condition at one start

A solution from $(\tau, \xi)$ rises through the levels from $\xi$ up. So what matters to it is not $\zeta$ at each level, but how late $\zeta$ has been so far:

**(M)** For every level $x > \xi$ with $\sup_{[\xi, x)} \zeta > \tau$,

$$\sup_{[\xi, x)} \zeta = \mathrm{ess\ sup}_{[\xi, x)}\ \zeta.$$

The essential supremum ignores null sets of levels. So (M) says that $\zeta$ never comes to a new maximum on a null set of levels alone.

**Proposition 10.** Let $f$ be time-monotone with the zero path $\zeta$.

1. From a start of Theorem 1, (Z) gives (M). From every start, (C) gives (M).
2. From a start of Theorem 1, (M) gives uniqueness.
3. (M) is sharp: if it fails at a start, some time-monotone field with the zero path $\zeta$ has two different solutions from that start.
4. (Z) holds if and only if (M) holds from every start where $f > 0$. So if (C) holds from every such start, (Z) holds.

*Status:* proved in Lean ([statement](#in-lean)).

## What this says

- **From one start, neither condition gives the other.** (C) reads $f$ only at the barrier, so (Z) can fail at a level below the start, or at one that an earlier level hides. For example, $f(t, x) = \max(t, |x|)$ has (C) from $(0, 1)$, where the barrier is infinite, but (Z) fails at the level $0$. And (Z) does not read where $f < 0$: the first example after [Theorem 2′](../3-singular-limit.md#c-is-sharp) has (Z), but not (C).
- **From all starts together, (C) is the stronger condition,** by part 4. It is strictly stronger, by the same example.
- **(C) does more than uniqueness needs.** A solution is stopped by levels where $f = 0$, if they have positive measure. The singular limit needs levels where $f < 0$, as a small change of the field can make $f = 0$ positive. A field with $f \ge 0$ can have (Z), but it has (C) only if its barrier is infinite after the time $\tau$.
- **If each $f(\cdot, x)$ is strictly increasing, both hold,** as in the [fast-reversion limit](../4-fast-reversion.md).

*Status:* both examples are proved in Lean ([statement](#in-lean)).

## Proof

(M) has an equivalent form. Call a level $y$ blocked at the time $s$ if $f(s, y) \le 0$, and open if not. (M) says: if a level $y \ge \xi$ is blocked until after a time $s \ge \tau$, then the levels blocked at the time $s$ have positive measure in $(\xi, x)$, for every $x > y$.

*Part 1, (Z).* If $y > \xi$, this is (Z) at $y$. Let $y = \xi$. If $f(\tau, \xi) > 0$, the level $\xi$ is not blocked after $\tau$. If a solution arrives at the start, almost every level just below $\xi$ is open at the time $\tau$ ([Proposition 1](c-other-starts.md#which-starts-have-p)), so (Z) at $\xi$ gives blocked levels just above it.

*Part 1, (C).* Let $s < s' < \zeta(y)$. Then $f(s', y) \le 0$, so $\overline{\varphi}(s+) \le \overline{\varphi}(s') \le y$. By (C), $\overline\varphi^\ast(s) \le y < x$, so $f(s, \cdot) < 0$ at some level of $[\xi, x)$, and by continuity at every level near it.

*Part 2.* Suppose that a solution $\varphi$ is above a level $y \ge \xi$ that is still blocked at the time $t$. At some earlier time $m$ it was already above $y$, and it had passed almost every level of $(\xi, \varphi(m))$ at a point where $f > 0$ ([2-uniqueness.md](../2-uniqueness.md#proof), Step 4). By (N), these levels are open at the time $m$, against (M). So every solution is within the bounds, where solutions are unique (Step 2 there).

*Part 3.* If (M) fails, a level $y \ge \xi$ is blocked until after a time $s \ge \tau$ at which almost every level of $(\xi, x)$ is open, for some $x > y$. Take the field $g$ in the proof of [Theorem 1′](../2-uniqueness.md#z-is-sharp), with the term in $h$ multiplied by a large constant. Then one solution from $(\tau, \xi)$ passes the level $y$ before the time $\zeta(y)$, and another stays at or below it.

*Part 4.* One direction is part 1. For the other, let (Z) fail at a level $x$, and let $\tau$ be between the essential upper limit of $\zeta$ at $x$ and $\zeta(x)$. Almost every level near $x$ is open at the time $\tau$. From one of them just below $x$, (M) fails. ∎

## In Lean

- [Conditions.lean](../../lean/TimeMonotoneODEs/Appendices/Conditions.lean): `SupEqEssSup` is (M), and `supEqEssSup_iff` its second form. Part 1 is `ZeroPathEqEssLimsup.supEqEssSup` and `StrictBarrierEqRightLim.supEqEssSup`; part 2 is `uniqueness_of_supEqEssSup`, and `uniqueness_of_strictBarrier` is the case of (C); part 4 is `zeroPathEqEssLimsup_iff_supEqEssSup` and `zeroPathEqEssLimsup_of_strictBarrier`. The example is `exists_strictBarrier_not_zeroPathEqEssLimsup`.
- [Sharpness.lean](../../lean/TimeMonotoneODEs/Appendices/Sharpness.lean): `sharpness_of_not_supEqEssSup` is part 3.
- [LimitExamples.lean](../../lean/TimeMonotoneODEs/Appendices/LimitExamples.lean): `exists_two_limits` is the example with (Z), but not (C).
