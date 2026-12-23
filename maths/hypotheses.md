# Hypotheses

Notation is in [setting.md](setting.md). (Z), (P) and (B) read only the zero path: $f(t, x) > 0$ exactly when $t > \zeta(x)$. (C) also reads where $f < 0$. (Z) and (P) are stated with essential limits of $\zeta$, which ignore null sets of levels.

**(Z)** At every level $x$,

$$\zeta(x) = \mathrm{ess\ lim\ sup}_{y \to x} \zeta(y).$$

Since $\zeta$ is upper semicontinuous, the inequality $\ge$ always holds. So (Z) says: for every time $s < \zeta(x)$, the levels $y$ near $x$ with $f(s, y) \le 0$ have positive measure. It holds at every level where $\zeta$ is continuous from one side; for example, if each $f(\cdot, x)$ is strictly increasing, then $\zeta$ is continuous. Theorem 1 uses (Z) only at the levels $x > \xi$ with $\zeta(x) > \tau$. What (Z) means, with pictures: [ess-lim-sup.md](ess-lim-sup.md).

**(P)** The start is *blocked below*, and *blocked above* if $\tau < \zeta(\xi)$:

1. *blocked below:* $\mathrm{ess\ lim\ inf}_{y \uparrow \xi}\ (\zeta(y) - \tau)/(\xi - y) < \infty$: at enough levels just below $\xi$, the zero path is at most linearly later than $\tau$;
2. *blocked above:* $\mathrm{ess\ lim\ sup}_{y \downarrow \xi} \zeta(y) = \zeta(\xi)$: (Z) holds at $\xi$ from above.

"At enough levels" means on a set of positive measure in every interval $(\xi - \varepsilon, \xi)$. In terms of $f$, blocked below says that some line going down from the start has points arbitrarily close to it at which $f > 0$: for some $c \ge 0$, $f(\tau + cs, \xi - s) > 0$ for arbitrarily small $s > 0$. The two forms agree because the levels where $\zeta(y) < \tau + c(\xi - y)$ form an open set, as $\zeta$ is upper semicontinuous. Blocked above says: at every time $s < \zeta(\xi)$, $f(s, \cdot) \le 0$ on a set of positive measure in every interval $(\xi, \xi + \varepsilon)$.

Blocked above is stronger than (Z) at $\xi$. (Z) takes the upper limit over levels on both sides of $\xi$, so levels below $\xi$ can satisfy it alone; blocked above takes it over levels above $\xi$ only. In the example [without blocked above](examples.md), (Z) holds at $\xi = 0$ through levels below $0$, and a solution leaves upward.

Fix a zero path with (Z). The *viable* starts are those where $f > 0$ and those on the boundary of $\lbrace f \le 0 \rbrace$, the graph of $\zeta$ with its jumps filled in. (P) splits them sharply: from a viable start with (P), every time-monotone field with this zero path has a unique solution ([Theorem 1](uniqueness.md#statement)); from one without (P), some such field has two ([Theorem 1′](uniqueness.md#p-and-z-are-sharp)). At a start that is not viable, (P) fails: no point near it has $f > 0$.

(P) holds if $f(\tau, \xi) > 0$. Otherwise blocked below gives $f(\tau, \xi) = 0$, by continuity, so the start is on the boundary of $\lbrace f \le 0 \rbrace$, in one of two places:

- on the zero path, $\tau = \zeta(\xi)$, a solution leaves with slope $0$, and the line stops it from leaving downward;
- before the zero path, $\tau < \zeta(\xi)$, the field vanishes on the level $\xi$ until $\zeta(\xi)$, so a solution may wait there, as under a flat part of the barrier. The line stops it from leaving downward, and blocked above stops it from leaving upward, as (Z) does at the levels above $\xi$.

In the [uniqueness figure](../figures/uniqueness.svg), (P) holds at $(1.5, 1)$, under a flat part of the barrier. Blocked below fails on the top edge of each shaded strip above the level $2$, before its right end; blocked above fails on the needle at the level $4$, before time $7$.

If $f(\tau, \cdot) > 0$ at almost every level just below $\xi$, then $\zeta < \tau$ there, so blocked below holds, and (Z) at $\xi$ gives blocked above. So, under (Z), (P) holds at every start where a solution arrives from below ([Proposition 1](uniqueness.md#starts-where-a-solution-arrives-from-below)). The classes of starts are ordered [below](#starting-points).

**(B)** The barrier is finite: $\overline{\varphi}(t) < \infty$ for every $t \ge \tau$. Only the existence of a global solution uses (B).

**(C)** The strict barrier is the right-continuous version of the barrier. Only the singular limit uses (C); it is stated and discussed [there](singular-limit.md#statement).

More examples, and what fails without each hypothesis: [examples.md](examples.md).

## Starting points

At a start where a solution arrives from below, (Z) alone gives uniqueness ([Proposition 2](ess-lim-sup.md#what-z-gives)). A start may instead be given with no past, as in the [motivating example](motivating-example.md#a-start-with-no-past) with $v = 0$; then (P) decides.

Fix a time-monotone field with (Z). Each class of starts below is contained in the next, and is strictly smaller:

1. the starts where $f(\tau, \xi) > 0$;
2. the starts where a solution arrives from below;
3. the starts where $f(\tau, \cdot) > 0$ at almost every level just below $\xi$;
4. the starts with (P);
5. the viable starts.

Class 1 is in class 2: continue a solution back in time. Class 2 is in class 3 by [Proposition 1](uniqueness.md#starts-where-a-solution-arrives-from-below), and class 3 is in class 4, as shown above; both are proved in Lean. These examples show that each is strictly smaller than the next:

- $f(t, x) = ((1 - x)^+)^{1/2} + (t - 2)^+$ satisfies (Z), as $\zeta = 2$ at and above the level $1$. Its solution $1 - (1 - t/2)^2$ arrives at $(2, 1)$ from below, and $f(2, 1) = 0$.
- $f(t, x) = t - x$ has $f(0, y) = -y > 0$ below $0$, but the solution through $(0, 0)$ arrives from above ([uniqueness.md](uniqueness.md#starts-where-a-solution-arrives-from-below)).
- In the motivating example with $v = 0$, for almost every path, $f(0, \cdot) < 0$ on a set of positive measure in every interval $(-\delta, 0)$, and (P) holds.
- In the example [without blocked below](examples.md), $(0, 0)$ is on the zero path, so it is viable, and (P) fails.

Positivity in class 3 holds only almost everywhere, even at a start where a solution arrives. Let $C := \lbrace 0 \rbrace \cup \lbrace -1/n : n \ge 1 \rbrace$. For $x' = \mathrm{dist}(x, C)^{1/3}$, a solution from $(0, -2)$ crosses each level of $C$, where the field vanishes, and comes to $0$ at a finite time $\tau$, as $\sum_n n^{-4/3} < \infty$. Now let $f(t, x) := \mathrm{dist}(x, C)^{1/3} + (t - \tau)^+$. Then $\zeta \le \tau$ at every level, so (Z) holds wherever Theorem 1 uses it, and (P) holds at $(\tau, 0)$, a start where a solution arrives from below; but $f(\tau, \cdot)$ vanishes at levels just below $0$.

Another condition at the start also gives uniqueness: $f(\tau, \cdot) \ge 0$ on a set of positive measure in every interval $(\xi - \delta, \xi)$, with blocked above. Step 3 of the proof then uses Sard's theorem, as Step 4 does. This condition does not read the zero path alone.

## In Lean

The definitions are in [Defs.lean](../lean/TimeMonotoneODEs/Defs.lean): `BlockedBelowAbove` is (P), `ZeroPathEqEssLimsup` is (Z), `FiniteBarrier` is (B), and `StrictBarrierEqRightLim` is (C). Where Lean differs in form:

- `∃ᶠ s in 𝓝[>] 0` reads: for arbitrarily small $s > 0$. The zero path is compared with times in `EReal`.
- `essLimsup` is the upper limit along `𝓝[≠] x ⊓ ae volume`: near $x$, not at $x$, ignoring null sets.
- `ZeroPathEqEssLimsup` states (Z) only at the levels $x > \xi$ with $\zeta(x) > \tau$, the levels Theorem 1 uses.
- `BlockedBelowAbove` states both parts in terms of $f$, as above.
- `PositiveBelowStart`, the conclusion of Proposition 1, reads: $f(\tau, x) > 0$ for almost every $x < \xi$ close enough to $\xi$ (`positiveBelowStart_iff`).
