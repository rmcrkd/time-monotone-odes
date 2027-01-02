# Other starts

Result 1 is about starts where $f > 0$, or where a solution arrives from below; there, (Z) is enough. This appendix is about all starts. It gives a condition at the start, (P), under which solutions are unique, and which is sharp. Notation, and (Z), are in [1-setting.md](../1-setting.md).

## The condition (P)

**(P)** The start is *blocked below*, and *blocked above* if $\tau < \zeta(\xi)$:

1. *blocked below:* $\mathrm{ess\ lim\ inf}_{y \uparrow \xi}\ (\zeta(y) - \tau)/(\xi - y) < \infty$: at enough levels just below $\xi$, the zero path is at most linearly later than $\tau$;
2. *blocked above:* $\mathrm{ess\ lim\ sup}_{y \downarrow \xi} \zeta(y) = \zeta(\xi)$: (Z) holds at $\xi$ from above.

"At enough levels" means on a set of positive measure in every interval $(\xi - \varepsilon, \xi)$. In terms of $f$, blocked below says that some line going down from the start has points arbitrarily close to it at which $f > 0$: for some $c \ge 0$, $f(\tau + cs, \xi - s) > 0$ for arbitrarily small $s > 0$. The two forms agree because the levels where $\zeta(y) < \tau + c(\xi - y)$ form an open set, as $\zeta$ is upper semicontinuous (in Lean, `blockedBelowAbove_iff`). Blocked above says: at every time $s < \zeta(\xi)$, $f(s, \cdot) \le 0$ on a set of positive measure in every interval $(\xi, \xi + \varepsilon)$.

Blocked above is stronger than (Z) at $\xi$. (Z) takes the upper limit over levels on both sides of $\xi$, so levels below $\xi$ can satisfy it alone; blocked above takes it over levels above $\xi$ only. In the example [without blocked above](d-examples.md#each-hypothesis-is-needed), (Z) holds at $\xi = 0$ through levels below $0$, and a solution leaves upward.

(P) holds if $f(\tau, \xi) > 0$. Otherwise blocked below gives $f(\tau, \xi) = 0$, by continuity, so the start is on the boundary of $\lbrace f \le 0 \rbrace$, in one of two places:

- on the zero path, $\tau = \zeta(\xi)$, a solution leaves with slope $0$, and the line stops it from leaving downward;
- before the zero path, $\tau < \zeta(\xi)$, the field vanishes on the level $\xi$ until $\zeta(\xi)$, so a solution may stay there, as under a flat part of the barrier. The line stops it from leaving downward, and blocked above stops it from leaving upward, as (Z) does at the levels above $\xi$.

In the [uniqueness figure](../../figures/uniqueness.svg), (P) holds at $(1.5, 1)$, under a flat part of the barrier. Blocked below fails on the top edge of each shaded strip above the level $2$, before its right end; blocked above fails on the needle at the level $4$, before time $7$.

## Uniqueness, and sharpness

**Theorem 4.** Let $\zeta$ be the zero path of a time-monotone field, with (Z).

1. From a start with (P), every time-monotone field with zero path $\zeta$ has a unique solution: any two agree wherever both are defined. It stays within the bounds and is non-decreasing.
2. From a start without (P), some time-monotone field with zero path $\zeta$ has two different solutions. This part does not need (Z).

*Status:* proved in Lean ([statement](#in-lean)).

*Proof of part 1.* In the [proof of Theorem 1](../2-uniqueness.md#proof), only Step 3 and, in Step 4, the level $y = \xi$ use $f(\tau, \xi) > 0$.

*Step 3.* Suppose $\varphi(t_1) < \xi$. By blocked below and continuity, $f(\tau, \xi) \ge 0$, so $\varphi'(\tau) \ge 0$, and $\varphi(t) > \xi - (t - \tau)/(c + 1)$ for $t$ close to $\tau$. For a level $y \in (\varphi(t_1), \xi)$, let $u$ be the first time with $\varphi(u) = y$. Then $\varphi > y$ before $u$, so $\varphi'(u) \le 0$ and $f(u, y) \le 0$. For all $y$ close to $\xi$, $u - \tau > c(\xi - y)$: by the bound above if $u$ is close to $\tau$, and trivially otherwise. By (N), $f(\tau + c(\xi - y), y) \le f(u, y) \le 0$. This contradicts blocked below.

*Step 4, at $y = \xi$.* As there, $\zeta < m < t_1 \le \zeta(\xi)$ at almost every level of $(\xi, \varphi(m))$. This contradicts blocked above. ∎

*Proof of part 2.* Let $H$ and $D$ be as in the [proof of Theorem 1′](../2-uniqueness.md#z-is-sharp).

*If blocked below fails*, then below each line going down from the start, $f \le 0$ near the start: for each $n \ge 0$ there is $r_n > 0$ with $f(\tau + 2^{n+2} y, \xi - y) \le 0$ for $0 < y < r_n$. We build a path that falls from $\xi$ with slope $0$ at $\tau$, inside $H$.

*The path.* Let $\delta_n := \min(2^{-n}, r_{n+1}/4)$, let $e(u) := \sum_{n \ge 0} 2^{-n} \min(1, |u|/\delta_n)$, and let $Y(u) := \int_0^u e$. The function $e$ is continuous and at most $2$; it vanishes only at $0$, it does not decrease in $|u|$, and $e(u) \ge 2^{-n}$ if $|u| \ge \delta_n$. So $Y$ is an increasing $\mathrm{C}^1$ bijection of $\mathbb{R}$. We claim that

$$f(\tau + 2v, \xi - Y(v)) \le 0 \quad \text{if } v > 0 \text{ and } Y(v) < \delta_0.$$

Let $n$ be the first index with $\delta_n \le v/2$. Then $Y(v) \ge \tfrac v2 e(\tfrac v2) \ge 2^{-n-1} v$, so $2v \le 2^{n+2} Y(v)$. As $Y(v) < \delta_0$, $n \ge 1$. So $v/2 < \delta_{n-1} \le r_n/4$, and $Y(v) \le 2v < r_n$. The claim follows by (N).

*The field.* With $y := \xi - x$ for the depth below the start, let

$$g(t, x) := D(t, x) - e\Big(\big(\min(2 Y^{-1}(y), \delta_0 - y) - (t - \tau)^+\big)^+\Big).$$

It is time-monotone. Where the argument of $e$ is positive, $0 < y < \delta_0$ and $t < \tau + 2Y^{-1}(y)$, so $f(t, x) \le 0$ by the claim. So $g \le 0$ exactly on $H$, and the zero path of $g$ is $\zeta$. On the path $\varphi(t) := \xi - Y(t - \tau)$, for $\tau \le t \le \tau + \delta_0/4$, the argument is $t - \tau$; so $\varphi'(t) = -e(t - \tau) = g(t, \varphi(t))$, and $\varphi$ is a solution that falls below $\xi$ at once. On the level $\xi$, $g = D \ge 0$. So a solution of $x' = g(t, \max(x, \xi))$ from $(\tau, \xi)$, which exists by Peano's theorem, stays at or above $\xi$ and solves $x' = g$. It differs from $\varphi$.

*If blocked above fails*, then $\tau < \zeta(\xi)$, and there are a time $s_0 \in (\tau, \zeta(\xi))$ and an $\varepsilon > 0$ with $\zeta < s_0$ at almost every level of $(\xi, \xi + \varepsilon)$. Take $g$ as in the proof of Theorem 1′, with $1/h$ integrable on $[\xi, \xi + \varepsilon/2]$. As $g = 0$ on the level $\xi$ until $\zeta(\xi)$, the constant $\xi$ is a solution. A second one stays at $\xi$ until $s_0$, and then follows the largest solution of $x' = g$ from $(s_0, \xi)$, which leaves $\xi$ at once, as there. ∎

## Which starts have (P)

**Proposition 1.** If a solution arrives at $(\tau, \xi)$ from below, then $f(\tau, \cdot) > 0$ at almost every level just below $\xi$.

*Status:* proved in Lean ([statement](#in-lean)).

*Proof.* Let $y \in (x_0, \xi)$ with $f(\tau, y) \le 0$, and let $u$ be the first time with $\varphi(u) = y$. The solution arrives from below, so $\varphi'(u) \ge 0$; by (N), $0 \le f(u, y) \le f(\tau, y) \le 0$. So $y$ is a critical value of $\varphi$, and these form a null set (Sard's theorem in one dimension). So $f(\tau, \cdot) > 0$ at almost every level of $(x_0, \xi)$. ∎

If $f(\tau, \cdot) > 0$ at almost every level just below $\xi$, then $\zeta < \tau$ there, so blocked below holds, and (Z) at $\xi$ gives blocked above. So, for a field with (Z), each class of starts below is contained in the next. The example in each class is not in the one before, so they are all different. The *viable* starts are those where $f > 0$ and those on the boundary of $\lbrace f \le 0 \rbrace$, the graph of $\zeta$ with its jumps filled in; at any other start, (P) fails, as no point near it has $f > 0$.

1. The starts where $f(\tau, \xi) > 0$. A solution arrives at each: continue one back in time.
2. The starts where a solution arrives from below. For $f(t, x) = t + 3\sqrt{(-x)^+}$, the solution $-t^2$ arrives at $(0, 0)$ from below, and $f(0, 0) = 0$.
3. The starts where $f(\tau, \cdot) > 0$ at almost every level just below $\xi$. For $f(t, x) = t - x$, $(0, 0)$ is one, but no solution arrives there from below; the one through it comes from above.
4. The starts with (P). For $f(t, x) = t + x \sin(1/x)$ at $x < 0$, and $f(t, x) = t$ at $x \ge 0$, (P) holds at $(0, 0)$, as $f(0, \cdot) > 0$ at levels arbitrarily close below $0$; but $f(0, \cdot) < 0$ at others, on intervals.
5. The viable starts. In the example [without blocked below](d-examples.md#each-hypothesis-is-needed), $(0, 0)$ is on the zero path, and (P) fails.

These fields are strictly increasing in time, so they satisfy (Z).

*Status:* the inclusions and the examples are proved in Lean ([statement](#in-lean)).

## In Lean

- [Starts.lean](../../lean/TimeMonotoneODEs/Appendices/Starts.lean): `BlockedBelowAbove` is (P), with its parts `BlockedBelow` and `BlockedAbove` stated in terms of $f$, as above; `∃ᶠ s in 𝓝[>] 0` reads: for arbitrarily small $s > 0$. `BlockedZeroPath` is (P) in terms of $\zeta$, and `blockedBelowAbove_iff` says that the two agree. `uniqueness_of_blocked` is part 1 of Theorem 4, with `IsSolution.withinBounds` and `monotoneOn_of_withinBounds` for its second sentence. `positiveBelowStart_of_arrives` is Proposition 1, and `PositiveBelowStart.blockedBelowAbove` gives (P) from its conclusion.
- [Sharpness.lean](../../lean/TimeMonotoneODEs/Appendices/Sharpness.lean): `sharpness_start` is part 2 of Theorem 4.
- [StartExamples.lean](../../lean/TimeMonotoneODEs/Appendices/StartExamples.lean): the examples of the classes, `Viable`, and `BlockedBelowAbove.viable`, the last inclusion.
