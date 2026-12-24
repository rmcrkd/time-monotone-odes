# Result 1: forward uniqueness

Notation is in [1-setting.md](1-setting.md), and the hypotheses in [2-hypotheses.md](2-hypotheses.md).

## Statement

**Theorem 1.** Let $f$ be time-monotone with (Z), and let (P) hold at the start. Then every solution stays within the bounds, any two solutions agree wherever both are defined, and every solution is non-decreasing.

*Status:* proved in Lean ([statement](#in-lean); [axioms, as checked in CI](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml)).

<p align="center"><img alt="One field with four marked levels" src="../figures/uniqueness.svg"></p>

One field, with four marked levels. At a step, at an oscillation and at a spike of $\zeta$, (Z) holds: the solution waits on the barrier or passes, and it is unique. At the cusp, $\zeta(4)$ exceeds its essential upper limit, so (Z) fails, and a second solution leaves the bounds.

Solutions exist: from every start with $f(\tau, \xi) \ge 0$ there is a maximal solution within the bounds, the smallest one; it may blow up, but not before the barrier is infinite. Under (P) and (Z) it is the only maximal solution. *Status:* proved in Lean ([statement](#in-lean)), with a proof of Peano's theorem for scalar equations, which Mathlib does not have yet.

The field can vanish along the solution: at every time when the solution stands still, $f = 0$ there. Classical criteria (Lipschitz, Osgood, Kamke) control $f$ near the solution in $x$. Here $f$ has no regularity in $x$. The hypotheses read only where $f$ vanishes.

## (P) and (Z) are sharp

**Theorem 1′.** Let $\zeta$ be the zero path of a time-monotone field.

1. If (Z) fails at a level $x$, then some time-monotone field with zero path $\zeta$ has two different solutions from a start below $x$ at which (P) holds.
2. If (P) fails at a start, then some time-monotone field with zero path $\zeta$ has two different solutions from it.

*Status:* proved in Lean ([statement](#in-lean); [axioms, as checked in CI](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml)).

With Theorem 1, part 2 says: for a zero path with (Z), the starts from which every time-monotone field with that zero path has a unique solution are exactly those with (P). Neither hypothesis is necessary for a given field: see [c-examples.md](c-examples.md).

*Proof of part 2.* Let $H := \lbrace f \le 0 \rbrace = \lbrace (t, x) : t \le \zeta(x) \rbrace$, which is closed; with each point it contains every earlier point at the same level. So $D(t, x) := \min(1, \mathrm{dist}((t, x), H))$ is continuous and non-decreasing in time, and it vanishes exactly on $H$.

*If blocked below fails*, then below each line going down from the start, $f \le 0$ near the start: for each $n \ge 0$ there is $r_n > 0$ with $f(\tau + 2^{n+2} y, \xi - y) \le 0$ for $0 < y < r_n$. We build a path that falls from $\xi$ with slope $0$ at $\tau$, inside $H$.

*The path.* Let $\delta_n := \min(2^{-n}, r_{n+1}/4)$, let $e(u) := \sum_{n \ge 0} 2^{-n} \min(1, |u|/\delta_n)$, and let $Y(u) := \int_0^u e$. The function $e$ is continuous and at most $2$; it vanishes only at $0$, it does not decrease in $|u|$, and $e(u) \ge 2^{-n}$ if $|u| \ge \delta_n$. So $Y$ is an increasing $C^1$ bijection of $\mathbb{R}$. We claim that

$$f(\tau + 2v, \xi - Y(v)) \le 0 \quad \text{if } v > 0 \text{ and } Y(v) < \delta_0.$$

Let $n$ be the first index with $\delta_n \le v/2$. Then $Y(v) \ge \tfrac v2 e(\tfrac v2) \ge 2^{-n-1} v$, so $2v \le 2^{n+2} Y(v)$. As $Y(v) < \delta_0$, $n \ge 1$. So $v/2 < \delta_{n-1} \le r_n/4$, and $Y(v) \le 2v < r_n$. The claim follows by (N).

*The field.* With $y := \xi - x$ for the depth below the start, let

$$g(t, x) := D(t, x) - e\Big(\big(\min(2 Y^{-1}(y), \delta_0 - y) - (t - \tau)^+\big)^+\Big).$$

It is time-monotone. Where the argument of $e$ is positive, $0 < y < \delta_0$ and $t < \tau + 2Y^{-1}(y)$, so $f(t, x) \le 0$ by the claim. So $g \le 0$ exactly on $H$, and the zero path of $g$ is $\zeta$. On the path $\varphi(t) := \xi - Y(t - \tau)$, for $\tau \le t \le \tau + \delta_0/4$, the argument is $t - \tau$; so $\varphi'(t) = -e(t - \tau) = g(t, \varphi(t))$, and $\varphi$ is a solution that falls below $\xi$ at once. On the level $\xi$, $g = D \ge 0$. So a solution of $x' = g(t, \max(x, \xi))$ from $(\tau, \xi)$, which exists by Peano's theorem, stays at or above $\xi$ and solves $x' = g$. It differs from $\varphi$.

*If blocked above fails*, then $\tau < \zeta(\xi)$ and $\mathrm{ess\ lim\ sup}_{y \downarrow \xi} \zeta(y) < \zeta(\xi)$. So there are a time $s_0 \in (\tau, \zeta(\xi))$ and an $\varepsilon > 0$ with $\zeta < s_0$, that is $f(s_0, \cdot) > 0$, at almost every level of $(\xi, \xi + \varepsilon)$. The set $B := \lbrace \zeta \ge s_0 \rbrace$ is closed, contains $\xi$, and is null in $[\xi, \xi + \varepsilon/2]$. Take a continuous $h \ge 0$ that vanishes exactly on $B$, with $1/h$ integrable on $[\xi, \xi + \varepsilon/2]$ (Lean builds one, `profile`). Let

$$g(t, x) := \max\big(D(t, x),\ \min(1, (t - s_0)^+)\  h(x)\big).$$

It is time-monotone and non-negative, and it vanishes exactly on $H$: at a point of $H$ with $t > s_0$, $\zeta(x) > s_0$, so $h(x) = 0$. So its zero path is $\zeta$. As $g = 0$ on the level $\xi$ until $\zeta(\xi)$, the constant $\xi$ is a solution. With $G(x) := \int_\xi^x dy/h(y)$, finite near $\xi$, the path $w(t) := G^{-1}\big(\int_{s_0}^t \min(1, (r - s_0)^+)\  dr\big)$ solves $w' = \min(1, (t - s_0)^+)\  h(w)$ and leaves $\xi$ at $s_0$, as for autonomous equations ([Fjordholm 2018](#fjordholm2018sharp)). As $g \ge \min(1, (t - s_0)^+)\  h$, the maximal solution of $x' = g$ from $(s_0, \xi)$ stays at or above $w$ ([Hartman 2002](#hartman2002ordinary), Chapter III, Theorem 4.1). Waiting at $\xi$ until $s_0$ and then following it gives a second solution. ∎

## Starts where a solution arrives from below

**Proposition 1.** If a solution arrives at $(\tau, \xi)$ from below, that is $x_0 < \varphi(\tau) = \xi$ for a solution $\varphi$ from an earlier start $(t_0, x_0)$, then $f(\tau, \cdot) > 0$ at almost every level just below $\xi$.

*Status:* proved in Lean ([statement](#in-lean)).

So, under (Z), (P) holds at such a start ([2-hypotheses.md](2-hypotheses.md)), and Theorem 1 applies. If the solution from $(t_0, x_0)$ is unique, then even $f(\tau, y) > 0$ at every level $y \in (x_0, \xi)$: at a zero level, the solution could wait until $\tau$. (P) does not make a solution arrive from below: $f = t - x$ satisfies (P) at $(0, 0)$, but the solution through it arrives from above, because where solutions arrive depends on $f$ before $\tau$ ([8-open-questions.md](8-open-questions.md#where-solutions-arrive)).

*Proof.* Let $y \in (x_0, \xi)$ with $f(\tau, y) \le 0$, and let $u$ be the first time with $\varphi(u) = y$. The solution arrives from below, so $\varphi'(u) \ge 0$; by (N), $0 \le f(u, y) \le f(\tau, y) \le 0$. So $y$ is a critical value of $\varphi$, and these form a null set (Sard's theorem in one dimension, as in Step 4 below). So $f(\tau, \cdot) > 0$ at almost every level of $(x_0, \xi)$. ∎

**Points where $f > 0$ are the rule.** A solution that rises from the level $x_0$ to the level $\xi$ passes almost every level between them, and so a dense set of levels, at a point where $f > 0$. The other levels are critical values, as in the proof above. So if a solution rises from $-\infty$ to $\infty$, it has such a point at almost every level, and under (Z) it is unique from each of them on. This is why Result 1 leads with these starts. In time they can be rare: a solution may wait at one level for as long as the field vanishes there. *Status:* proved in Lean ([statement](#in-lean)).

## Non-decreasing solutions

**Remark.** Let $f$ be time-monotone, and strictly increasing in time. Then from every start there is at most one *non-decreasing* solution: two of them agree wherever both are defined. *Status:* proved in Lean ([statement](#in-lean)).

This is weaker than Theorem 1. It compares only non-decreasing solutions, and another solution may fall below the start: in the example [without blocked below](c-examples.md#each-hypothesis-is-needed), $t^2/2$ is the non-decreasing solution, and $-t^2$ is another. There is no such solution if a solution arrives at the start from below, or if (P) holds.

*Proof.* Let $\varphi$ be a non-decreasing solution, so $f(t, \varphi(t)) \ge 0$. Suppose that $\varphi(t) > y$ for a level $y \ge \xi$ with $f(t, y) \le 0$. Then $\varphi(r) = y$ at some $r < t$, and $f(r, y) < f(t, y) \le 0$, a contradiction. So $\varphi$ stays within the bounds, and Step 2 below applies. ∎

## Idea of the proof

A solution can only fail to be unique by leaving the bounds $\xi \le \varphi \le \overline{\varphi}$. Within the bounds, a comparison argument gives uniqueness with no further hypothesis. (P) stops a solution from leaving downward, as it would run into the line, and from leaving upward while it waits at $\xi$, as (Z) does above $\xi$. (Z) stops it from leaving upward: to rise through a level where $f$ is not positive, a solution must stand still there, and it can stand still at only a null set of levels.

## Proof

**Step 1 (within the bounds, solutions are non-decreasing).** Within the bounds, $\varphi'(t) = f(t, \varphi(t))$ is positive below the barrier and zero on it.

**Step 2 (uniqueness within the bounds).** Let $\varphi$ and $\psi$ be solutions within the bounds over $[\tau, T)$. For $\eta > 0$ compare $\varphi$ with the time-advanced copy

$$\hat\psi(t) := \psi\big(t + \eta(1 + t - \tau)\big).$$

At $\tau$, $\hat\psi(\tau) \ge \xi = \varphi(\tau)$, because $\psi \ge \xi$. Suppose that $\varphi > \hat\psi$ at some time. Let $r$ be the first time after which this occurs, and write $x_r := \varphi(r) = \hat\psi(r)$ and $\hat r := r + \eta(1 + r - \tau) > r$. By Step 1, $f(r, x_r) = \varphi'(r) \ge 0$, so there are two cases.

- If $f(r, x_r) > 0$, then by (N) $\hat\psi'(r) = (1 + \eta) f(\hat r, x_r) > f(r, x_r) = \varphi'(r)$. So $\hat\psi > \varphi$ just after $r$. This is a contradiction.
- If $f(r, x_r) = 0$, then also $f(\hat r, x_r) = 0$; otherwise $\hat\psi'(r) > 0 = \varphi'(r)$, and the same contradiction follows. By (N), $f(\cdot, x_r) = 0$ on $[r, \hat r]$. So $\overline{\varphi} \le x_r$ there, and $\varphi \le x_r \le \hat\psi$ on $[r, \hat r]$, because $\hat\psi$ is non-decreasing (Step 1). This is a contradiction.

So $\varphi \le \hat\psi$. Let $\eta \to 0$: then $\varphi \le \psi$. By symmetry, $\varphi = \psi$.

**Step 3 (lower bound, from (P)).** Suppose $\varphi(t_1) < \xi$. By blocked below and continuity, $f(\tau, \xi) \ge 0$, so $\varphi'(\tau) \ge 0$, and $\varphi(t) > \xi - (t - \tau)/(c + 1)$ for $t$ close to $\tau$. For a level $y \in (\varphi(t_1), \xi)$, let $u$ be the first time with $\varphi(u) = y$. Then $\varphi > y$ before $u$, so $\varphi'(u) \le 0$ and $f(u, y) \le 0$. For all $y$ close to $\xi$, $u - \tau > c(\xi - y)$: by the bound above if $u$ is close to $\tau$, and trivially otherwise. By (N), $f(\tau + c(\xi - y), y) \le f(u, y) \le 0$. This contradicts (P).

**Step 4 (upper bound, from (Z) and (P)).** Suppose that $\varphi(t_1) > y$ for a level $y \ge \xi$ with $f(t_1, y) \le 0$, so $\zeta(y) \ge t_1 > \tau$. Let $m < t_1$ be the first time with $\varphi(m) = \tfrac12 (y + \varphi(t_1))$, so $\varphi(m) > y$. Take a level $z \in (\xi, \varphi(m))$ with $f(m, z) \le 0$, and let $u \le m$ be the first time with $\varphi(u) = z$. The solution arrives from below, so $\varphi'(u) \ge 0$, while $\varphi'(u) = f(u, z) \le f(m, z) \le 0$. So $\varphi'(u) = 0$, and $z$ is a *critical value* of $\varphi$: a value $\varphi(u)$ with $\varphi'(u) = 0$. The critical values of a $C^1$ function form a null set (Sard's theorem in one dimension). So $f(m, \cdot) > 0$, that is $\zeta < m$, at almost every level of $(\xi, \varphi(m))$. If $y > \xi$, then

$$\mathrm{ess\ lim\ sup}_{x \to y} \zeta(x) \le m < t_1 \le \zeta(y),$$

which contradicts (Z). If $y = \xi$, then $\tau < \zeta(\xi)$ and $\mathrm{ess\ lim\ sup}_{x \downarrow \xi} \zeta(x) \le m < \zeta(\xi)$, which contradicts blocked above.

**Conclusion.** By Steps 3 and 4, every solution stays within the bounds. By Step 2, any two solutions agree. By Step 1, the solution is non-decreasing. ∎

## Where (Z) comes from

(Z) came in three steps. In [McCrickerd 2021](#mccrickerd2021spatially), the zero path is continuous. The author weakened this: at each level, $\zeta$ must be continuous from the left or from the right. Claude (Anthropic) helped to weaken it further, to (Z). By Theorem 1′, no weaker condition on $\zeta$ alone gives uniqueness.

## Prior work

See [7-literature.md](7-literature.md).

## In Lean

In [Uniqueness.lean](../lean/TimeMonotoneODEs/Uniqueness.lean): `uniqueness` and `monotoneOn_solution` (Theorem 1), `positiveBelowStart_of_arrives` (Proposition 1), `PositiveBelowStart.blockedBelowAbove` (so, under (Z), (P) holds at a start where a solution arrives from below), `uniqueness_of_pos` (so, under (Z), solutions are unique from every start where $f > 0$), and `uniqueness_of_arrives` (so, under (Z), solutions are unique from every start where a solution arrives from below). In [MaximalSolution.lean](../lean/TimeMonotoneODEs/Further/MaximalSolution.lean): `exists_isMaximalSolution` (a maximal solution exists), `IsMaximalSolution.eqOn` (under (P) and (Z), it is the only one), and `exists_isSolution_forall` (if the barrier is finite, a global solution exists). In [MonotoneSolutions.lean](../lean/TimeMonotoneODEs/Further/MonotoneSolutions.lean): `IsSolution.ae_exists_pos` (a solution that rises passes almost every level at a point where $f > 0$) and `eqOn_of_monotoneOn` (there is at most one non-decreasing solution if $f$ is strictly increasing in time). In [Existence.lean](../lean/TimeMonotoneODEs/Further/Existence.lean): `exists_isSolution` (Peano's theorem: from any start, a solution exists for a short time). In [Sharpness.lean](../lean/TimeMonotoneODEs/Further/Sharpness.lean): `sharpness` (Theorem 1′, part 1), whose start has $f > 0$, so that (P) holds there, and `sharpness_start` (part 2). The definitions are listed in [1-setting.md](1-setting.md#in-lean) and [2-hypotheses.md](2-hypotheses.md#in-lean).

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="fjordholm2018sharp" name="fjordholm2018sharp"></a>Ulrik Skre Fjordholm (2018). Sharp uniqueness conditions for one-dimensional, autonomous ordinary differential equations. *Comptes Rendus Mathématique* 356, 916–921. [doi:10.1016/j.crma.2018.07.008](https://doi.org/10.1016/j.crma.2018.07.008)

<a id="hartman2002ordinary" name="hartman2002ordinary"></a>Philip Hartman (2002). *Ordinary Differential Equations*, second edition. SIAM. [doi:10.1137/1.9780898719222](https://doi.org/10.1137/1.9780898719222)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)
