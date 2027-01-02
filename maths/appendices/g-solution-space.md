# The solution space

Which paths are solutions of time-monotone equations? All non-decreasing $\mathrm{C}^1$ paths, as this file shows with a simple field for each of them. Which of them would be lost if (Z) were replaced by a stronger condition? And which paths are singular limits? Notation is in [1-setting.md](../1-setting.md), and all terms are in [notation.md](../notation.md).

## Statement

**Theorem 5.** Let $\varphi$ be a non-decreasing $\mathrm{C}^1$ path on $[\tau, \infty)$ with $\varphi(\tau) = \xi$. Then there is a time-monotone field with (Z) for which $\varphi$ is the unique solution from $(\tau, \xi)$, and a solution arrives there from below.

The zero path of such a field can be continuous if and only if $\varphi$ is strictly increasing.

*Status:* proved in Lean ([statement](#in-lean)).

**Remark (blow-up).** The same holds if $\varphi$ tends to $\infty$ in finite time, and Lean proves it in this form.

**Remark (the converse).** From the starts of Theorem 1, there are no other solutions: every maximal solution is non-decreasing ([2-uniqueness.md](../2-uniqueness.md#solutions-that-stay-at-or-above-the-start)), and it is $\mathrm{C}^1$, as $f$ is continuous.

**Remark (what this says about (Z)).** The zero path of the field can always be non-decreasing. It is then right-continuous, as every zero path is upper semicontinuous, and right-continuity gives (Z). So a zero path may be:

- *right-continuous,* and no path $\varphi$ is lost;
- *continuous,* and the paths that are lost are those that are constant for some time.

So the generality of (Z) gives more fields, and not more paths. It is for equations in which the field is given.

## The slope as a function of the level

Continue $\varphi$ to the times $t < \tau$ by $\varphi(t) := \xi + \varphi'(\tau)(t - \tau) - (t - \tau)^2$. This is $\mathrm{C}^1$, and strictly increasing up to the time $\tau$, so it arrives at $(\tau, \xi)$ from below. Let $\varphi^{-1}(x)$ be the first time at which $\varphi$ is at the level $x$, and let

$$g(x) := \varphi'(\varphi^{-1}(x)).$$

If $\varphi$ is constant for some time, then $\varphi' = 0$ all that time. So $\varphi'$ is a function of the level alone: $\varphi'(t) = g(\varphi(t))$, and $g$ is continuous. So $\varphi$ solves the autonomous equation $x' = g(x)$. But that equation can have other solutions where $g = 0$ ([Fjordholm 2018](#fjordholm2018sharp) gives the exact condition), and if $\varphi$ stops at a level and leaves it later, it always has. A field that depends on time can remove them.

Let $F(a, x)$ be continuous and non-decreasing in $a$, with $F(a, a) = g(a)$. Then the field

$$f(t, x) := F(\varphi(t), x)$$

is time-monotone, and $\varphi$ is a solution, as $f(t, \varphi(t)) = g(\varphi(t)) = \varphi'(t)$. It is left to choose $F$ such that $\varphi$ is the only one.

- **If $\varphi$ is strictly increasing,** say on $\mathbb{R}$ and through every level, the simplest choice is $F(a, x) = g(x) + a - x$. The field is then $f(t, x) = \varphi'(\varphi^{-1}(x)) + \varphi(t) - x$, one of the fields of [McCrickerd 2021](#mccrickerd2021spatially). It is strictly increasing in time, so Theorem 1 applies ([below](#fields-of-the-form-varthetat---wx)).
- **For every $\varphi$,** the least or the greatest value of $g$ between the levels $a$ and $x$ will do. This is the next section.

## The field of a path

Let

$$f(t, x) := \min_{[\varphi(t), x]} g \ \text{ if } x \ge \varphi(t), \qquad f(t, x) := \max_{[x, \varphi(t)]} g \ \text{ if } x \le \varphi(t).$$

In terms of time, take a point $(t, x)$. If $\varphi$ has not yet come to the level $x$, then $f(t, x)$ is the minimum of $\varphi'$ from the time $t$ until it does. If it has, $f(t, x)$ is the maximum of $\varphi'$ since then.

<p align="center"><img alt="A path that rises to the level 1, is constant there from t = 1 to t = 2, and rises again, with the direction field of its equation. At a point above the path, f is the minimum of the derivative of the path until it comes to that level; at a point below it, the maximum since it was there" src="../../figures/solution_space.svg"></p>

*The example in the figure.* The path is $1 - (1 - t)^2$ until $t = 1$, then $1$ until $t = 2$, then $1 + (t - 2)^2$. The definition gives

$$f(t, x) = 2 \max\Big(\sqrt{(1 - x)^+},\ t - 2\Big).$$

At the upper point, $f = 0$: before $\varphi$ comes to that level, it is constant for some time. So no solution can leave the level $1$ before $t = 2$. The autonomous equation $x' = g(x)$ does not prevent this. *Status:* proved in Lean: $\varphi$ is the only solution from $(0, 0)$ ([statement](#in-lean)).

**Proof of the first part of Theorem 5.** Above all levels of $\varphi$, let $g := 0$. This keeps $f$ continuous: if $\varphi$ is bounded, $\varphi'$ has the lower limit $0$.

1. *The field is time-monotone.* As $t$ grows, so does $\varphi(t)$. So $[\varphi(t), x]$ shrinks and $[x, \varphi(t)]$ grows, and $f$ does not decrease. In the same way, it is non-increasing in $x$.
2. *The path is a solution,* as $f(t, \varphi(t)) = g(\varphi(t))$.
3. *It is the only one.* Let $\psi$ be another. As $f$ is non-increasing in $x$, $((\varphi - \psi)^2)' = 2 (\varphi - \psi)(f(t, \varphi) - f(t, \psi)) \le 0$, so $\varphi = \psi$. This is Peano's uniqueness theorem ([Agarwal and Lakshmikantham 1993](#agarwal1993uniqueness)); it does not need (Z).
4. *The zero path is non-decreasing.* If $x < \varphi(t)$, then $f(t, x) > 0$, as $\varphi$ rises from $x$ to $\varphi(t)$. So if $f(t, x) \le 0$, then $x \ge \varphi(t)$ and $\min_{[\varphi(t), x]} g = 0$, and the same holds at every higher level.

If $\varphi$ tends to $\infty$ in finite time, the maximum in the second case may become infinite. Then take it over $[x, \min(\varphi(t), x + 1)]$ instead. This changes nothing at the levels $x \ge \varphi(t) - 1$, which is enough for point 3. ∎

## A continuous zero path

**If $\varphi$ is strictly increasing,** subtract $x - \varphi(t)$ in the first case of the field, where $x \ge \varphi(t)$. There, the field is now strictly increasing in time, so it is negative before the time $\zeta(x)$, and $\zeta$ is continuous, as in [a-zero-path.md](a-zero-path.md#fields-that-are-strictly-increasing-in-time). The positive part of this field has the same zero path, and by points 1 to 3, $\varphi$ is its only solution. ∎

**If $\varphi$ is constant for some time,** at a level $y$, no such field has a continuous zero path. For a solution arrives at $(\tau, \xi)$ from below, and $\varphi$ continues it. So this solution rises to the level $y$ and is then constant, and the next result applies.

**Proposition 7.** Let $f$ be time-monotone. If a solution rises to a level $y$ and is then constant for some time, the zero path is not left-continuous at $y$.

*Status:* proved in Lean ([statement](#in-lean)).

*Proof.* Let the solution be $y$ from the time $a$ until $b > a$. Then $f(b, y) = 0$, so $\zeta(y) \ge b$. Before the time $a$, it passed almost every level just below $y$ at a point where $f > 0$ ([2-uniqueness.md](../2-uniqueness.md#proof)). So $\zeta < a$ at almost every level just below $y$. ∎

In the example, $\zeta = -\infty$ below the level $1$, and $\zeta = 2$ from there on.

## Fields of the form $\vartheta(t) - w(x)$

[McCrickerd 2021](#mccrickerd2021spatially) (Theorem 3.4) solves the same problem for strictly increasing paths, with the field $\varphi'(\varphi^{-1}(x)) + \vartheta(t) - \vartheta(\varphi^{-1}(x))$ for a strictly increasing $\vartheta$. With $\vartheta = \varphi$, this is the first choice above. The same formula also gives paths that are constant for some time, if $\vartheta$ is constant then too.

**Proposition 8.** Let $\varphi$ be a non-decreasing $\mathrm{C}^1$ path on $\mathbb{R}$ that takes every level, and let $\vartheta$ be continuous, non-decreasing, and constant whenever $\varphi$ is. Then $\varphi$ solves

$$x' = \vartheta(t) - w(x), \qquad w(x) := \vartheta(\varphi^{-1}(x)) - \varphi'(\varphi^{-1}(x)),$$

and $w$ is continuous. It is the only solution from each of its points if

1. $\vartheta$ is strictly increasing (then so is $\varphi$), or
2. $\vartheta - \varphi'$ is non-decreasing.

*Status:* proved in Lean ([statement](#in-lean)).

*Proof.* If $\varphi$ is constant for some time, $\vartheta$ and $\varphi' = 0$ are too. So $w$ is continuous, and $\vartheta(t) - w(\varphi(t)) = \varphi'(t)$. In case 1, the field is strictly increasing in time, and Theorem 1 applies. In case 2, $w$ is non-decreasing, and point 3 above applies. ∎

Case 2 has a simple form. Let $\varphi' = P - N$, where $P$ and $N$ are continuous, non-decreasing, and constant whenever $\varphi$ is: the total rise and the total fall of $\varphi'$, if it has bounded variation on bounded intervals. With $\vartheta = P$, the equation is

$$x' = P(t) - N(\varphi^{-1}(x)).$$

The rises of $\varphi'$ go into time, and its falls into the level. In the example, $f(t, x) = 2 (t - 2)^+ + 2 \sqrt{(1 - x)^+}$: the sum in place of the maximum. If $\varphi$ is convex, this field and that of Theorem 5 are both $\varphi'(t)$; if $\varphi$ is concave, both are $g(x)$. Theorem 5 is needed when $\varphi'$ oscillates so much that there are no such $P$ and $N$.

## Which paths are singular limits

In the [singular limit](../3-singular-limit.md), solutions converge to the barrier. The barrier is a non-decreasing, left-continuous path $B$ on $(\tau, \infty)$ with values in $[\xi, \infty]$. Every such path occurs, and a field that is Lipschitz in the level is enough:

**Proposition 9.** Let $B$ be such a path. Then there is a time-monotone field $f$ with $|f(t, x) - f(t, y)| \le |x - y|$ and with (Z) and (C), whose barrier is $B$ after the time $\tau$. So the graphs of the solutions of $\varepsilon x' = f(t, x)$, $x(\tau) = \xi$, converge to the completed graph of $B$.

*Status:* proved in Lean ([statement](#in-lean)).

*Proof.* Let $B := \xi$ up to the time $\tau$. The completed graph goes up and to the right, so it crosses each line $t + x = c$ at one point ([Minty 1962](#minty1962monotone) in general). Let $P(c)$ be the time of this point, and let

$$f(t, x) := t - P(t + x).$$

As $c$ grows, neither the time nor the level of the crossing decreases, so $0 \le P(c') - P(c) \le c' - c$ for $c \le c'$. So $f$ is non-decreasing in $t$, and Lipschitz in $x$ with the constant $1$. It is positive below the completed graph, zero on it, and negative above it. So its barrier is $B$. If $f(t, x) \le 0$ and $s < t$, then $f(s, \cdot) < 0$ at the levels just above $x$, which are above the graph at the time $s$. So part 2 of [Proposition 12](i-conditions.md#from-many-starts) applies: (Z) and (C) hold, and the limit holds from every start where $f \ge 0$, such as $(\tau, \xi)$. ∎

So for limits it is as for solutions: a rough field gives more equations, not more limits. For strictly increasing paths, this is Theorem 3.18 of [McCrickerd 2021](#mccrickerd2021spatially), with fields $\vartheta(t) - w(x)$.

## Connections

The function $F$ of Theorem 5 is the *Godunov flux* of $g$, from the numerical solution of conservation laws ([LeVeque 2002](#leveque2002finite)). There too, what is used is that $F$ is non-decreasing in its first argument, non-increasing in its second, and $F(a, a) = g(a)$.

In the singular limit, the derivative of the solutions is again best read as a function of the level: [h-compositions.md](h-compositions.md#the-scaled-derivative). Prior work: [literature.md](../literature.md#which-paths-are-solutions).

## In Lean

- [SolutionSpace.lean](../../lean/TimeMonotoneODEs/Appendices/SolutionSpace.lean): `IsMonotonePath` is a path as in Theorem 5; `IsMonotonePath.exists_field` and `IsMonotonePath.exists_continuous_zeroPath_iff` are its two parts, and `IsMaximalSolution.isMonotonePath` is the converse. `uniqueFrom_of_antitone` is Peano's uniqueness theorem. `IsSolution.not_continuousWithinAt_zeroPath` is Proposition 7, and `exists_separable_field` is Proposition 8.
- [LimitSpace.lean](../../lean/TimeMonotoneODEs/Appendices/LimitSpace.lean): `exists_field_barrier_eq` and `exists_singularLimit_eq` are Proposition 9.
- [Field.lean](../../lean/TimeMonotoneODEs/Appendices/SolutionSpace/Field.lean): `exists_slope_of_level` gives $g$, and `godunovFlux` is $F$.
- [ZeroPath.lean](../../lean/TimeMonotoneODEs/Appendices/ZeroPath.lean): `continuousWithinAt_zeroPath_of_monotone` and `zeroPathEqEssLimsup_of_rightContinuous`.
- [Examples.lean](../../lean/TimeMonotoneODEs/Appendices/Examples.lean): `exists_isSolution_constant` is the example.

As in `IsMaximalSolution`, a path in Lean takes values in $[-\infty, \infty]$, and it stays infinite once it has blown up. The proof there uses one field for both parts of Theorem 5, the second one above.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="agarwal1993uniqueness" name="agarwal1993uniqueness"></a>Ravi P. Agarwal and V. Lakshmikantham (1993). *Uniqueness and Nonuniqueness Criteria for Ordinary Differential Equations*. World Scientific. [doi:10.1142/1988](https://doi.org/10.1142/1988)

<a id="fjordholm2018sharp" name="fjordholm2018sharp"></a>Ulrik Skre Fjordholm (2018). Sharp uniqueness conditions for one-dimensional, autonomous ordinary differential equations. *Comptes Rendus Mathématique* 356, 916–921. [doi:10.1016/j.crma.2018.07.008](https://doi.org/10.1016/j.crma.2018.07.008)

<a id="leveque2002finite" name="leveque2002finite"></a>Randall J. LeVeque (2002). *Finite Volume Methods for Hyperbolic Problems*. Cambridge University Press. [doi:10.1017/CBO9780511791253](https://doi.org/10.1017/CBO9780511791253)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)

<a id="minty1962monotone" name="minty1962monotone"></a>George J. Minty (1962). Monotone (nonlinear) operators in Hilbert space. *Duke Mathematical Journal* 29, 341–346. [doi:10.1215/S0012-7094-62-02933-2](https://doi.org/10.1215/S0012-7094-62-02933-2)
