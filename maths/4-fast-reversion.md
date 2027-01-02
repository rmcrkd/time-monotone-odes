# The fast-reversion limit

This is the example that motivated the two results: the integral of a square-root diffusion, as in the Heston model, and its limit when the reversion is fast. Result 1 applies to the equation, and the limit is a corollary of Result 2. Notation is in [1-setting.md](1-setting.md).

## The equation

Let $w$ be a continuous path with $w(0) = 0$, let $\kappa, \theta, \sigma > 0$ and $v \ge 0$, and consider

$$x' = v + \kappa(\theta t - x) + \sigma w(x), \qquad x(0) = 0.$$

If $w$ is a Brownian path, the speed $\varphi'$ of the solution is a square-root diffusion from $v$, the variance in the Heston model, and $\varphi$ is its integral ([Caballero et al. 2013](#caballero2013lamperti)). The equation itself needs no probability, and it makes sense for rougher and smoother paths. For every $w$ we call $\varphi'$ the *variance*. Write $a := \kappa\theta$. Then

$$f(t, x) = a\big(t - \zeta(x)\big), \qquad \zeta(x) = \big(\kappa x - \sigma w(x) - v\big)/a.$$

The field is strictly increasing in time, so $\zeta$ is continuous, and (Z) and (C) hold. For $v > 0$, $f(0, 0) = v > 0$, so the solution is unique ([Theorem 1](2-uniqueness.md#statement)) and [non-decreasing](2-uniqueness.md#solutions-that-stay-at-or-above-the-start), and Result 2 applies to it. Links to other work are in [literature.md](literature.md).

## When the variance is zero

Along the solution, the variance is $\varphi' = f(t, \varphi)$. So it is $0$ exactly when the solution is on the zero path. If $v > 0$, the solution has then arrived there from below. For a Brownian path $w$, this almost surely happens at some time after the start if $2\kappa\theta < \sigma^2$, and almost surely never otherwise: the classical condition of [Feller 1951](#feller1951two).

For a general path $w$ and a general field, [e-arrival-test.md](appendices/e-arrival-test.md) gives a test for the points of the zero path where solutions arrive. [f-random-arrivals.md](appendices/f-random-arrivals.md) applies it, with no stochastic calculus. On a Brownian path, solutions almost surely arrive on the zero path in every interval of levels if $2\kappa\theta < \sigma^2$, and otherwise nowhere. On rougher paths, such as those of the Riemann–Liouville–Heston model, they do for all parameters, and on smoother paths for none.

## A start with zero variance

If $v = 0$, the start $(0, 0)$ is on the zero path. Whether the solution is unique then depends on $w$ below the level $0$.

1. *$w$ is given only at the levels $x \ge 0$.* Then a solution has $\varphi \ge 0$, and there is exactly one ([2-uniqueness.md](2-uniqueness.md#solutions-that-stay-at-or-above-the-start)). It is non-decreasing. If $w$ is given below $0$ too, this is still the only solution with $\varphi \ge 0$.
2. *A solution arrives at $(0, 0)$ from below.* This is a start with a past: the variance was positive earlier, and is $0$ now. The solution is unique ([Theorem 1](2-uniqueness.md#statement)).
3. *$w$ is given below $0$, but no solution arrives.* Then a second solution can fall below $0$, with a negative variance. For example, let $\sigma w(x) = \kappa x$ for $x \ge 0$ and $\sigma w(x) = \kappa x - 3\sqrt{-ax}$ for $x < 0$: both $at^2/2$ and $-at^2$ are solutions. This does not happen if the start is [blocked below](appendices/c-other-starts.md): for example, almost surely, if $w$ below $0$ is a Brownian path, whatever it is above $0$, as then $f(0, y) > 0$ at levels $y$ arbitrarily close below $0$.

*Status:* proved in Lean ([statement](#in-lean)).

## The limit

In the fast-reversion limit, the reversion speed $\kappa$ and the volatility $\sigma$ grow together ([Mechkov 2015](#mechkov2015fast)). Here $\theta = 1$, $\kappa = a$ and $\sigma = \gamma a$, and $a \to \infty$. The limit needs no probability.

**Corollary.** Let $w : \mathbb{R} \to \mathbb{R}$ be continuous with $w(0) = 0$, and let $v \ge 0$ and $\gamma \in \mathbb{R}$. For $a > 0$, consider

$$x' = v + a\big(t - x + \gamma w(x)\big), \qquad x(0) = 0.$$

1. It has exactly one maximal solution $\varphi_a \ge 0$, over $[0, T_a)$; if $v > 0$, it has no other maximal solution. It is strictly increasing and unbounded, so its inverse $\varphi_a^{-1}$ maps $[0, \infty)$ onto $[0, T_a)$.
2. As $a \to \infty$, $\varphi_a^{-1} \to \overline{\varphi}^{-1}$ uniformly on compact sets, where

$$\overline{\varphi}^{-1}(x) := \max_{0 \le y \le x} \big(y - \gamma w(y)\big).$$

Here $\overline{\varphi}^{-1}$ is the inverse of the barrier $\overline{\varphi}$ of the limit field $t - x + \gamma w(x)$ from $(0, 0)$: $\overline{\varphi}(t) = \inf\lbrace x \ge 0 : \overline{\varphi}^{-1}(x) \ge t \rbrace \in [0, \infty]$. It is continuous, while $\overline{\varphi}$ can jump; so the inverses converge uniformly, while the solutions converge only as in Theorem 2.

*Status:* proved in Lean ([statement](#in-lean)).

If $v = 0$, another maximal solution may fall below $0$ ([above](#a-start-with-zero-variance)).

With $w$ a Brownian path, $\varphi_a$ is the integrated variance, $\overline{\varphi}^{-1}$ is the running maximum of a Brownian motion with drift, and $\overline{\varphi}$ is its first-passage process, the left-continuous version of an inverse Gaussian Lévy process. The variance, divided by $a$, tends to $0$ except for a spike at each jump of $\overline{\varphi}$; the spikes form a Poisson point process ([h-compositions.md](appendices/h-compositions.md#the-fast-reversion-limit)).

## Proof

Write $\zeta(x) := x - \gamma w(x)$ and $\varepsilon := 1/a$. The equation is $\varepsilon x' = f_\varepsilon(t, x)$, with $f_\varepsilon := t - \zeta(x) + \varepsilon v$, and $f_\varepsilon \to f := t - \zeta(x)$. These fields are strictly increasing in time.

*Part 1.* As $f_\varepsilon(t, 0) = t + \varepsilon v > 0$ for $t > 0$, there is exactly one maximal solution with $\varphi_a \ge 0$, and it is non-decreasing ([2-uniqueness.md](2-uniqueness.md#solutions-that-stay-at-or-above-the-start)). If $v > 0$, every solution stays at or above $0$ ([Theorem 1](2-uniqueness.md#statement)). It is strictly increasing: on an interval of time at a constant level $c$, $f_\varepsilon(\cdot, c)$ would vanish. It is unbounded: below a level $L$, $x' \ge v + a(t - \max_{[0, L]} \zeta) \to \infty$.

*Part 2.* As $f$ is strictly increasing in time, Theorem 2 holds from $(0, 0)$, where $f = 0$ ([remark](3-singular-limit.md#statement)). The barrier is strictly increasing as long as it is finite, as $f(t, 0) = t > 0$ for $t > 0$ ([a-zero-path.md](appendices/a-zero-path.md#fields-that-are-strictly-increasing-in-time)). So the inverses converge to $\overline{\varphi}^{-1}$, uniformly on compact sets, by the [corollary](3-singular-limit.md#uniform-convergence) to Theorem 2. And $\overline{\varphi}^{-1}$ is the running maximum of $\zeta$ ([a-zero-path.md](appendices/a-zero-path.md#the-barrier-is-its-running-maximum-read-as-a-function-of-time)). ∎

## In Lean

The limit is in [FastReversion.lean](../lean/TimeMonotoneODEs/Appendices/FastReversion.lean): `fastReversion_existsUnique`, `fastReversion_strictMonoOn` and `fastReversion_unbounded` (part 1), and `fastReversion` (part 2). A solution is `φ a`, with values in $[-\infty, \infty]$, and its inverse is `firstTime (φ a) 0`. The hypothesis `v = 0 → …` asks for $\varphi_a \ge 0$ if $v = 0$, and for nothing if $v > 0$.

A start with zero variance: 1 is `existsUnique_isMaximalSolution_of_ge` in [MaximalSolution.lean](../lean/TimeMonotoneODEs/Appendices/MaximalSolution.lean), 2 is Theorem 1, and the example in 3 is `not_uniqueFrom_pathField` in [Examples.lean](../lean/TimeMonotoneODEs/Appendices/Examples.lean). The last sentence is `ae_uniqueFrom_of_brownian_below` in [BrownianLevels.lean](../lean/TimeMonotoneODEs/Appendices/RandomArrivals/BrownianLevels.lean).

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="caballero2013lamperti" name="caballero2013lamperti"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2013). A Lamperti-type representation of continuous-state branching processes with immigration. *The Annals of Probability* 41, 1585–1627. [doi:10.1214/12-aop766](https://doi.org/10.1214/12-aop766)

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)

<a id="mechkov2015fast" name="mechkov2015fast"></a>Serguei Mechkov (2015). Fast-Reversion Limit of the Heston Model. SSRN preprint. [doi:10.2139/ssrn.2418631](https://doi.org/10.2139/ssrn.2418631)
