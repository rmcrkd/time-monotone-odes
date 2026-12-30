# The motivating example

Notation is in [1-setting.md](1-setting.md). This is the example that the results were first made for: the integral of a square-root diffusion.

## The equation

Let $w$ be a continuous path with $w(0) = 0$, let $\kappa, \theta, \sigma > 0$ and $v \ge 0$, and consider

$$x' = v + \kappa(\theta t - x) + \sigma w(x), \qquad x(0) = 0.$$

If $w$ is a Brownian path, the speed $\varphi'$ of the solution is a square-root diffusion from $v$, the variance in the Heston model, and $\varphi$ is its integral ([Caballero et al. 2013](#caballero2013lamperti)). The equation itself needs no probability, and it makes sense for rougher and smoother paths. For every $w$ we call $\varphi'$ the *variance*. Write $a := \kappa\theta$. Then

$$f(t, x) = a\big(t - \zeta(x)\big), \qquad \zeta(x) = \big(\kappa x - \sigma w(x) - v\big)/a.$$

The field is strictly increasing in time, so $\zeta$ is continuous and (Z) holds. For $v > 0$, $f(0, 0) = v > 0$, so the solution is unique ([Theorem 1](2-uniqueness.md#statement)) and [non-decreasing](2-uniqueness.md#solutions-that-stay-at-or-above-the-start), and Result 2 applies to it. Its fast-reversion limit is in [5-fast-reversion.md](5-fast-reversion.md), and its links to other work in [6-literature.md](6-literature.md).

## When the variance is zero

Along the solution, the variance is $\varphi' = f(t, \varphi)$. So it is $0$ exactly when the solution is on the zero path. If $v > 0$, the solution has then arrived there from below. For a Brownian path $w$, this almost surely happens at some time after the start if $2\kappa\theta < \sigma^2$, and almost surely never otherwise: the classical condition of [Feller 1951](#feller1951two).

For a general path $w$ and a general field, [e-arrival-test.md](e-arrival-test.md) gives a test for the points of the zero path where solutions arrive. [f-random-arrivals.md](f-random-arrivals.md) applies it, with no stochastic calculus. On a Brownian path, solutions almost surely arrive on the zero path in every interval of levels if $2\kappa\theta < \sigma^2$, and otherwise nowhere. On rougher paths, such as those of the Riemann–Liouville–Heston model, they do for all parameters, and on smoother paths for none.

## A start with zero variance

If $v = 0$, the start $(0, 0)$ is on the zero path. Whether the solution is unique then depends on $w$ below the level $0$.

1. *$w$ is given only at the levels $x \ge 0$.* Then a solution has $\varphi \ge 0$, and there is exactly one ([2-uniqueness.md](2-uniqueness.md#solutions-that-stay-at-or-above-the-start)). It is non-decreasing. If $w$ is given below $0$ too, this is still the only solution with $\varphi \ge 0$.
2. *A solution arrives at $(0, 0)$ from below.* This is a start with a past: the variance was positive earlier, and is $0$ now. The solution is unique ([Theorem 1](2-uniqueness.md#statement)).
3. *$w$ is given below $0$, but no solution arrives.* Then a second solution can fall below $0$, with a negative variance. For example, let $\sigma w(x) = \kappa x$ for $x \ge 0$ and $\sigma w(x) = \kappa x - 3\sqrt{-ax}$ for $x < 0$: both $at^2/2$ and $-at^2$ are solutions. This does not happen if the start is [blocked below](c-other-starts.md): for example, almost surely, if $w$ below $0$ is a Brownian path, whatever it is above $0$, as then $f(0, y) > 0$ at levels $y$ arbitrarily close below $0$.

*Status:* proved in Lean: 1 is `existsUnique_isMaximalSolution_of_ge` in [MaximalSolution.lean](../lean/TimeMonotoneODEs/Further/MaximalSolution.lean), 2 is Theorem 1, and the example in 3 is `not_uniqueFrom_pathField` in [Examples.lean](../lean/TimeMonotoneODEs/Further/Examples.lean). The last sentence is `ae_uniqueFrom_of_brownian_below` in [BrownianLevels.lean](../lean/TimeMonotoneODEs/Further/BrownianLevels.lean).

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="caballero2013lamperti" name="caballero2013lamperti"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2013). A Lamperti-type representation of continuous-state branching processes with immigration. *The Annals of Probability* 41, 1585–1627. [doi:10.1214/12-aop766](https://doi.org/10.1214/12-aop766)

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)
