# The motivating example

Notation is in [1-setting.md](1-setting.md), and the hypotheses in [2-hypotheses.md](2-hypotheses.md). This is the example that the results were first made for: the integral of a square-root diffusion.

## The equation

Let $V$ be a square-root diffusion, $dV = \kappa(\theta - V)\ dt + \sigma \sqrt{V}\ dW$ with $V_0 = v$. Its integral $x(t) := \int_0^t V_s\ ds$ solves

$$x' = v + \kappa(\theta t - x) + \sigma w(x), \qquad x(0) = 0,$$

for a Brownian path $w$ ([Caballero et al. 2013](#caballero2013lamperti)). The equation makes sense for every continuous $w$, for example a rougher or smoother path than a Brownian one. Let $\kappa, \theta, \sigma > 0$, and write $a := \kappa\theta$. Then

$$f(t, x) = a\big(t - \zeta(x)\big), \qquad \zeta(x) = \big(\kappa x - \sigma w(x) - v\big)/a.$$

The field is strictly increasing in time, so $\zeta$ is continuous and (Z) holds. For $v > 0$, $f(0, 0) = v > 0$, so the solution is unique ([Theorem 1](3-uniqueness.md#statement)), and Result 2 applies to it. Its fast-reversion limit is in [6-fast-reversion.md](6-fast-reversion.md), and its links to other work in [7-literature.md](7-literature.md).

## When the variance is zero

Along the solution $\varphi$, the variance is its speed, $V = \varphi' = f(t, \varphi)$. So the variance is $0$ exactly when the solution is on the zero path, and there it has arrived from below, if $t > 0$. For a Brownian path $w$, this happens at some $t > 0$ if and only if $2\kappa\theta < \sigma^2$, the classical condition of [Feller 1951](#feller1951two).

For a general path $w$ and a general field, [d-arrival-test.md](d-arrival-test.md) gives a test for the points of the zero path where solutions arrive. For a Brownian path, [e-random-arrivals.md](e-random-arrivals.md) shows, with no stochastic calculus, that solutions arrive on the zero path in every interval of levels if $2\kappa\theta < \sigma^2$, and otherwise nowhere. For rougher paths, such as those of the Riemann–Liouville–Heston model, some solution arrives in every interval of levels, for all parameters; whether the one from $(0, 0)$ almost surely does is [open](8-open-questions.md#a-rough-zero-path). For smoother paths, none does.

## A start with zero variance

If $v = 0$, the start $(0, 0)$ is on the zero path, and the equation alone does not give uniqueness. A second solution can fall below the level $0$, where its speed $V = \varphi'$ is negative. For example, let $\sigma w(x) = \kappa x$ for $x \ge 0$ and $\sigma w(x) = \kappa x - 3\sqrt{-ax}$ for $x < 0$. Then both $at^2/2$ and $-at^2$ are solutions (`not_uniqueFrom_pathField` in [Examples.lean](../lean/TimeMonotoneODEs/Further/Examples.lean)). What happens depends on $w$ below the level $0$.

1. *A start with a past.* If the diffusion was already running, was positive, and comes to $0$ at the time $0$, then a solution arrives at $(0, 0)$ from below. Then (Z) alone gives uniqueness, so no solution falls. Nothing more needs to be known of the past.
2. *A start with no past.* If $w$ is extended below $0$ by an independent Brownian path, almost surely no solution arrives at $(0, 0)$. But (P) holds, so the solution is unique: $f(0, y) > 0$ wherever $w(y) > \kappa y/\sigma$, which happens at levels arbitrarily close below $0$.

If $w$ is given only at the levels $x \ge 0$, one can ask instead for a solution with $V \ge 0$, as the square-root diffusion has by definition. There is exactly one maximal solution of this kind ([3-uniqueness.md](3-uniqueness.md#non-decreasing-solutions)). This selects a solution; it does not show that there is no other.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="caballero2013lamperti" name="caballero2013lamperti"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2013). A Lamperti-type representation of continuous-state branching processes with immigration. *The Annals of Probability* 41, 1585–1627. [doi:10.1214/12-aop766](https://doi.org/10.1214/12-aop766)

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)
