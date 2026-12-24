# The motivating example

Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md). This is the example that the results were first made for: the integral of a square-root diffusion.

## The equation

Let $V$ be a square-root diffusion, $dV = \kappa(\theta - V)\ dt + \sigma \sqrt{V}\ dW$ with $V_0 = v$. Its integral $x(t) := \int_0^t V_s\ ds$ solves

$$x' = v + \kappa(\theta t - x) + \sigma w(x), \qquad x(0) = 0,$$

for a Brownian path $w$ ([Caballero et al. 2013](#caballero2013lamperti)). The equation makes sense for every continuous $w$, for example a rougher or smoother path than a Brownian one. Let $\kappa, \theta, \sigma > 0$, and write $a := \kappa\theta$. Then

$$f(t, x) = a\big(t - \zeta(x)\big), \qquad \zeta(x) = \big(\kappa x - \sigma w(x) - v\big)/a.$$

The field is strictly increasing in time, so $\zeta$ is continuous and (Z) holds. For $v > 0$, $f(0, 0) = v > 0$, so the solution is unique ([Theorem 1](uniqueness.md#statement)), and Result 2 applies to it. Its fast-reversion limit is in [fast-reversion.md](fast-reversion.md), and its links to other work in [literature.md](literature.md).

## When the variance is zero

Along the solution $\varphi$, the variance is its speed, $V = \varphi' = f(t, \varphi)$. So the variance is $0$ exactly when the solution is on the zero path, and there it has arrived from below, if $t > 0$. For a Brownian path $w$, this happens at some $t > 0$ if and only if $2\kappa\theta < \sigma^2$, the classical condition of [Feller 1951](#feller1951two).

For a general path $w$ and a general field, [arrival-test.md](arrival-test.md) gives a test for the points of the zero path where solutions arrive. For a Brownian path, [random-paths.md](random-paths.md) deduces, by an elementary proof, that solutions arrive on the zero path in every interval of levels if $2\kappa\theta < \sigma^2$, and otherwise nowhere. For rougher paths, such as those of the Riemann–Liouville–Heston model, some solution arrives in every interval of levels, for all parameters; whether the one from $(0, 0)$ almost surely does is [open](open-questions.md#a-rough-zero-path). For smoother paths, none does.

## A start with no past

If $v = 0$, the start $(0, 0)$ is on the zero path. Below the level $0$, $w$ is not part of the model, so we choose how to extend it.

1. If $V$ was already running, and $0$ is a time at which it is zero, the start has a past. A solution arrives there from below, and (Z) alone gives uniqueness.
2. If $w$ is extended by an independent Brownian path, almost surely no solution arrives at $(0, 0)$. Theorem 1 then also needs (P). It holds: $f(0, y) > 0$ wherever $w(y) > \kappa y/\sigma$, which happens at levels arbitrarily close below $0$.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="caballero2013lamperti" name="caballero2013lamperti"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2013). A Lamperti-type representation of continuous-state branching processes with immigration. *The Annals of Probability* 41, 1585–1627. [doi:10.1214/12-aop766](https://doi.org/10.1214/12-aop766)

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)
