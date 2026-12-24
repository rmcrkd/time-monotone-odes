# Corollary: the fast-reversion limit

Notation is in [1-setting.md](1-setting.md), and the hypotheses in [2-hypotheses.md](2-hypotheses.md).

In the fast-reversion limit of the Heston model, the reversion speed and the volatility of the variance grow together ([Mechkov 2015](#mechkov2015fast)). The integrated variance solves a random ODE ([5-motivating-example.md](5-motivating-example.md)), and the limit comes from that ODE alone. This corollary states it without probability.

## Statement

**Corollary.** Let $w : \mathbb{R} \to \mathbb{R}$ be continuous with $w(0) = 0$, and let $v > 0$ and $\gamma \in \mathbb{R}$. For $a > 0$, consider

$$x' = v + a\big(t - x + \gamma w(x)\big), \qquad x(0) = 0.$$

1. It has exactly one maximal solution $\varphi_a$, over $[0, T_a)$. It is strictly increasing and unbounded, so its inverse $\varphi_a^{-1}$ maps $[0, \infty)$ onto $[0, T_a)$.
2. As $a \to \infty$, $\varphi_a^{-1} \to \overline{\varphi}^{-1}$ uniformly on compact sets, where

$$\overline{\varphi}^{-1}(x) := \max_{0 \le y \le x} \big(y - \gamma w(y)\big).$$

Here $\overline{\varphi}^{-1}$ is the inverse of the barrier $\overline{\varphi}$ of the limit field $t - x + \gamma w(x)$ from $(0, 0)$: $\overline{\varphi}(t) = \inf\lbrace x \ge 0 : \overline{\varphi}^{-1}(x) \ge t \rbrace \in [0, \infty]$. It is continuous, while $\overline{\varphi}$ can jump; so the inverses converge uniformly, while the solutions converge only as in Theorem 2.

*Status:* proved in Lean ([statement](#in-lean)).

If $v = 0$, the start is on the zero path, and another solution may fall below it ([5-motivating-example.md](5-motivating-example.md#a-start-with-zero-variance)). Part 2 then holds, with the same proof, for the only maximal solution that is non-decreasing.

With $w$ a Brownian path, $\varphi_a$ is the integrated variance, $\overline{\varphi}^{-1}$ is the running maximum of a Brownian motion with drift, and $\overline{\varphi}$ is its first-passage process, the left-continuous version of an inverse Gaussian Lévy process.

## Proof

Write $\zeta(x) := x - \gamma w(x)$ and $\varepsilon := 1/a$. The equation is $\varepsilon x' = f_\varepsilon(t, x)$, with $f_\varepsilon := t - \zeta(x) + \varepsilon v$, and $f_\varepsilon \to f := t - \zeta(x)$. These fields are strictly increasing in time.

*Part 1.* As $f_\varepsilon(0, 0) = \varepsilon v > 0$, there is exactly one maximal solution, and it is non-decreasing ([Theorem 1](3-uniqueness.md#statement)). It is strictly increasing: on an interval of time at a constant level $c$, $f_\varepsilon(\cdot, c)$ would vanish. It is unbounded: below a level $L$, $x' \ge v + a(t - \max_{[0, L]} \zeta) \to \infty$.

*Part 2.* The field $f$ satisfies (C), and its barrier from $(0, 0)$ is strictly increasing as long as it is finite, as $f(t, 0) = t > 0$ for $t > 0$ ([a-zero-path.md](a-zero-path.md#fields-that-are-strictly-increasing-in-time)). So the inverses converge to $\overline{\varphi}^{-1}$, uniformly on compact sets, by the [corollary](4-singular-limit.md#uniform-convergence) to Theorem 2. And $\overline{\varphi}^{-1}$ is the running maximum of $\zeta$ ([a-zero-path.md](a-zero-path.md#the-barrier-is-its-running-maximum-read-as-a-function-of-time)). ∎

## In Lean

In [FastReversion.lean](../lean/TimeMonotoneODEs/Further/FastReversion.lean): `fastReversion_existsUnique`, `fastReversion_strictMonoOn` and `fastReversion_unbounded` (part 1), and `fastReversion` (part 2). A solution is `φ a`, with values in $[-\infty, \infty]$, and its inverse is `firstTime (φ a) 0`.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="mechkov2015fast" name="mechkov2015fast"></a>Serguei Mechkov (2015). Fast-Reversion Limit of the Heston Model. SSRN preprint. [doi:10.2139/ssrn.2418631](https://doi.org/10.2139/ssrn.2418631)
