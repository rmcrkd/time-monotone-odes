# Corollary: the fast-reversion limit

Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md).

In the fast-reversion limit of the Heston model, the reversion speed and the volatility of the variance grow together ([Mechkov 2015](#mechkov2015fast)). The integrated variance solves a random ODE ([motivating-example.md](motivating-example.md)), and the limit comes from that ODE alone. This corollary states it without probability.

## Statement

**Corollary.** Let $w : \mathbb{R} \to \mathbb{R}$ be continuous with $w(0) = 0$, and let $v > 0$ and $\gamma \in \mathbb{R}$. For $a > 0$, consider

$$x' = v + a\big(t - x + \gamma w(x)\big), \qquad x(0) = 0.$$

1. It has exactly one maximal solution $\varphi_a$, over $[0, T_a)$. It is strictly increasing and unbounded, so its inverse $\varphi_a^{-1}$ maps $[0, \infty)$ onto $[0, T_a)$.
2. As $a \to \infty$, $\varphi_a^{-1} \to \overline{\varphi}^{-1}$ uniformly on compact sets, where

$$\overline{\varphi}^{-1}(x) := \max_{0 \le y \le x} \big(y - \gamma w(y)\big).$$

Here $\overline{\varphi}^{-1}$ is the inverse of the barrier $\overline{\varphi}$ of the limit field $t - x + \gamma w(x)$ from $(0, 0)$: $\overline{\varphi}(t) = \inf\lbrace x \ge 0 : \overline{\varphi}^{-1}(x) \ge t \rbrace \in [0, \infty]$. It is continuous, while $\overline{\varphi}$ can jump; so the inverses converge uniformly, while the solutions converge only as in Theorem 2.

*Status:* proved in Lean ([statement](#in-lean)).

The initial variance $v$ is positive only to make the solution unique. If $v = 0$, the start is on the zero path, and uniqueness also needs (P) ([motivating-example.md](motivating-example.md#a-start-with-no-past)); part 2 holds, with the same proof, for any maximal solutions between $0$ and the barrier.

With $w$ a Brownian path, $\varphi_a$ is the integrated variance, $\overline{\varphi}^{-1}$ is the running maximum of a Brownian motion with drift, and $\overline{\varphi}$ is its first-passage process, the left-continuous version of an inverse Gaussian Lévy process.

## Proof

Write $\zeta(x) := x - \gamma w(x)$ and $\varepsilon := 1/a$. The equation is $\varepsilon x' = f_\varepsilon(t, x)$, with $f_\varepsilon := t - \zeta(x) + \varepsilon v$, and $f_\varepsilon \to f := t - \zeta(x)$. These fields are strictly increasing in time.

*Part 1.* As $f_\varepsilon(0, 0) = \varepsilon v > 0$, there is exactly one maximal solution, and it is non-decreasing ([Theorem 1](uniqueness.md#statement)). It is strictly increasing: on an interval of time at a constant level $c$, $f_\varepsilon(\cdot, c)$ would vanish. It is unbounded: below a level $L$, $x' \ge v + a(t - \max_{[0, L]} \zeta) \to \infty$.

*Part 2.* The field $f$ satisfies (C), and its barrier from $(0, 0)$ is strictly increasing as long as it is finite, as $f(t, 0) = t > 0$ for $t > 0$ ([zero-path.md](zero-path.md#fields-that-are-strictly-increasing-in-time)). So the inverses converge to $\overline{\varphi}^{-1}$, uniformly on compact sets, by the [corollary](singular-limit.md#uniform-convergence) to Theorem 2. And $\overline{\varphi}^{-1}$ is the running maximum of $\zeta$ ([zero-path.md](zero-path.md#the-barrier-is-its-running-maximum-read-as-a-function-of-time)). ∎

## In Lean

In [FastReversion.lean](../lean/TimeMonotoneODEs/Further/FastReversion.lean): `fastReversion_existsUnique`, `fastReversion_strictMonoOn` and `fastReversion_unbounded` (part 1), and `fastReversion` (part 2). A solution is `φ a`, with values in $[-\infty, \infty]$, and its inverse is `firstTime (φ a) 0`.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="mechkov2015fast" name="mechkov2015fast"></a>Serguei Mechkov (2015). Fast-Reversion Limit of the Heston Model. SSRN preprint. [doi:10.2139/ssrn.2418631](https://doi.org/10.2139/ssrn.2418631)
