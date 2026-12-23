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

*Status:* proved on paper, from Theorems 1 and 2; not yet in Lean.

With $w$ a Brownian path, $\varphi_a$ is the integrated variance, $\overline{\varphi}^{-1}$ is the running maximum of a Brownian motion with drift, and $\overline{\varphi}$ is its first-passage process, the left-continuous version of an inverse Gaussian Lévy process.

## Proof

Write $g(x) := x - \gamma w(x)$, so $\overline{\varphi}^{-1}(x) = \max_{[0, x]} g$, and $\varepsilon := 1/a$. The equation is $\varepsilon x' = f_\varepsilon(t, x)$, with $f_\varepsilon := t - g(x) + \varepsilon v \to f := t - g(x)$.

*Step 1 (one solution).* A solution exists by Peano's theorem. Each $f_\varepsilon$ is strictly increasing in time, so its zero path is continuous and (Z) holds; at the start it equals $\varepsilon v > 0$. By Theorem 1 the solution is unique and non-decreasing, and it stays within its bounds. It is strictly increasing: on an interval of time at a constant level $c$, $f_\varepsilon(\cdot, c)$ would vanish. It is unbounded: if $T_a < \infty$, it leaves every compact set; if not, then below a level $L$, $x' \ge v + a(t - \max_{[0, L]} g) \to \infty$.

*Step 2 (graphs).* Each $f(\cdot, x)$ is strictly increasing, so (C) holds. By Theorem 2, the graphs of $\varphi_a$ converge in Attouch–Wets distance to the completed graph of $\overline{\varphi}$.

*Step 3 (exchange the axes).* The graph of $\varphi_a$ becomes the graph of $\varphi_a^{-1}$, and the completed graph of $\overline{\varphi}$ becomes the graph of $\overline{\varphi}^{-1}$, as the running maximum is continuous. So the graphs of $\varphi_a^{-1}$ converge to the graph of $\overline{\varphi}^{-1}$ in Attouch–Wets distance.

*Step 4 (uniform convergence).* Fix $X > 0$. The point of the limit graph above $X + 1$ is a limit of points of the graphs of $\varphi_a^{-1}$; as these functions are non-decreasing, they are bounded on $[0, X]$, uniformly for large $a$. So there are $\delta_a \to 0$ such that, for $x \in [0, X]$, the point $(x, \varphi_a^{-1}(x))$ is within $\delta_a$ of some point $(y, \overline{\varphi}^{-1}(y))$. Then $|x - y| \le \delta_a$, and

$$|\varphi_a^{-1}(x) - \overline{\varphi}^{-1}(x)| \le \delta_a + \omega(\delta_a),$$

where $\omega$ is the modulus of continuity of $\overline{\varphi}^{-1}$ on $[0, X + 1]$. This tends to $0$, uniformly in $x \in [0, X]$. ∎

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="mechkov2015fast" name="mechkov2015fast"></a>Serguei Mechkov (2015). Fast-Reversion Limit of the Heston Model. SSRN preprint. [doi:10.2139/ssrn.2418631](https://doi.org/10.2139/ssrn.2418631)
