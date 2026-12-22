# Corollary: the fast-reversion limit

Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md).

In the fast-reversion limit of the Heston model, the reversion speed and the volatility of the variance grow together ([Mechkov 2015](#mechkov2015fast)). The integrated variance solves a random ODE ([motivating-example.md](motivating-example.md)), and the limit comes from that ODE alone. This corollary states it without probability.

## Statement

**Corollary.** Let $w : \mathbb{R} \to \mathbb{R}$ be continuous with $w(0) = 0$, and let $v > 0$ and $\gamma \in \mathbb{R}$. For $a > 0$, consider

$$x' = v + a\big(t - x + \gamma w(x)\big), \qquad x(0) = 0.$$

1. It has exactly one maximal solution $\varphi_a$, over $[0, T_a)$. It is strictly increasing and unbounded, so its inverse $\varphi_a^{-1}$ maps $[0, \infty)$ onto $[0, T_a)$.
2. As $a \to \infty$, $\varphi_a^{-1} \to \overline{\varphi}^{-1}$ uniformly on compact sets, where

$$\overline{\varphi}^{-1}(x) := \max_{0 \le y \le x} \big(y - \gamma w(y)\big).$$

Here $\overline{\varphi}^{-1}$ is the inverse of the barrier $\overline{\varphi}$ of the limit field $t - x + \gamma w(x)$ from $(0, 0)$: $\overline{\varphi}(t) = \inf\lbrace x \ge 0 : \overline{\varphi}^{-1}(x) \ge t \rbrace \in [0, \infty]$. It is continuous, while $\overline{\varphi}$ can jump; so the inverses converge uniformly, while the solutions converge only in the sense of Theorem 2′.

*Status:* proved on paper (below), from Theorems 1 and 2′; not yet in Lean.

With $w$ a Brownian path, $\varphi_a$ is the integrated variance, $\overline{\varphi}^{-1}$ is the running maximum of a Brownian motion with drift, and $\overline{\varphi}$ is its first-passage process, the left-continuous version of an inverse Gaussian Lévy process.

## Proof

Write $g(x) := x - \gamma w(x)$, so $\overline{\varphi}^{-1}(x) = \max_{[0, x]} g$, and $\varepsilon := 1/a$. The equation is $\varepsilon x' = f_\varepsilon(t, x)$, with $f_\varepsilon := t - g(x) + \varepsilon v \to f := t - g(x)$.

*Step 1 (one solution).* A solution exists by Peano's theorem. Each $f_\varepsilon$ is strictly increasing in time, so its zero path is continuous and (Z) holds; at the start it equals $\varepsilon v > 0$, so (P) holds. By Theorem 1 the solution is unique and non-decreasing, and it stays within its bounds. It is strictly increasing: on an interval of time at a constant level $c$, $f_\varepsilon(\cdot, c)$ would vanish. It is unbounded: if $T_a < \infty$, it leaves every compact set; if not, then below a level $L$, $x' \ge v + a(t - \max_{[0, L]} g) \to \infty$.

*Step 2 (localisation).* Fix $X > 0$ and $L > X$. Replacing $w(x)$ by $w(\min(x, L))$ changes $\overline{\varphi}^{-1}$ only above $L$, and $\varphi_a$ only after it comes to $L$; so it changes neither $\overline{\varphi}^{-1}$ nor $\varphi_a^{-1}$ on $[0, X]$. So we may assume that $g(x) = x - \gamma w(L)$ for $x \ge L$. Then $g \to \infty$, so (B) holds, which it need not for the original $w$; and above $L$ the field is $v + a(t - x + \gamma w(L))$, linear in $x$, so $\varphi_a$ does not blow up, and $T_a = \infty$.

*Step 3 (graphs).* Each $f(\cdot, x)$ is strictly increasing, so (C) holds. By Theorem 2′, at every time $T_0$ at which $\overline{\varphi}$ is continuous, the graph of $\varphi_a$ over $[0, T_0]$ converges, in Hausdorff distance $\delta_a \to 0$, to the completed graph of $\overline{\varphi}$ over $[0, T_0]$. That completed graph is $\lbrace (\overline{\varphi}^{-1}(y), y) : 0 \le y \le \overline{\varphi}(T_0) \rbrace$: $g$ is first at $t$ at the level $\overline{\varphi}(t)$, so $\overline{\varphi}^{-1}(\overline{\varphi}(t)) = t$; and $\overline{\varphi}^{-1} = t$ on each vertical segment at $t$.

*Step 4 (inverses).* As $\overline{\varphi}^{-1}$ is finite, $\overline{\varphi}(t) \to \infty$; take $T_0$ as in Step 3 with $\overline{\varphi}(T_0) > X$. By Theorem 2′, $\varphi_a(T_0) > X$ for large $a$. For $x \in [0, X]$, the point $(\varphi_a^{-1}(x), x)$ lies on the graph of $\varphi_a$ over $[0, T_0]$, so it is within $\delta_a$ of some point $(\overline{\varphi}^{-1}(y), y)$ of the completed graph. So $|x - y| \le \delta_a$, and

$$|\varphi_a^{-1}(x) - \overline{\varphi}^{-1}(x)| \le \delta_a + \omega(\delta_a),$$

where $\omega$ is the modulus of continuity of $\overline{\varphi}^{-1}$ on $[0, \overline{\varphi}(T_0)]$. This tends to $0$, uniformly in $x \in [0, X]$. ∎

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="mechkov2015fast" name="mechkov2015fast"></a>Serguei Mechkov (2015). Fast-Reversion Limit of the Heston Model. SSRN preprint. [doi:10.2139/ssrn.2418631](https://doi.org/10.2139/ssrn.2418631)
