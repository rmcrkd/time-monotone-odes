# Setting

All results are about the scalar initial value problem

$$x' = f(t, x), \qquad x(\tau) = \xi,$$

where $f : \mathbb{R}^2 \to \mathbb{R}$ is continuous. The field need not be Lipschitz, or even differentiable, in $x$.

## The class

**(N)** Each $f(\cdot, x)$ is non-decreasing.

The field is *in the class* if it is continuous and satisfies (N). The start satisfies $f(\tau, \xi) \ge 0$.

## Solutions

A *solution* over $[\tau, T)$, with $T \in (\tau, \infty]$, is a $C^1$ function $\varphi$ with $\varphi(\tau) = \xi$ and $\varphi'(t) = f(t, \varphi(t))$ for all $t$; at $\tau$ the derivative is one-sided.

## The zero path and the barrier

The *zero path* is the last time at which the level $x$ is not positive:

$$\zeta(x) := \sup\lbrace t : f(t, x) \le 0 \rbrace \in [-\infty, \infty].$$

Under (N) and continuity, $f(t, x) > 0$ exactly when $t > \zeta(x)$. So the zero set $\lbrace f \le 0 \rbrace$ is the region on or below the graph of $\zeta$, drawn with $t$ against $x$.

The *barrier* is the first level at or above the start at which the field is not positive:

$$\overline{\varphi}(t) := \inf\lbrace x \ge \xi : f(t, x) \le 0 \rbrace \in [\xi, \infty].$$

Two facts follow from continuity. They are used throughout:

$$f(t, x) > 0 \ \text{ for } \xi \le x < \overline{\varphi}(t), \qquad f(t, \overline{\varphi}(t)) = 0 \ \text{ when } \overline{\varphi}(t) < \infty.$$

By (N), the barrier is non-decreasing. A solution *stays within the bounds* if $\xi \le \varphi \le \overline{\varphi}$ on its domain.

## Hypotheses

Each hypothesis below is a condition on where $f$ vanishes.

**(P)** For some $\delta > 0$, $f(\tau, \cdot) > 0$ on $[\xi - \delta, \xi)$.

**(Z)** At every level $x \ge \xi$ with $\zeta(x) > \tau$,

$$\zeta(x) = \mathrm{ess\ lim\ sup}_{y \to x} \zeta(y).$$

The essential upper limit ignores null sets of levels. Since $\zeta$ is upper semicontinuous, "$\ge$" always holds. So (Z) says: for every time $s < \zeta(x)$, the levels $y$ near $x$ with $f(s, y) \le 0$ have positive measure.

**(B)** The barrier is finite: $\overline{\varphi}(t) < \infty$ for every $t \ge \tau$. Only global existence and the singular limit use (B).

(P) holds when $f(\tau, \xi) > 0$. (Z) holds at every level where $\zeta$ is continuous from one side. For example, if each $f(\cdot, x)$ is strictly increasing, then $\zeta$ is continuous.
