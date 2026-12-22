# Setting

All results are about the scalar initial value problem

$$x' = f(t, x), \qquad x(\tau) = \xi,$$

where $f : \mathbb{R}^2 \to \mathbb{R}$ is continuous. The field need not be Lipschitz, or even differentiable, in $x$. The hypotheses are in [hypotheses.md](hypotheses.md).

## Time-monotone fields

**(N)** Each $f(\cdot, x)$ is non-decreasing.

The field is *time-monotone* if it is continuous and satisfies (N).

## Solutions

A *solution* over $[\tau, T)$, with $T \in (\tau, \infty]$, is a $C^1$ function $\varphi$ with $\varphi(\tau) = \xi$ and $\varphi'(t) = f(t, \varphi(t))$ for all $t$; at $\tau$ the derivative is one-sided.

A solution *arrives* at a point $(\tau, \xi)$ *from below* if it passes through $(\tau, \xi)$ and was at a lower level at an earlier time: $\varphi(t_0) < \varphi(\tau) = \xi$ for some $t_0 < \tau$.

## The zero path and the barrier

The *zero path* is the last time at which the level $x$ is not positive:

$$\zeta(x) := \sup\lbrace t : f(t, x) \le 0 \rbrace \in [-\infty, \infty].$$

Under (N) and continuity, $f(t, x) > 0$ exactly when $t > \zeta(x)$. So $\lbrace f \le 0 \rbrace$ is the *hypograph* of $\zeta$, the set where $t \le \zeta(x)$. It is closed, so $\zeta$ is upper semicontinuous.

The *barrier* is the first level at or above the start at which the field is not positive:

$$\overline{\varphi}(t) := \inf\lbrace x \ge \xi : f(t, x) \le 0 \rbrace \in [\xi, \infty].$$

By (N), the barrier is non-decreasing. Two facts are used throughout, for $t \ge \tau$. The first holds by definition; the second by continuity and, where the barrier is $\xi$, by (N) and $f(\tau, \xi) \ge 0$, which (P) gives:

$$f(t, x) > 0 \ \text{ for } \xi \le x < \overline{\varphi}(t), \qquad f(t, \overline{\varphi}(t)) = 0 \ \text{ when } \overline{\varphi}(t) < \infty.$$

A solution *stays within the bounds* if $\xi \le \varphi \le \overline{\varphi}$ on its domain.

## In Lean

The definitions are in [Defs.lean](../lean/TimeMonotoneODEs/Defs.lean), in the order above: `TimeMonotone`, `IsSolution`, `zeroPath`, `barrier` and `WithinBounds`. Where Lean differs in form:

- `Monotone f` uses the pointwise order on functions: $s \le t$ gives $f(s, x) \le f(t, x)$ at every level $x$, which is (N).
- $T$ is finite; a solution over $[\tau, \infty)$ is one over every $[\tau, T)$. Lean asks only for the derivative. It is continuous, as $f$ and $\varphi$ are, so $\varphi$ is $C^1$.
- `zeroPath` takes values in `EReal`.
- The barrier is a real number, and $\inf \emptyset$ is $0$, not $\infty$. So `WithinBounds` reads $\varphi \le \overline{\varphi}$ as: $\varphi$ lies at or below every zero level, which is right also where $\overline{\varphi} = \infty$.
