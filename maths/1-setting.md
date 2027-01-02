# Setting

The field, the objects that are read from it, and the one hypothesis of Result 1. All results are about the scalar initial value problem

$$x' = f(t, x), \qquad x(\tau) = \xi,$$

where $f : \mathbb{R}^2 \to \mathbb{R}$ is continuous. The field need not be Lipschitz, or even differentiable, in $x$.

## Time-monotone fields

**(N)** Each $f(\cdot, x)$ is non-decreasing.

The field is *time-monotone* if it is continuous and satisfies (N).

## Solutions

A *solution* over $[\tau, T)$, with $T \in (\tau, \infty]$, is a $\mathrm{C}^1$ function $\varphi$ with $\varphi(\tau) = \xi$ and $\varphi'(t) = f(t, \varphi(t))$ for all $t$; at $\tau$ the derivative is one-sided.

A solution *arrives* at a point $(\tau, \xi)$ *from below* if it passes through $(\tau, \xi)$ and was at a lower level at an earlier time: $\varphi(t_0) < \varphi(\tau) = \xi$ for some $t_0 < \tau$.

## The zero path and the barrier

The *zero path* is the last time at which the level $x$ is not positive:

$$\zeta(x) := \sup\lbrace t : f(t, x) \le 0 \rbrace \in [-\infty, \infty].$$

Under (N) and continuity, $f(t, x) > 0$ exactly when $t > \zeta(x)$. So $\lbrace f > 0 \rbrace$, where solutions rise, is the *strict epigraph* of $\zeta$, and $\lbrace f \le 0 \rbrace$ is its *hypograph*, the set where $t \le \zeta(x)$. The hypograph is the one that we draw. It is closed, so $\zeta$ is upper semicontinuous. Its properties, with pictures: [a-zero-path.md](appendices/a-zero-path.md).

The *barrier* is the first level at or above the start at which the field is not positive:

$$\overline{\varphi}(t) := \inf\lbrace x \ge \xi : f(t, x) \le 0 \rbrace \in [\xi, \infty].$$

By (N), the barrier is non-decreasing. Two facts are used throughout, for $t \ge \tau$. The first holds by definition; the second by continuity and, where the barrier is $\xi$, by (N) if $f(\tau, \xi) \ge 0$:

$$f(t, x) > 0 \ \text{ for } \xi \le x < \overline{\varphi}(t), \qquad f(t, \overline{\varphi}(t)) = 0 \ \text{ when } \overline{\varphi}(t) < \infty.$$

In Lean, these are `pos_of_lt_barrier` in [Basic.lean](../lean/TimeMonotoneODEs/Basic.lean) and `eq_zero_of_barrier_eq` in [ZeroPath.lean](../lean/TimeMonotoneODEs/Appendices/ZeroPath.lean).

A solution *stays within the bounds* if $\xi \le \varphi \le \overline{\varphi}$ on its domain.

## The hypothesis (Z)

**(Z)** At every level $x$,

$$\zeta(x) = \mathrm{ess\ lim\ sup}_{y \to x} \zeta(y).$$

The essential upper limit ignores null sets of levels. *(Z) at a level* is this equation at that level alone. As $\zeta$ is upper semicontinuous, the inequality $\ge$ always holds. So (Z) says: for every time $s < \zeta(x)$, the levels $y$ near $x$ with $f(s, y) \le 0$ have positive measure (`zeroPath_eq_essLimsup_iff` in [EssLimsup.lean](../lean/TimeMonotoneODEs/Appendices/EssLimsup.lean)). It holds at every level where $\zeta$ is continuous from one side, and so everywhere if each $f(\cdot, x)$ is strictly increasing ([a-zero-path.md](appendices/a-zero-path.md)). What (Z) means, with pictures: [b-ess-lim-sup.md](appendices/b-ess-lim-sup.md).

Result 2 does not use (Z), but a hypothesis on the barrier, (C). It is stated [there](3-singular-limit.md#statement).

## In Lean

The definitions are in [Defs.lean](../lean/TimeMonotoneODEs/Defs.lean), in the order above: `TimeMonotone`, `IsSolution`, `UniqueFrom`, `ArrivesFromBelow`, `zeroPath`, `barrier`, `WithinBounds`, `essLimsup`, and `ZeroPathEqEssLimsup`, which is (Z). The definitions that only the singular limit uses are explained in [3-singular-limit.md](3-singular-limit.md#in-lean). Where Lean differs in form:

- `Monotone f` uses the pointwise order on functions: $s \le t$ gives $f(s, x) \le f(t, x)$ at every level $x$, which is (N).
- $T$ is finite; a solution over $[\tau, \infty)$ is one over every $[\tau, T)$. Lean asks only for the derivative. It is continuous, as $f$ and $\varphi$ are, so $\varphi$ is $\mathrm{C}^1$.
- `zeroPath` and `barrier` take values in `EReal`, that is, in $[-\infty, \infty]$.
- `essLimsup` is the upper limit along `𝓝[≠] x ⊓ ae volume`: near $x$, not at $x$, ignoring null sets.
