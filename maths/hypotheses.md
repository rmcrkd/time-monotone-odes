# Hypotheses

Notation is in [setting.md](setting.md). Each hypothesis reads only the zero path: $f(t, x) > 0$ exactly when $t > \zeta(x)$.

**(P)** The start is free below, and blocked above if $\tau < \zeta(\xi)$:

1. *free below:* some line going down from the start has points arbitrarily close to it at which $f > 0$: for some $c \ge 0$, $f(\tau + cs, \xi - s) > 0$ for arbitrarily small $s > 0$;
2. *blocked above:* (Z) holds at $\xi$ from above: $\zeta(\xi) = \mathrm{ess\ lim\ sup}_{y \downarrow \xi} \zeta(y)$.

Fix a zero path with (Z). The *viable* starts are those where $f > 0$ and those on the boundary of $\lbrace f \le 0 \rbrace$, the graph of $\zeta$ with its jumps filled in. (P) splits them sharply: from a viable start with (P), every time-monotone field with this zero path has a unique solution ([Theorem 1](uniqueness.md#statement)); from one without (P), some such field has two ([Theorem 1′](uniqueness.md#p-and-z-are-sharp)). At a start that is not viable, (P) fails: no point near it has $f > 0$.

(P) holds if $f(\tau, \xi) > 0$. Otherwise free below gives $f(\tau, \xi) = 0$, by continuity, so the start is on the boundary of $\lbrace f \le 0 \rbrace$, in one of two places:

- on the zero path, $\tau = \zeta(\xi)$, a solution leaves with slope $0$, and the line stops it from leaving downward;
- before the zero path, $\tau < \zeta(\xi)$, the field vanishes on the level $\xi$ until $\zeta(\xi)$, so a solution may wait there, as under a flat part of the barrier. The line stops it from leaving downward, and blocked above stops it from leaving upward, as (Z) does at the levels above $\xi$.

In the [uniqueness figure](../figures/uniqueness.svg), (P) holds at $(1.5, 1)$, under a flat part of the barrier. Free below fails on the top edge of each shaded strip above the level $2$, before its right end; blocked above fails on the needle at the level $4$, before time $7$.

In terms of $\zeta$, free below says $\zeta(\xi - s) < \tau + cs$ for arbitrarily small $s$. In terms of $f$, blocked above says: at every time $s < \zeta(\xi)$, $f(s, \cdot) \le 0$ on a set of positive measure in every interval $(\xi, \xi + \varepsilon)$. If $f(\tau, \cdot) > 0$ at almost every level just below $\xi$, free below holds with $c = 0$, and (Z) at $\xi$ gives blocked above. So, under (Z), (P) holds at every start that a solution reaches from below ([Proposition 1](uniqueness.md#starts-reached-from-below)).

**(Z)** At every level $x$,

$$\zeta(x) = \mathrm{ess\ lim\ sup}_{y \to x} \zeta(y).$$

The essential upper limit ignores null sets of levels. Since $\zeta$ is upper semicontinuous, "$\ge$" always holds. So (Z) says: for every time $s < \zeta(x)$, the levels $y$ near $x$ with $f(s, y) \le 0$ have positive measure. It holds at every level where $\zeta$ is continuous from one side; for example, if each $f(\cdot, x)$ is strictly increasing, then $\zeta$ is continuous. Theorem 1 uses (Z) only at the levels $x > \xi$ with $\zeta(x) > \tau$.

**(B)** The barrier is finite: $\overline{\varphi}(t) < \infty$ for every $t \ge \tau$. Only global existence and the singular limit use (B).

More examples, and what fails without each hypothesis: [examples.md](examples.md).

## In Lean

The definitions are in [Defs.lean](../lean/TimeMonotoneODEs/Defs.lean): `FreeBelowBlockedAbove` is (P), `ZeroPathEqEssLimsup` is (Z), and `FiniteBarrier` is (B). Where Lean differs in form:

- `∃ᶠ s in 𝓝[>] 0` reads "for arbitrarily small $s > 0$". The zero path is compared with times in `EReal`.
- `essLimsup` is the upper limit along `𝓝[≠] x ⊓ ae volume`: near $x$, not at $x$, ignoring null sets.
- `ZeroPathEqEssLimsup` states (Z) only at the levels $x > \xi$ with $\zeta(x) > \tau$, the levels Theorem 1 uses.
- `FreeBelowBlockedAbove` states blocked above in terms of $f$, as above.
- `PositiveBelowStart`, the conclusion of Proposition 1, reads "$f(\tau, x) > 0$ for almost every $x < \xi$ close enough to $\xi$" (`positiveBelowStart_iff`).
