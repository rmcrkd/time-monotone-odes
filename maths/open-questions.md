# Open questions

Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md). Each question below is open here; answers and partial answers are welcome.

## Which starts are reached

At every start that a solution reaches from below, $f(\tau, \cdot) > 0$ at almost every level just below $\xi$ ([Proposition 1](uniqueness.md#starts-reached-from-below)). The converse of (P) fails, even with the zero path fixed. $f(t, x) = t - x$ satisfies (P) at $(0, 0)$, with $\zeta(x) = x$. Let a field with this zero path have a solution that reaches $(0, 0)$ from below. Then $\varphi'(0) = 0$. But at almost every level $y < 0$, the solution first reaches $y$ at a time $u > \zeta(y) = y$, so its chord to $(0, 0)$ has slope $y / u > 1$, and $\varphi'(0) \ge 1$. Which starts are reached from below, by a solution of some field with a given zero path?

For a given field, [Proposition 2](starting-points.md#which-starts-are-reached) decides every start except, on each level, the first time at which the climb to it is finite. Is that start reached?

## A rate in Result 2

Theorem 2 gives no rate, and none holds in general: the solutions approach the barrier as slowly as the field lets them. If $f$ grows at a known speed below the barrier, for example $f(t, x) \ge c\ (\overline{\varphi}(t) - x)^p$, how fast does $\varphi_\varepsilon(t)$ approach $\overline{\varphi}(t)$, and how fast do the graphs approach the completed graph?

## Moving fields at a jump

When the field also moves, $f_\varepsilon \to f$, [Theorem 2′](singular-limit.md#moving-fields) gives the limit wherever the barrier is continuous, under (C). At a jump time of the barrier, the limit depends on the family $f_\varepsilon$. Which property of the family decides it? And is there a natural condition weaker than (C)?

## Fields with jumps in $x$

The results need $f$ continuous, but they read only where $f$ vanishes. Which parts survive when $f(t, \cdot)$ may jump, with solutions in a suitable generalised sense?

## Systems

Is there an analogue for systems $x' = f(t, x)$ in $\mathbb{R}^n$, with each component non-decreasing in time? Neither the zero path nor the barrier has an obvious analogue.
