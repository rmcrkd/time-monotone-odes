# Starting points

Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md). This file is about the starts that give a unique solution. Where a solution arrives from below: [arrival-test.md](arrival-test.md).

## Starts with no past

At a start where a solution arrives from below, (Z) alone gives uniqueness ([Proposition 3](ess-lim-sup.md#what-z-gives)). A start may instead be given with no past. In the [motivating example](motivating-example.md#a-start-with-no-past) with $v = 0$, the start $(0, 0)$ is on the zero path, and the field below the level $0$ is not part of the model. Theorem 1 covers such starts when (P) holds, and no condition on the zero path alone covers more (Theorem 1′).

## Five classes of starts

Fix a time-monotone field with (Z). Each class of starts below is contained in the next:

1. the starts where $f(\tau, \xi) > 0$;
2. the starts where a solution arrives from below;
3. the starts where $f(\tau, \cdot) > 0$ at almost every level just below $\xi$;
4. the starts with (P);
5. the viable starts.

Class 1 is in class 2: continue a solution back in time. Class 2 is in class 3 by [Proposition 1](uniqueness.md#starts-where-a-solution-arrives-from-below), and class 3 is in class 4 under (Z) ([hypotheses.md](hypotheses.md)); both are proved in Lean. Class 4 is in class 5 ([hypotheses.md](hypotheses.md)). Theorem 1 gives uniqueness from every start in class 4, which is larger than class 2: it covers starts where no solution arrives from below. By Theorem 1′, no condition on the zero path alone gives uniqueness from more starts.

Each class is strictly smaller than the next:

- $f(t, x) = ((1 - x)^+)^{1/2} + (t - 2)^+$ satisfies (Z), as $\zeta = 2$ at and above the level $1$. Its solution $1 - (1 - t/2)^2$ arrives at $(2, 1)$ from below, and $f(2, 1) = 0$.
- $f(t, x) = t - x$ has $f(0, y) = -y > 0$ below $0$, but the solution through $(0, 0)$ arrives from above ([uniqueness.md](uniqueness.md#starts-where-a-solution-arrives-from-below)).
- In the motivating example with $v = 0$, for almost every path, $f(0, \cdot) < 0$ on a set of positive measure in every interval $(-\delta, 0)$, and (P) holds.
- In the example [without blocked below](examples.md), $(0, 0)$ is on the zero path, so it is viable, and (P) fails.

Positivity in class 3 holds only almost everywhere, even at a start where a solution arrives. Let $C := \lbrace 0 \rbrace \cup \lbrace -1/n : n \ge 1 \rbrace$. For $x' = \mathrm{dist}(x, C)^{1/3}$, a solution from $(0, -2)$ crosses each level of $C$, where the field vanishes, and comes to $0$ at a finite time $\tau$, as $\sum_n n^{-4/3} < \infty$. Now let $f(t, x) := \mathrm{dist}(x, C)^{1/3} + (t - \tau)^+$. Then $\zeta \le \tau$ at every level, so (Z) holds wherever Theorem 1 uses it ([hypotheses.md](hypotheses.md)), and (P) holds at $(\tau, 0)$, a start where a solution arrives from below; but $f(\tau, \cdot)$ vanishes at levels just below $0$.

## Other conditions at the start

Another condition also gives uniqueness: $f(\tau, \cdot) \ge 0$ on a set of positive measure in every interval $(\xi - \delta, \xi)$, with blocked above. Step 3 then uses Sard's theorem, as Step 4 does. It does not read the zero path alone.
