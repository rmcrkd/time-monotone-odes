# Starting points

Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md). This file is about starts: which give a unique solution, and which a solution can reach.

## Starts with no past

At a start that a solution reaches from below, (Z) alone gives uniqueness ([Proposition 3](ess-lim-sup.md#what-z-gives)). A start may instead be given with no past. In the [motivating example](motivating-example.md#a-start-with-no-past) with $v = 0$, the start $(0, 0)$ is on the zero path, and the field below the level $0$ is not part of the model. Theorem 1 covers such starts when (P) holds, and no condition on the zero path alone covers more (Theorem 1′).

## Five classes of starts

A solution *reaches* a start $(\tau, \xi)$ *from below* if it passes through it and starts at an earlier time and a lower level. Fix a time-monotone field with (Z). Each class of starts below is contained in the next:

1. the starts where $f(\tau, \xi) > 0$;
2. the starts reached from below;
3. the starts where $f(\tau, \cdot) > 0$ at almost every level just below $\xi$;
4. the starts with (P);
5. the viable starts.

Class 1 is in class 2 by [Proposition 2](#which-starts-are-reached). Class 2 is in class 3 by [Proposition 1](uniqueness.md#starts-reached-from-below), and class 3 is in class 4 under (Z) ([hypotheses.md](hypotheses.md)); both are proved in Lean. Class 4 is in class 5 ([hypotheses.md](hypotheses.md)). Theorem 1 gives uniqueness from every start in class 4, which is larger than class 2: it covers starts that no solution reaches. By Theorem 1′, no condition on the zero path alone gives uniqueness from more starts.

Each class is strictly smaller than the next:

- $f(t, x) = ((1 - x)^+)^{1/2} + (t - 2)^+$ satisfies (Z), as $\zeta = 2$ at and above the level $1$. Its solution $1 - (1 - t/2)^2$ reaches $(2, 1)$ from below, and $f(2, 1) = 0$.
- $f(t, x) = t - x$ has $f(0, y) = -y > 0$ below $0$, but the solution through $(0, 0)$ arrives from above ([uniqueness.md](uniqueness.md#starts-reached-from-below)).
- In the motivating example with $v = 0$, for almost every path, $f(0, \cdot) < 0$ on a set of positive measure in every interval $(-\delta, 0)$, and (P) holds.
- In the example [without blocked below](examples.md), $(0, 0)$ is on the zero path, so it is viable, and (P) fails.

Positivity in class 3 holds only almost everywhere, even at a reached start. Let $C := \lbrace 0 \rbrace \cup \lbrace -1/n : n \ge 1 \rbrace$. For $x' = \mathrm{dist}(x, C)^{1/3}$, a solution from $(0, -2)$ crosses each level of $C$, where the field vanishes, and reaches $0$ at a finite time $\tau$, as $\sum_n n^{-4/3} < \infty$. Now let $f(t, x) := \mathrm{dist}(x, C)^{1/3} + (t - \tau)^+$. Then $\zeta \le \tau$ at every level, so (Z) holds wherever Theorem 1 uses it ([hypotheses.md](hypotheses.md#z)), and (P) holds at $(\tau, 0)$, a start that a solution reaches; but $f(\tau, \cdot)$ vanishes at levels just below $0$.

## Which starts are reached

At time $s$, the climb to $\xi$ is *finite* if $\int_{\xi - \delta}^{\xi} dz / f(s, z) < \infty$ for some $\delta > 0$, with $1/f := \infty$ where $f \le 0$. Then the equation $y' = f(s, y)$, with time frozen at $s$, climbs to $\xi$ in finite time from just below.

**Proposition 2.** Let $f$ be time-monotone.

1. If the climb to $\xi$ is finite at some time $s < \tau$, then a solution reaches $(\tau, \xi)$ from below.
2. If a solution reaches $(\tau, \xi)$ from below, then the climb to $\xi$ is finite at time $\tau$.

*Status:* proved on paper; not yet checked independently; not in Lean.

Part 2 strengthens Proposition 1: a finite climb needs $f(\tau, \cdot) > 0$ at almost every level just below $\xi$. Since $f$ is non-decreasing in time, the climb is finite at every time after the first one at which it is finite. So the proposition decides every start except one on each level: the first time at which the climb is finite, if there is one ([open-questions.md](open-questions.md#which-starts-are-reached)). For a field strictly increasing in time, that start is the one on the zero path, as $f(s, \xi) < 0$ for $s < \tau$: the case that matters most is left open. For fields $a(t - \zeta(x))$, [Proposition 4](motivating-example.md#which-starts-on-the-zero-path-are-reached) decides many of these starts. The motivating example with $v = 0$ is decided by part 2: the climb at time $0$ is infinite, as $f(0, \cdot) < 0$ on a set of positive measure just below $0$.

*Proof.* Part 1. If $f(\tau, \xi) > 0$, a solution through $(\tau, \xi)$, continued back in time by Peano's theorem, is below $\xi$ just before $\tau$. Otherwise $f(\tau, \xi) \le 0$. Take $y < \xi$ with $G(\xi) < \tau - s$, where $G(x) := \int_y^x dz / f(s, z)$. The path $G^{-1}(t - s)$ solves $y' = f(s, y)$ from $(s, y)$ and reaches $\xi$ before $\tau$. As $f(t, \cdot) \ge f(s, \cdot)$ for $t \ge s$, the maximal solution of $x' = f$ from $(s, y)$ stays at or above this path ([Hartman 2002](#hartman2002ordinary), Chapter III, Theorem 4.1), so it first reaches $\xi$ at a time $a < \tau$. Also $f(s, \xi) \ge 0$, by continuity, so $0 \le f(s, \xi) \le f(t, \xi) \le f(\tau, \xi) \le 0$ for $t \in [a, \tau]$. So the solution can stay at $\xi$ from $a$ until $\tau$.

Part 2. Let $\varphi(t_0) < \xi = \varphi(\tau)$ with $t_0 < \tau$. Fix $y \in (\varphi(t_0), \xi)$. Let $a \le \tau$ be the first time with $\varphi(a) = \xi$, and $b < a$ the last time before $a$ with $\varphi(b) = y$. For $\eta > 0$, let $G_\eta(x) := \int_y^x dz / (f(\tau, z)^+ + \eta)$. For $t \le \tau$, $\varphi' = f(t, \varphi) \le f(\tau, \varphi)^+$, so $(G_\eta \circ \varphi)' \le 1$ on $[b, a]$, and $G_\eta(\xi) \le a - b$. As $\eta \to 0$, by monotone convergence, $\int_y^\xi dz / f(\tau, z)^+ \le a - b$. ∎

## Other conditions at the start

Another condition also gives uniqueness: $f(\tau, \cdot) \ge 0$ on a set of positive measure in every interval $(\xi - \delta, \xi)$, with blocked above. Step 3 then uses Sard's theorem, as Step 4 does. It does not read the zero path alone.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="hartman2002ordinary" name="hartman2002ordinary"></a>Philip Hartman (2002). *Ordinary Differential Equations*, second edition. SIAM. [doi:10.1137/1.9780898719222](https://doi.org/10.1137/1.9780898719222)
