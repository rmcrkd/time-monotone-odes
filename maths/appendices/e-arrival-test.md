# The arrival test

At which points does a solution arrive from below? This file answers for every time-monotone field, from the values of $f$ just below the point: first an exact test, then three ways to use it. There is no probability here; its use on Brownian and other random paths is in [f-random-arrivals.md](f-random-arrivals.md). Notation is in [1-setting.md](../1-setting.md).

## The question

A solution *arrives* at $(\tau, \xi)$ *from below* if it passes through it and was at a lower level at an earlier time; a curve may do the same. From such a point, (Z) alone gives uniqueness ([Proposition 2](b-ess-lim-sup.md#what-z-gives)). There are three cases.

1. If $f(\tau, \xi) > 0$, a solution always arrives: continue one back in time.
2. If $f(\tau, \xi) < 0$, no solution arrives: by (N), $f(t, \xi) < 0$ for all $t \le \tau$, so no solution climbs to the level $\xi$ by the time $\tau$.
3. If $f(\tau, \xi) = 0$, it depends on $f$ below $\xi$. By continuity, this is the case at every point of the graph of $\zeta$ with its jumps filled in.

## The test

A Lipschitz curve $\psi$ is a *lower solution* if $\psi'(t) \le f(t, \psi(t))$ for almost every $t$, and an *upper solution* if $\psi'(t) \ge f(t, \psi(t))$ for almost every $t$. Solutions are both.

**Theorem 3.** Let $f$ be time-monotone. A solution arrives at $(\tau, \xi)$ from below if and only if a lower solution does.

*Status:* proved in Lean ([statement](#in-lean)).

So there is no equation to solve: to show that a solution arrives, draw one lower solution. It pushes a solution up to the level $\xi$, and time-monotonicity holds the solution there: when $f(\tau, \xi) = 0$, the field at the level $\xi$ is not positive before $\tau$. To show that no solution arrives, show that each one is late; upper solutions do this ([below](#lower-and-upper-polygons)).

*Proof.* A solution is a lower solution. Conversely, let $\psi$ be a lower solution that arrives, with $\psi(t_0) < \psi(\tau) = \xi$. If $f(\tau, \xi) > 0$, a solution arrives. Otherwise $f(t, \xi) \le 0$ for all $t \le \tau$, by (N). Let $t_1$ be the first time after $t_0$ with $\psi(t_1) = \xi$. Then $f(t_1, \xi) = 0$: if it were negative, $\psi$ would decrease just before $t_1$. By (N), $f(t, \xi) = 0$ for $t \in [t_1, \tau]$, so we may let $\psi$ stay at $\xi$ from $t_1$ to $\tau$, and $\psi \le \xi$. By Peano's theorem, the bounded continuous field $f(t, \max(\psi(t), \min(x, \xi)))$ has a solution $\varphi$ from $(t_0, \psi(t_0))$ on $[t_0, \tau]$. Where $\varphi < \psi$, $\varphi' = f(t, \psi) \ge \psi'$, so $\varphi$ cannot fall below $\psi$. Where $\varphi > \xi$, $\varphi' = f(t, \xi) \le 0$, so $\varphi$ cannot rise above $\xi$. So $\psi \le \varphi \le \xi$, $\varphi$ solves $x' = f(t, x)$, and $\varphi(\tau) = \xi$. This is the method of lower and upper solutions: $\psi$ is the lower one, and the level $\xi$ is the upper one. ∎

## Freeze time

At time $s$, the climb to $\xi$ is *finite* if $\int_{\xi - \delta}^{\xi} dx / f(s, x) < \infty$ for some $\delta > 0$, with $1/f := \infty$ where $f \le 0$. Then some solution of $y' = f(s, y)$, with time frozen at $s$, climbs to $\xi$ in finite time: the inverse of $y \mapsto \int^y dx / f(s, x)$. From $s$ on, it is a lower solution.

**Proposition 3.** Let $f$ be time-monotone.

1. If the climb to $\xi$ is finite at some time $s < \tau$, then a solution arrives at $(\tau, \xi)$ from below.
2. If a solution arrives at $(\tau, \xi)$ from below, then the climb to $\xi$ is finite at time $\tau$.

*Status:* proved in Lean ([statement](#in-lean)).

This decides every point except at most one on each level: the first time at which the climb is finite. If $f$ is strictly increasing in time, that point is the one on the zero path, and the next two sections are about it.

*Proof.* Part 1. The frozen climb, started late enough, arrives at $\xi$ before $\tau$. Let it stay there until $\tau$. Its slope is at most $f$, by (N): on the climb, $f(s, \psi) \le f(t, \psi)$, and while it stays there, $0 \le f(s, \xi) \le f(t, \xi)$. Part 2. Let $y := \varphi(t_0) < \xi = \varphi(\tau)$ with $t_0 < \tau$. For $\eta > 0$, let $G_\eta(x) := \int_y^x dz / (f(\tau, z)^+ + \eta)$. For $t \le \tau$, $\varphi' = f(t, \varphi) \le f(\tau, \varphi)^+$, so $(G_\eta \circ \varphi)' \le 1$ on $[t_0, \tau]$, and $G_\eta(\xi) \le \tau - t_0$. Let $\eta \to 0$. ∎

## A simple zero path: a parabola

Let $f(t, x) = a\ (t - \zeta(x))$ with $a > 0$, and let the zero path, below its point $(\tau, \xi)$, be the parabola $\xi - x = c\ (\tau - t)^2$, $t \le \tau$. Does a solution arrive at $(\tau, \xi)$?

- If $c \le a/8$, the parabola is flat enough: a solution arrives.
- If $c > a/8$, it is too steep: every solution from below comes to the level $\xi$ after $\tau$.

<p align="center"><img alt="Left: the zero path is a flat parabola, and solutions arrive at its top. Middle: a steeper parabola, and every solution passes its top too late. Right: a Brownian zero path, and a solution between a lower and an upper polygon from the same start" src="../../figures/arrival_test.svg"></p>

*Left and middle:* the two cases, with solutions from three starts. *Right:* a Brownian zero path, and a solution between a lower polygon (black, to its right) and an upper one (grey, to its left) from the same start. The upper polygon meets the zero path first and stops there. The lower polygon arrives at the dot, so a solution does too (Proposition 5).

The same constant decides any zero path that is compared with a parabola.

**Proposition 4 (parabola test).** Let $f$ be time-monotone, let $a > 0$, and let $(\tau, \xi)$ be on the zero path, $\tau = \zeta(\xi)$. The conditions below are for $x < \xi$ and $t < \tau$ close to $\xi$ and $\tau$.

1. If $f(t, x) \ge a(t - \zeta(x))$ where $t \ge \zeta(x)$, and $\zeta(x) \le \tau - \sqrt{8(\xi - x)/a}$, then a solution arrives at $(\tau, \xi)$ from below.
2. If $f(t, x) \le a(t - \zeta(x))$, also at $x = \xi$, and $\zeta(x) \ge \tau - C\sqrt{\xi - x}$ with $C < \sqrt{8/a}$, then none does.

*Status:* proved in Lean ([statement](#in-lean)).

Part 1 says that the zero path stays behind the parabola with $c = a/8$; part 2, that it stays in front of a steeper one. In particular, for such $f$, no solution arrives where $\zeta$ has a finite slope. For the [motivating example](../4-fast-reversion.md) with any continuous path $w$, not only a Brownian one, the test reads as follows. Let $C > 0$. If $w(\xi - u) - w(\xi) \ge C\sqrt u$ for small $u > 0$, with $\sigma^2 C^2 \ge 8\kappa\theta$, a solution arrives at the level $\xi$ on the zero path. If instead $w(\xi - u) - w(\xi) \le C\sqrt u$, with $\sigma^2 C^2 < 8\kappa\theta$, none does. Both are in Lean too.

The constant $8$ is sharp in one sense: among zero paths compared with a parabola, it separates the points where solutions arrive from those where none does. But the two parts do not cover every zero path. A path that oscillates may cross these parabolas again and again as $x \to \xi$. Then the parabola test says nothing, and the curve must follow the path more closely.

*Proof.* Part 1. Take the steeper parabola $\psi$ with $\xi - \psi = \frac{a}{2}(\tau - t)^2$. The condition gives $\zeta(\psi) \le \tau - 2(\tau - t)$. So $t - \zeta(\psi) \ge \tau - t$, and $f(t, \psi) \ge a(\tau - t) = \psi'$. Part 2. We may take $C > 0$, as a larger $C$ only weakens the condition. Let $\varphi$ arrive, and let $u(s) := \xi - \varphi(\tau - s)$. As $f(t, \xi) < 0$ for $t < \tau$, $\varphi$ cannot climb to $\xi$ before $\tau$, so $u > 0$ for small $s > 0$. Also $u' = f(\tau - s, \xi - u) \le a(C\sqrt u - s)$. Write $\sqrt u = p s$. Then $2(\sqrt u)' \le aC$, so $p \le aC/2$. But also $s\ (p^2)' \le -(2p^2 - aCp + a) \le -\delta$, with $\delta := a(1 - aC^2/8) > 0$, so $p^2(s) \ge \delta \log(s_0/s)$ for $s < s_0$, which is unbounded as $s \to 0$. This is a contradiction. ∎

## Lower and upper polygons

Fix a ratio $q > 1$. Start at a point where $f = r > 0$, and draw a straight line of slope $r/q$. Stop when $f$, read along the line, has risen to $qr$ or fallen to $r/q$. This is a *corner*: start again from it, with the new value of $f$. These lines form a *lower polygon*. With the slope $qr$ instead, and the same rule for corners, they form an *upper polygon*. A solution runs between the two. A line may also stop sooner, at any point; only part 1 below needs the corners as described.

**Proposition 5.** Let $f$ be time-monotone, and let a solution, a lower polygon and an upper polygon leave the same point, where $f > 0$. At each level to which they have climbed with $f > 0$ on the way, the upper polygon comes first and the lower polygon last. So at that level, $f$ is smallest on the upper polygon and largest on the lower one. In particular:

1. if infinitely many corners of the lower polygon converge to a point, then $f = 0$ there, and a solution arrives there from below;
2. if the upper polygon climbs to a level $X$, then the solution, continued as far as possible, climbs through every level below $X$ with $f > 0$.

*Status:* proved in Lean ([statement](#in-lean)).

*Proof.* Let $S(x)$ and $T(x)$ be the times at which the upper polygon and the solution come to the level $x$. Then $S' \le 1/f(S, x)$ and $T' = 1/f(T, x)$. Where $T < S$, (N) gives $f(T, x) \le f(S, x)$, so $T' \ge S'$. So $T$ cannot fall below $S$, and by (N) $f(T, x) \ge f(S, x)$. The lower polygon is the same with the inequalities reversed. Part 1. By continuity, $f$ at the corners converges to its value at the limit. From one corner to the next it changes by the factor $q$ or $1/q$, so the limit is $0$. The polygon is a lower solution that arrives there, and Theorem 3 applies. Part 2. Up to any level below $X$ there are finitely many corners, so $f$ is at least some $m > 0$ on the upper polygon, and so on the solution. So it cannot stop below that level. ∎

The smaller $q$, the closer the lines are to the solution. They read $f$ only as a sequence of rises and falls by the factor $q$: solutions arrive on the zero path where the falls win.

## In Lean

The results of this file are all in [Appendices/](../../lean/TimeMonotoneODEs/Appendices/):

- [ArrivalTest.lean](../../lean/TimeMonotoneODEs/Appendices/ArrivalTest.lean): `arrivesFromBelow_iff_lowerSolution` is Theorem 3; `ArrivesFromBelow.of_finiteClimb` and `ArrivesFromBelow.finiteClimb` are Proposition 3.
- [ParabolaTest.lean](../../lean/TimeMonotoneODEs/Appendices/ParabolaTest.lean): `ArrivesFromBelow.of_parabola` and `not_arrivesFromBelow_of_parabola` are Proposition 4; `ArrivesFromBelow.of_sqrt_le` and `not_arrivesFromBelow_of_le_sqrt` are the test for the motivating example, and `not_arrivesFromBelow_of_holderOnWith` is its consequence for [smoother paths](f-random-arrivals.md#rougher-and-smoother-paths).
- [Polygons.lean](../../lean/TimeMonotoneODEs/Appendices/Polygons.lean): `upperPolygon_first` and `lowerPolygon_last`, then `ArrivesFromBelow.of_lowerPolygon` and `exists_eq_of_upperPolygon`, are Proposition 5 and its two parts. `IsLine` is one line; it may stop before its corner.
