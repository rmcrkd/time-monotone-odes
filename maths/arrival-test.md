# The arrival test

At which points does a solution arrive from below? This file answers for every time-monotone field, from the values of $f$ just below the point: first an exact test, then three ways to use it. Probability appears only in the last section. Notation is in [setting.md](setting.md).

## The question

A solution *arrives* at $(\tau, \xi)$ *from below* if it passes through it and was at a lower level at an earlier time; a curve may do the same. From such a point, (Z) alone gives uniqueness ([Proposition 3](ess-lim-sup.md#what-z-gives)). There are three cases.

1. If $f(\tau, \xi) > 0$, a solution always arrives: continue one back in time.
2. If $f(\tau, \xi) < 0$, no solution arrives: by (N), $f(t, \xi) < 0$ for all $t \le \tau$, so no solution climbs to the level $\xi$ by the time $\tau$.
3. If $f(\tau, \xi) = 0$, it depends on $f$ below $\xi$. By continuity, this is the case at every point of the graph of $\zeta$ with its jumps filled in.

## The test

A Lipschitz curve $\psi$ is *slow* if $\psi'(t) \le f(t, \psi(t))$ for almost every $t$, and *fast* if $\psi'(t) \ge f(t, \psi(t))$ for almost every $t$. Solutions are both.

**Theorem 3.** Let $f$ be time-monotone. A solution arrives at $(\tau, \xi)$ from below if and only if a slow curve does.

*Status:* proved on paper; not in Lean (it needs Peano's theorem).

So there is no equation to solve: to show that a solution arrives, draw one slow curve. The curve pushes a solution up to the level $\xi$, and time-monotonicity holds the solution there: when $f(\tau, \xi) = 0$, the field at the level $\xi$ is not positive before $\tau$. To show that no solution arrives, show that each one is late; fast curves do this ([below](#slow-and-fast-lines)).

*Proof.* A solution is a slow curve. Conversely, let $\psi$ be a slow curve that arrives, with $\psi(t_0) < \psi(\tau) = \xi$. If $f(\tau, \xi) > 0$, a solution arrives. Otherwise $f(t, \xi) \le 0$ for all $t \le \tau$, by (N). Let $a$ be the first time after $t_0$ with $\psi(a) = \xi$. Then $f(a, \xi) = 0$: if it were negative, $\psi$ would decrease just before $a$. By (N), $f(t, \xi) = 0$ for $t \in [a, \tau]$, so we may let $\psi$ wait at $\xi$ from $a$ to $\tau$, and $\psi \le \xi$. By Peano's theorem, the bounded continuous field $f(t, \max(\psi(t), \min(x, \xi)))$ has a solution $\varphi$ from $(t_0, \psi(t_0))$ on $[t_0, \tau]$. Where $\varphi < \psi$, $\varphi' = f(t, \psi) \ge \psi'$, so $\varphi$ cannot fall below $\psi$. Where $\varphi > \xi$, $\varphi' = f(t, \xi) \le 0$, so $\varphi$ cannot rise above $\xi$. So $\psi \le \varphi \le \xi$, $\varphi$ solves $x' = f(t, x)$, and $\varphi(\tau) = \xi$. This is the method of lower and upper solutions: $\psi$ is the lower one, and the level $\xi$ is the upper one. ∎

## Freeze time

At time $s$, the climb to $\xi$ is *finite* if $\int_{\xi - \delta}^{\xi} dx / f(s, x) < \infty$ for some $\delta > 0$, with $1/f := \infty$ where $f \le 0$. Then some solution of $y' = f(s, y)$, with time frozen at $s$, climbs to $\xi$ in finite time: the inverse of $y \mapsto \int^y dx / f(s, x)$. From $s$ on, it is a slow curve.

**Proposition 2.** Let $f$ be time-monotone.

1. If the climb to $\xi$ is finite at some time $s < \tau$, then a solution arrives at $(\tau, \xi)$ from below.
2. If a solution arrives at $(\tau, \xi)$ from below, then the climb to $\xi$ is finite at time $\tau$.

*Status:* proved on paper; not in Lean.

This decides every point except at most one on each level: the first time at which the climb is finite. If $f$ is strictly increasing in time, that point is the one on the zero path, and the next two sections are about it.

*Proof.* Part 1. The frozen climb, started late enough, arrives at $\xi$ before $\tau$. Let it wait there until $\tau$. Its slope is at most $f$, by (N): on the climb, $f(s, \psi) \le f(t, \psi)$, and while it waits, $0 \le f(s, \xi) \le f(t, \xi)$. Part 2. Let $\varphi(t_0) < \xi = \varphi(\tau)$ with $t_0 < \tau$. Fix $y \in (\varphi(t_0), \xi)$, let $a$ be the first time with $\varphi(a) = \xi$, and $b < a$ the last time before $a$ with $\varphi(b) = y$. For $\eta > 0$, let $G_\eta(x) := \int_y^x dz / (f(\tau, z)^+ + \eta)$. For $t \le \tau$, $\varphi' = f(t, \varphi) \le f(\tau, \varphi)^+$, so $(G_\eta \circ \varphi)' \le 1$ on $[b, a]$, and $G_\eta(\xi) \le a - b$. Let $\eta \to 0$. ∎

## A simple zero path: a parabola

Let $f(t, x) = a\ (t - \zeta(x))$ with $a > 0$, and let the zero path, below its point $(\tau, \xi)$, be the parabola $\xi - x = c\ (\tau - t)^2$, $t \le \tau$. Does a solution arrive at $(\tau, \xi)$?

- If $c \le a/8$, the parabola is flat enough: a solution arrives.
- If $c > a/8$, it is too steep: every solution from below comes to the level $\xi$ after $\tau$.

<p align="center"><img alt="Left: the zero path is a flat parabola, and solutions arrive at its top. Middle: a steeper parabola, and every solution passes its top too late. Right: a Brownian zero path, and a solution between slow lines and fast lines from the same start" src="../figures/arrival_test.svg"></p>

*Left and middle:* the two cases, with solutions from three starts. *Right:* a Brownian zero path, and a solution between slow lines (black, to its right) and fast lines (grey, to its left) from the same start. The fast lines meet the zero path first and stop there. The slow lines arrive at the dot, so a solution does too (Proposition 5).

The same constant decides any zero path that is compared with a parabola.

**Proposition 4 (parabola test).** Let $f$ be time-monotone, let $a > 0$, and let $(\tau, \xi)$ be on the zero path, $\tau = \zeta(\xi)$. The conditions below are for $x < \xi$ and $t < \tau$ close to $\xi$ and $\tau$.

1. If $f(t, x) \ge a(t - \zeta(x))$ where $t \ge \zeta(x)$, and $\zeta(x) \le \tau - \sqrt{8(\xi - x)/a}$, then a solution arrives at $(\tau, \xi)$ from below.
2. If $f(t, x) \le a(t - \zeta(x))$, also at $x = \xi$, and $\zeta(x) \ge \tau - C\sqrt{\xi - x}$ with $C < \sqrt{8/a}$, then none does.

*Status:* proved on paper; not in Lean.

Part 1 says that the zero path stays behind the parabola with $c = a/8$; part 2, that it stays in front of a steeper one. In particular, for such $f$, no solution arrives where $\zeta$ has a finite slope. For the [motivating example](motivating-example.md) with any continuous path $w$, not only a Brownian one, the test reads as follows. Let $C > 0$. If $w(\xi - u) - w(\xi) \ge C\sqrt u$ for small $u > 0$, with $\sigma^2 C^2 \ge 8\kappa\theta$, a solution arrives at the level $\xi$ on the zero path. If instead $w(\xi - u) - w(\xi) \le C\sqrt u$, with $\sigma^2 C^2 < 8\kappa\theta$, none does.

The constant $8$ is sharp in one sense: among zero paths compared with a parabola, it separates the points where solutions arrive from those where none does. But the two parts do not cover every zero path. A path that oscillates may cross these parabolas again and again as $x \to \xi$. Then the parabola test says nothing, and the curve must follow the path more closely.

*Proof.* Part 1. Take the steeper parabola $\psi$ with $\xi - \psi = \frac{a}{2}(\tau - t)^2$. The condition gives $\zeta(\psi) \le \tau - 2(\tau - t)$. So $t - \zeta(\psi) \ge \tau - t$, and $f(t, \psi) \ge a(\tau - t) = \psi'$. Part 2. We may take $C > 0$, as a larger $C$ only weakens the condition. Let $\varphi$ arrive, and let $u(s) := \xi - \varphi(\tau - s)$. As $f(t, \xi) < 0$ for $t < \tau$, $\varphi$ cannot climb to $\xi$ before $\tau$, so $u > 0$ for small $s > 0$. Also $u' = f(\tau - s, \xi - u) \le a(C\sqrt u - s)$. Write $\sqrt u = p s$. Then $2(\sqrt u)' \le aC$, so $p \le aC/2$. But also $s\ (p^2)' \le -(2p^2 - aCp + a) \le -\delta$, with $\delta := a(1 - aC^2/8) > 0$, so $p^2(s) \ge \delta \log(s_0/s)$ for $s < s_0$, which is unbounded as $s \to 0$. This is a contradiction. ∎

## Slow and fast lines

Fix a ratio $q > 1$. Start at a point where $f = r > 0$, and draw a straight line of slope $r/q$. Stop when $f$, read along the line, has risen to $qr$ or fallen to $r/q$. This is a *corner*: start again from it, with the new value of $f$. These lines are slow. With the slope $qr$ instead, and the same rule for corners, they are fast. A solution runs between them.

**Proposition 5.** Let $f$ be time-monotone, and let a solution, the slow lines and the fast lines leave the same point, where $f > 0$. At each level to which they have climbed with $f > 0$ on the way, the fast lines come first and the slow lines last. So at that level, $f$ is smallest on the fast lines and largest on the slow lines. In particular:

1. if infinitely many corners of the slow lines converge to a point, then $f = 0$ there, and a solution arrives there from below;
2. if the fast lines climb to a level $X$, then the solution, continued as far as possible, climbs through every level below $X$ with $f > 0$.

*Status:* proved on paper; not in Lean.

*Proof.* Let $S(x)$ and $T(x)$ be the times at which the fast lines and the solution come to the level $x$. Then $S' \le 1/f(S, x)$ and $T' = 1/f(T, x)$. Where $T < S$, (N) gives $f(T, x) \le f(S, x)$, so $T' \ge S'$. So $T$ cannot fall below $S$, and by (N) $f(T, x) \ge f(S, x)$. The slow lines are the same with the inequalities reversed. Part 1. By continuity, $f$ at the corners converges to its value at the limit. From one corner to the next it changes by the factor $q$ or $1/q$, so the limit is $0$. The lines form a slow curve that arrives there, and Theorem 3 applies. Part 2. Up to any level below $X$ there are finitely many corners, so $f$ is at least some $m > 0$ on the fast lines, and so on the solution. So it cannot stop below that level. ∎

The smaller $q$, the closer the lines are to the solution. They read $f$ only as a sequence of rises and falls by the factor $q$: solutions arrive on the zero path where the falls win.

## Brownian zero paths

In the [motivating example](motivating-example.md), $f(t, x) = v + \kappa(\theta t - x) + \sigma w(x)$. Let $w$ be a Brownian path on the levels $x \ge 0$. Proposition 5 decides, for all parameters, whether solutions arrive on the zero path.

**Corollary.** Consider the points $(\zeta(\xi), \xi)$ of the zero path with $\xi > 0$. Almost surely:

1. if $2\kappa\theta < \sigma^2$, every interval of levels contains a $\xi$ at which a solution arrives from below;
2. if $2\kappa\theta \ge \sigma^2$, no solution arrives from below at any of them.

*Status:* proved on paper. The condition is that of [Feller 1951](#feller1951two); his theorem is not used.

We may drop the term $-\kappa x$: on bounded intervals of levels, $w(x) - \kappa x/\sigma$ has the same null events as $w$ (Cameron–Martin). So let $f = v + at + \sigma w(x)$, with $a := \kappa\theta$ and $\alpha := a/\sigma^2$. As $\zeta$ is continuous, (Z) holds, and from each point where $f > 0$ the solution is unique ([Theorem 1](uniqueness.md#statement)). So it depends only on $w$ at the levels it has passed.

**Lemma (the odds).** Follow a solution from a point where $f = r > 0$. Then $f$ doubles before it halves with odds $2^{2\alpha - 1}$, that is, with probability $p$ where $p/(1 - p) = 2^{2\alpha - 1}$, whatever $w$ was at lower levels.

*Proof.* Let $q = 2^{1/m} = 1 + \eta$. On a line of slope $\lambda r$ from a corner at the level $x$, a climb by $y$ takes the time $y/(\lambda r)$, so $f = r + ay/(\lambda r) + \sigma(w(x + y) - w(x))$. With $y = r^2 z/\sigma^2$, $f/r$ is a Brownian motion from $1$ with the constant drift $\alpha/\lambda$. Here $\lambda = q^{\pm 1}$, so the drift is $\alpha + O(\eta)$ on slow and on fast lines. A Brownian motion with drift $\delta$ rises by $u$ before it falls by $d$ with odds $(e^{2\delta d} - 1)/(1 - e^{-2\delta u})$. The rise to $q$ has $u = \eta$, and the fall to $1/q$ has $d = \eta/q$. So the odds of a rise are

$$\frac{1}{q}\ \big(1 + 2\alpha\eta + O(\eta^2)\big) = 1 + (2\alpha - 1)\ \eta + O(\eta^2).$$

The first factor says that a fall is shorter than a rise; the second, that time pushes $f$ up. They balance when $2\alpha = 1$. The corners are fresh starts for $w$, so rises and falls form a random walk, and $f$ doubles or halves when the walk is $m$ steps up or down. The odds of $m$ up before $m$ down are the $m$-th power of the odds of one step. As $\eta = (\log 2)/m + O(1/m^2)$, they tend to $2^{2\alpha - 1}$ as $m \to \infty$, on slow and on fast lines. By Proposition 5, $f$ on the solution lies between: it doubles first if it does so on the fast lines, and halves first if it does so on the slow lines. ∎

*Proof of the corollary.* Follow a solution from a point where $f = r_0 > 0$, and mark it each time $f$ has doubled or halved since the last mark. By the lemma, the values $r_0, r_1, r_2, \dots$ of $f$ at the marks form a random walk on a scale of doublings, with odds $2^{2\alpha - 1}$ of a step up.

Part 2. The odds are at least $1$, so almost surely the walk does not go to $0$, and the solution never meets the zero path. This holds at once for the solutions from all rational points where $f > 0$. Suppose that some solution arrived at $(\zeta(\xi), \xi)$ from below. On its way it passes a rational level with $f > 0$. A solution that starts at that level at a slightly earlier, rational time is no later at any level above, so $f$ on it is no larger, and it meets the zero path at or before the level $\xi$. This is a contradiction.

Part 1. The odds are less than $1$, so by the law of large numbers $r_k \le 2^{-ck}$ for some $c > 0$ and all large $k$. Let $y_k$ be the climb from mark $k$ to the next. By scaling, the ratios $Z_k := y_k/r_k^2$ all have the same law. Its mean is finite: time only pushes $f$ up, so within each further climb by $r_k^2$ the next mark comes with at least a fixed probability. So almost surely $Z_k \le k^2$ for all large $k$, and the total climb $\sum_k r_k^2 Z_k$ is finite. So is the total time, as $f \ge r_k/2$ between marks and the climb $y_k$ takes at most the time $2y_k/r_k = 2 r_k Z_k$. So the solution arrives at a point where $f = 0$, on the zero path. By scaling again, the total climb is $r_0^2$ times a variable of fixed law, so it goes to $0$ in probability as $r_0 \to 0$. For an interval of levels with rational ends $x < x'$, start at the level $x$ at the times when $f = 1/n$, $n \ge 1$. Almost surely, for some $n$ the total climb is less than $x' - x$. ∎

The levels in part 1 are exceptional: at a given level, almost surely, $w(\xi - u) - w(\xi) < -\kappa u/\sigma$ for arbitrarily small $u > 0$, and no solution arrives (Proposition 2, part 2).

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)
