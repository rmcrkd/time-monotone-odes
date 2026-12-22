# The arrival test

At which points does a solution arrive from below? This file answers for every time-monotone field, from the values of $f$ just below the point: first an exact test, then three ways to use it. Probability appears only in the last two sections. Notation is in [setting.md](setting.md).

## The question

A solution *arrives* at $(\tau, \xi)$ *from below* if it passes through it and was at a lower level at an earlier time; a curve may do the same. From such a point, (Z) alone gives uniqueness ([Proposition 2](ess-lim-sup.md#what-z-gives)). There are three cases.

1. If $f(\tau, \xi) > 0$, a solution always arrives: continue one back in time.
2. If $f(\tau, \xi) < 0$, no solution arrives: by (N), $f(t, \xi) < 0$ for all $t \le \tau$, so no solution climbs to the level $\xi$ by the time $\tau$.
3. If $f(\tau, \xi) = 0$, it depends on $f$ below $\xi$. By continuity, this is the case at every point of the graph of $\zeta$ with its jumps filled in.

## The test

A Lipschitz curve $\psi$ is *slow* if $\psi'(t) \le f(t, \psi(t))$ for almost every $t$, and *fast* if $\psi'(t) \ge f(t, \psi(t))$ for almost every $t$. Solutions are both.

**Theorem 3.** Let $f$ be time-monotone. A solution arrives at $(\tau, \xi)$ from below if and only if a slow curve does.

*Status:* proved on paper; not yet in Lean (it needs Peano's theorem).

So there is no equation to solve: to show that a solution arrives, draw one slow curve. The curve pushes a solution up to the level $\xi$, and time-monotonicity holds the solution there: when $f(\tau, \xi) = 0$, the field at the level $\xi$ is not positive before $\tau$. To show that no solution arrives, show that each one is late; fast curves do this ([below](#slow-and-fast-lines)).

*Proof.* A solution is a slow curve. Conversely, let $\psi$ be a slow curve that arrives, with $\psi(t_0) < \psi(\tau) = \xi$. If $f(\tau, \xi) > 0$, a solution arrives. Otherwise $f(t, \xi) \le 0$ for all $t \le \tau$, by (N). Let $t_1$ be the first time after $t_0$ with $\psi(t_1) = \xi$. Then $f(t_1, \xi) = 0$: if it were negative, $\psi$ would decrease just before $t_1$. By (N), $f(t, \xi) = 0$ for $t \in [t_1, \tau]$, so we may let $\psi$ wait at $\xi$ from $t_1$ to $\tau$, and $\psi \le \xi$. By Peano's theorem, the bounded continuous field $f(t, \max(\psi(t), \min(x, \xi)))$ has a solution $\varphi$ from $(t_0, \psi(t_0))$ on $[t_0, \tau]$. Where $\varphi < \psi$, $\varphi' = f(t, \psi) \ge \psi'$, so $\varphi$ cannot fall below $\psi$. Where $\varphi > \xi$, $\varphi' = f(t, \xi) \le 0$, so $\varphi$ cannot rise above $\xi$. So $\psi \le \varphi \le \xi$, $\varphi$ solves $x' = f(t, x)$, and $\varphi(\tau) = \xi$. This is the method of lower and upper solutions: $\psi$ is the lower one, and the level $\xi$ is the upper one. ∎

## Freeze time

At time $s$, the climb to $\xi$ is *finite* if $\int_{\xi - \delta}^{\xi} dx / f(s, x) < \infty$ for some $\delta > 0$, with $1/f := \infty$ where $f \le 0$. Then some solution of $y' = f(s, y)$, with time frozen at $s$, climbs to $\xi$ in finite time: the inverse of $y \mapsto \int^y dx / f(s, x)$. From $s$ on, it is a slow curve.

**Proposition 3.** Let $f$ be time-monotone.

1. If the climb to $\xi$ is finite at some time $s < \tau$, then a solution arrives at $(\tau, \xi)$ from below.
2. If a solution arrives at $(\tau, \xi)$ from below, then the climb to $\xi$ is finite at time $\tau$.

*Status:* proved on paper; not yet in Lean.

This decides every point except at most one on each level: the first time at which the climb is finite. If $f$ is strictly increasing in time, that point is the one on the zero path, and the next two sections are about it.

*Proof.* Part 1. The frozen climb, started late enough, arrives at $\xi$ before $\tau$. Let it wait there until $\tau$. Its slope is at most $f$, by (N): on the climb, $f(s, \psi) \le f(t, \psi)$, and while it waits, $0 \le f(s, \xi) \le f(t, \xi)$. Part 2. Let $\varphi(t_0) < \xi = \varphi(\tau)$ with $t_0 < \tau$. Fix $y \in (\varphi(t_0), \xi)$, let $t_1$ be the first time with $\varphi(t_1) = \xi$, and $s_1$ the last time before $t_1$ with $\varphi(s_1) = y$. For $\eta > 0$, let $G_\eta(x) := \int_y^x dz / (f(\tau, z)^+ + \eta)$. For $t \le \tau$, $\varphi' = f(t, \varphi) \le f(\tau, \varphi)^+$, so $(G_\eta \circ \varphi)' \le 1$ on $[s_1, t_1]$, and $G_\eta(\xi) \le t_1 - s_1$. Let $\eta \to 0$. ∎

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

*Status:* proved on paper; not yet in Lean.

Part 1 says that the zero path stays behind the parabola with $c = a/8$; part 2, that it stays in front of a steeper one. In particular, for such $f$, no solution arrives where $\zeta$ has a finite slope. For the [motivating example](motivating-example.md) with any continuous path $w$, not only a Brownian one, the test reads as follows. Let $C > 0$. If $w(\xi - u) - w(\xi) \ge C\sqrt u$ for small $u > 0$, with $\sigma^2 C^2 \ge 8\kappa\theta$, a solution arrives at the level $\xi$ on the zero path. If instead $w(\xi - u) - w(\xi) \le C\sqrt u$, with $\sigma^2 C^2 < 8\kappa\theta$, none does.

The constant $8$ is sharp in one sense: among zero paths compared with a parabola, it separates the points where solutions arrive from those where none does. But the two parts do not cover every zero path. A path that oscillates may cross these parabolas again and again as $x \to \xi$. Then the parabola test says nothing, and the curve must follow the path more closely.

*Proof.* Part 1. Take the steeper parabola $\psi$ with $\xi - \psi = \frac{a}{2}(\tau - t)^2$. The condition gives $\zeta(\psi) \le \tau - 2(\tau - t)$. So $t - \zeta(\psi) \ge \tau - t$, and $f(t, \psi) \ge a(\tau - t) = \psi'$. Part 2. We may take $C > 0$, as a larger $C$ only weakens the condition. Let $\varphi$ arrive, and let $u(s) := \xi - \varphi(\tau - s)$. As $f(t, \xi) < 0$ for $t < \tau$, $\varphi$ cannot climb to $\xi$ before $\tau$, so $u > 0$ for small $s > 0$. Also $u' = f(\tau - s, \xi - u) \le a(C\sqrt u - s)$. Write $\sqrt u = p s$. Then $2(\sqrt u)' \le aC$, so $p \le aC/2$. But also $s\ (p^2)' \le -(2p^2 - aCp + a) \le -\delta$, with $\delta := a(1 - aC^2/8) > 0$, so $p^2(s) \ge \delta \log(s_0/s)$ for $s < s_0$, which is unbounded as $s \to 0$. This is a contradiction. ∎

## Slow and fast lines

Fix a ratio $q > 1$. Start at a point where $f = r > 0$, and draw a straight line of slope $r/q$. Stop when $f$, read along the line, has risen to $qr$ or fallen to $r/q$. This is a *corner*: start again from it, with the new value of $f$. These lines are slow. With the slope $qr$ instead, and the same rule for corners, they are fast. A solution runs between them.

**Proposition 5.** Let $f$ be time-monotone, and let a solution, the slow lines and the fast lines leave the same point, where $f > 0$. At each level to which they have climbed with $f > 0$ on the way, the fast lines come first and the slow lines last. So at that level, $f$ is smallest on the fast lines and largest on the slow lines. In particular:

1. if infinitely many corners of the slow lines converge to a point, then $f = 0$ there, and a solution arrives there from below;
2. if the fast lines climb to a level $X$, then the solution, continued as far as possible, climbs through every level below $X$ with $f > 0$.

*Status:* proved on paper; not yet in Lean.

*Proof.* Let $S(x)$ and $T(x)$ be the times at which the fast lines and the solution come to the level $x$. Then $S' \le 1/f(S, x)$ and $T' = 1/f(T, x)$. Where $T < S$, (N) gives $f(T, x) \le f(S, x)$, so $T' \ge S'$. So $T$ cannot fall below $S$, and by (N) $f(T, x) \ge f(S, x)$. The slow lines are the same with the inequalities reversed. Part 1. By continuity, $f$ at the corners converges to its value at the limit. From one corner to the next it changes by the factor $q$ or $1/q$, so the limit is $0$. The lines form a slow curve that arrives there, and Theorem 3 applies. Part 2. Up to any level below $X$ there are finitely many corners, so $f$ is at least some $m > 0$ on the fast lines, and so on the solution. So it cannot stop below that level. ∎

The smaller $q$, the closer the lines are to the solution. They read $f$ only as a sequence of rises and falls by the factor $q$: solutions arrive on the zero path where the falls win.

## Brownian zero paths

In the [motivating example](motivating-example.md), $f(t, x) = v + \kappa(\theta t - x) + \sigma w(x)$. Let $w$ be a Brownian path on the levels $x \ge 0$. Proposition 5 decides, for all parameters, whether solutions arrive on the zero path.

**Corollary (Brownian paths).** Consider the points $(\zeta(\xi), \xi)$ of the zero path with $\xi > 0$. Almost surely:

1. if $2\kappa\theta < \sigma^2$, every interval of levels contains a $\xi$ at which a solution arrives from below;
2. if $2\kappa\theta \ge \sigma^2$, no solution arrives from below at any of them.

*Status:* proved on paper; not yet in Lean. The condition is that of [Feller 1951](#feller1951two); his theorem is not used.

We may drop the term $-\kappa x$: on bounded intervals of levels, $w(x) - \kappa x/\sigma$ has the same null events as $w$ (Cameron–Martin). So let $f = v + at + \sigma w(x)$, with $a := \kappa\theta$ and $\alpha := a/\sigma^2$. As $\zeta$ is continuous, (Z) holds, and from each point where $f > 0$ the solution is unique ([Theorem 1](uniqueness.md#statement)). So it depends only on $w$ at the levels it has passed.

**Lemma (the odds).** Follow a solution from a point where $f = r > 0$. Then $f$ doubles before it halves with odds $2^{2\alpha - 1}$, that is, with probability $p$ where $p/(1 - p) = 2^{2\alpha - 1}$, whatever $w$ was at lower levels.

*Proof.* Let $q = 2^{1/m} = 1 + \eta$. On a line of slope $\lambda r$ from a corner at the level $x$, a climb by $y$ takes the time $y/(\lambda r)$, so $f = r + ay/(\lambda r) + \sigma(w(x + y) - w(x))$. With $y = r^2 z/\sigma^2$, $f/r$ is a Brownian motion from $1$ with the constant drift $\alpha/\lambda$. Here $\lambda = q^{\pm 1}$, so the drift is $\alpha + O(\eta)$ on slow and on fast lines. A Brownian motion with drift $\delta$ rises by $u$ before it falls by $d$ with odds $(e^{2\delta d} - 1)/(1 - e^{-2\delta u})$. The rise to $q$ has $u = \eta$, and the fall to $1/q$ has $d = \eta/q$. So the odds of a rise are

$$\frac{1}{q}\ \big(1 + 2\alpha\eta + O(\eta^2)\big) = 1 + (2\alpha - 1)\ \eta + O(\eta^2).$$

The first factor says that a fall is shorter than a rise; the second, that time pushes $f$ up. They balance when $2\alpha = 1$. The corners are fresh starts for $w$, so rises and falls form a random walk, and $f$ doubles or halves when the walk is $m$ steps up or down. The odds of $m$ up before $m$ down are the $m$-th power of the odds of one step. As $\eta = (\log 2)/m + O(1/m^2)$, they tend to $2^{2\alpha - 1}$ as $m \to \infty$, on slow and on fast lines. By Proposition 5, $f$ on the solution lies between: it doubles first if it does so on the fast lines, and halves first if it does so on the slow lines. ∎

*Proof of the corollary.* Follow a solution from a point where $f = r_0 > 0$, and mark it each time $f$ has doubled or halved since the last mark. By the lemma, the values $r_0, r_1, r_2, \dots$ of $f$ at the marks form a random walk on a scale of doublings, with odds $2^{2\alpha - 1}$ of a step up.

Part 2. The odds are at least $1$, so almost surely the walk does not go to $0$, and the solution never meets the zero path. This holds at once for the solutions from all rational points where $f > 0$. Suppose that some solution arrived at $(\zeta(\xi), \xi)$ from below. On its way it passes a rational level with $f > 0$. A solution that starts at that level at a slightly earlier, rational time is no later at any level above, so $f$ on it is no larger, and it meets the zero path at or before the level $\xi$. This is a contradiction.

Part 1. The odds are less than $1$, so by the law of large numbers $r_k \le 2^{-ck}$ for some $c > 0$ and all large $k$. Let $y_k$ be the climb from mark $k$ to the next. Measure $f$ in units of $r_k$, levels in units of $r_k^2/\sigma^2$ and times in units of $r_k/\sigma^2$: then $r_k$ drops out of the equation. So the ratios $Z_k := y_k/r_k^2$ all have the same law. Its mean is finite: time only pushes $f$ up, so within each further climb by $r_k^2$ the next mark comes with at least a fixed probability. So almost surely $Z_k \le k^2$ for all large $k$, and the total climb $\sum_k r_k^2 Z_k$ is finite. So is the total time, as $f \ge r_k/2$ between marks and the climb $y_k$ takes at most the time $2y_k/r_k = 2 r_k Z_k$. So the solution arrives at a point where $f = 0$, as $f \le 2r_k \to 0$: a point of the zero path. By scaling again, the total climb is $r_0^2$ times a variable of fixed law, so it goes to $0$ in probability as $r_0 \to 0$. For an interval of levels with rational ends $x < x'$, start at the level $x$ at the times when $f = 1/n$, $n \ge 1$. Almost surely, for some $n$ the total climb is less than $x' - x$. ∎

## Rougher and smoother paths

In the Riemann–Liouville–Heston model ([McCrickerd 2021](#mccrickerd2021spatially), Definition 4.31, here with $\vartheta(t) = \theta t$), $w$ is instead a fractional derivative of a Brownian path, which is rougher; a fractional integral is smoother. Then the parameters no longer matter.

**Corollary (other paths).** Let $f(t, x) = v + \kappa(\theta t - x) + \sigma w(x)$, for any $\kappa, \theta, \sigma > 0$, and consider the points $(\zeta(\xi), \xi)$ of the zero path with $\xi > 0$.

1. *Smoother.* If $w$ is Hölder continuous on bounded intervals with an exponent above $1/2$, no solution arrives from below at any of them.
2. *Rougher.* If $w$ is a fractional Brownian path with $H < 1/2$, then almost surely every interval of levels contains a $\xi$ at which a solution arrives from below.

Part 1 covers fractional Brownian paths with $H > 1/2$ and fractional integrals, of any order, of a Brownian path. Part 2 covers its fractional derivatives of order $\tfrac12 - H$.

*Status:* proved on paper; not yet in Lean. Part 2 uses a theorem of Molchan. Part 1 is known for fractional Brownian paths: as a function of the level, the speed $V$ of a solution satisfies $dV = (\kappa\theta/V - \kappa)\ dx + \sigma\ dw$, and [Mishura and Yurchenko-Tytarenko 2018](#mishura2018fractional) show, for the same singular drift, that $V$ stays positive if $H > 1/2$. For $H < 1/2$, they show that $V$ is unlikely to meet $0$ on a given interval if $\kappa\theta$ is large.

The odds suggest why. A path with exponent $H$ changes $f$ from $r$ to $2r$ or $r/2$ over a climb of order $r^{1/H}$. The climb takes a time of order $r^{1/H - 1}$, so time pushes $f$ up by a share of order $r^{1/H - 2}$ of $r$. As $r \to 0$, this share vanishes if $H < 1/2$, and grows without bound if $H > 1/2$. Only at $H = 1/2$ is it the same at every scale, so only there do the parameters decide.

*Proof.* Part 1. For small $u$, $w(\xi - u) - w(\xi)$ is at most $C\sqrt u$ for every $C > 0$, and the parabola test applies.

Part 2. By the parabola test it is enough to find levels $\xi$ with $w(\xi - u) - w(\xi) \ge (u/2)^\gamma$ for small $u > 0$ and some $\gamma < 1/2$. Fix $\gamma \in (H, 1/2)$ and an interval $[x_0, x_1]$ of levels. Let $M(x) := \max_{[x_0, x]} (w(x_0) - w)$ be the depth of the path so far. Each depth $b \in (0, M(x_1)]$ is first attained at one level $\xi$, a *new minimum* of $w$. There $w(\xi - u) - w(\xi) \ge M(\xi) - M(\xi - u)$. We show that this is at least $(u/2)^\gamma$ for small $u$, for almost every depth $b$ whose new minimum is above $x_0 + h$, where $h > 0$ is fixed.

Let $u = 2^{-n} \le h$. Cut $[x_0 + h, x_1]$ into cells of length $u$, and call the depth $b$ *bad* for $u$ if $M(\xi) - M(\xi - u) < u^\gamma$. Two facts are enough.

- *Each cell has few bad depths.* If $\xi$ is in the cell $[x, x + u]$, then $M(\xi - u) \le M(x) \le M(\xi)$, so its bad depths lie between $M(x)$ and $M(x) + u^\gamma$.
- *Few cells have a new minimum.* Let $\varepsilon > 0$ be small. Up to a negligible probability, $w$ varies by at most $u^{H - \varepsilon}$ on the cell, so if the cell has a new minimum, $w \ge w(x) - 2u^{H - \varepsilon}$ on $[x_0, x]$. Seen backwards from $x$, this is a fractional Brownian path that stays above $-2u^{H - \varepsilon}$ over a length of at least $h$. A fractional Brownian path stays above $-\delta$ over a fixed length with probability $\delta^{(1 - H)/H + o(1)}$ as $\delta \to 0$ ([Molchan 1999](#molchan1999maximum)). So the cell has a new minimum with probability at most $u^{1 - H - \varepsilon'}$ for small $u$, where $\varepsilon' \to 0$ with $\varepsilon$.

There are at most $C/u$ cells, so the bad depths for $u$ have mean total length at most $C u^{\gamma - H - \varepsilon'}$. For small $\varepsilon$ the sum over $n$ is finite, so almost surely almost every depth is bad for only finitely many $n$. As $M$ is non-decreasing, the values of $u$ between $2^{-n}$ and $2^{-n + 1}$ follow. Almost surely, such depths exist for small $h$, as $M(x_0 + h) \to 0 < M(x_1)$. Now take all intervals with rational ends.

For the fractional derivative, extend the Brownian path to the levels below $0$ by an independent one; the law of $w$ does not change. Then $w$ is a positive multiple of a fractional Brownian path plus a path that is smooth above the level $0$ (the formula of Mandelbrot and Van Ness). The smooth path changes $w(\xi - u) - w(\xi)$ by at most a multiple of $u$, so the same levels pass the parabola test. ∎

In both corollaries, the levels where solutions arrive are exceptional: at a given level $\xi$, almost surely, none does. Otherwise $w(\xi - u) - w(\xi) \ge -\kappa\delta/\sigma$ for all $u \le \delta$ and every small $\delta$ (Proposition 3, part 2). By scaling, this has the probability that a fractional Brownian path stays above $-\kappa\delta^{1 - H}/\sigma$ over the length $1$, which goes to $0$ with $\delta$. For the fractional derivative, the smooth path only makes the constant larger.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)

<a id="mishura2018fractional" name="mishura2018fractional"></a>Yuliya Mishura and Anton Yurchenko-Tytarenko (2018). Fractional Cox–Ingersoll–Ross process with non-zero “mean”. *Modern Stochastics: Theory and Applications* 5, 99–111. [doi:10.15559/18-vmsta97](https://doi.org/10.15559/18-vmsta97)

<a id="molchan1999maximum" name="molchan1999maximum"></a>G. M. Molchan (1999). Maximum of a fractional Brownian motion: probabilities of small values. *Communications in Mathematical Physics* 205, 97–111. [doi:10.1007/s002200050669](https://doi.org/10.1007/s002200050669)
