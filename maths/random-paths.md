# Arrivals on random zero paths

Where do solutions arrive from below when the zero path is random? The tests in [arrival-test.md](arrival-test.md) need no probability; here their conditions are checked for Brownian paths, and for rougher and smoother ones. Notation is in [setting.md](setting.md).

## Brownian zero paths

In the [motivating example](motivating-example.md), $f(t, x) = v + \kappa(\theta t - x) + \sigma w(x)$. Let $w$ be a Brownian path on the levels $x \ge 0$. [Proposition 5](arrival-test.md#slow-and-fast-lines) decides, for all parameters, whether solutions arrive on the zero path.

**Corollary (Brownian paths).** Consider the points $(\zeta(\xi), \xi)$ of the zero path with $\xi > 0$. Almost surely:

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

Part 1. The odds are less than $1$, so by the law of large numbers $r_k \le 2^{-ck}$ for some $c > 0$ and all large $k$. Let $y_k$ be the climb from mark $k$ to the next. Measure $f$ in units of $r_k$, levels in units of $r_k^2/\sigma^2$ and times in units of $r_k/\sigma^2$: then $r_k$ drops out of the equation. So the ratios $Z_k := y_k/r_k^2$ all have the same law. Its mean is finite: time only pushes $f$ up, so within each further climb by $r_k^2$ the next mark comes with at least a fixed probability. So almost surely $Z_k \le k^2$ for all large $k$, and the total climb $\sum_k r_k^2 Z_k$ is finite. So is the total time, as $f \ge r_k/2$ between marks and the climb $y_k$ takes at most the time $2y_k/r_k = 2 r_k Z_k$. So the solution arrives at a point where $f = 0$, as $f \le 2r_k \to 0$: a point of the zero path. By scaling again, the total climb is $r_0^2$ times a variable of fixed law, so it goes to $0$ in probability as $r_0 \to 0$. For an interval of levels with rational ends $x < x'$, start at the level $x$ at the times when $f = 1/n$, $n \ge 1$. Almost surely, for some $n$ the total climb is less than $x' - x$. ∎

## Rougher and smoother paths

In the Riemann–Liouville–Heston model ([McCrickerd 2021](#mccrickerd2021spatially), Definition 4.31, here with $\vartheta(t) = \theta t$), $w$ is instead a fractional derivative of a Brownian path, which is rougher; a fractional integral is smoother. Then the parameters no longer matter.

**Corollary (other paths).** Let $f(t, x) = v + \kappa(\theta t - x) + \sigma w(x)$, for any $\kappa, \theta, \sigma > 0$, and consider the points $(\zeta(\xi), \xi)$ of the zero path with $\xi > 0$.

1. *Smoother.* If $w$ is Hölder continuous on bounded intervals with an exponent above $1/2$, no solution arrives from below at any of them.
2. *Rougher.* If $w$ is a fractional Brownian path with $H < 1/2$, then almost surely every interval of levels contains a $\xi$ at which a solution arrives from below.

Part 1 covers fractional Brownian paths with $H > 1/2$ and fractional integrals, of any order, of a Brownian path. Part 2 covers its fractional derivatives of order $\tfrac12 - H$.

*Status:* part 1 is proved in Lean ([`not_arrivesFromBelow_of_holderOnWith`](../lean/TimeMonotoneODEs/Further/ParabolaTest.lean)), part 2 on paper, with a theorem of Molchan. A special case close to part 1 is known: fractional Cox–Ingersoll–Ross processes, a different model whose square root also has the drift $1/V$, stay positive for $H > 1/2$ ([Mishura and Yurchenko-Tytarenko 2018](#mishura2018fractional)).

The odds suggest why. A path with exponent $H$ changes $f$ from $r$ to $2r$ or $r/2$ over a climb of order $r^{1/H}$. The climb takes a time of order $r^{1/H - 1}$, so time pushes $f$ up by a share of order $r^{1/H - 2}$ of $r$. As $r \to 0$, this share vanishes if $H < 1/2$, and grows without bound if $H > 1/2$. Only at $H = 1/2$ is it the same at every scale, so only there do the parameters decide.

*Proof.* Part 1. For small $u$, $w(\xi - u) - w(\xi)$ is at most $C\sqrt u$ for every $C > 0$, and the [parabola test](arrival-test.md#a-simple-zero-path-a-parabola) applies.

Part 2. By the parabola test it is enough to find levels $\xi$ with $w(\xi - u) - w(\xi) \ge (u/2)^\gamma$ for small $u > 0$ and some $\gamma < 1/2$. Fix $\gamma \in (H, 1/2)$ and an interval $[x_0, x_1]$ of levels. Let $M(x) := \max_{[x_0, x]} (w(x_0) - w)$ be the depth of the path so far. Each depth $b \in (0, M(x_1)]$ is first attained at one level $\xi$, a *new minimum* of $w$. There $w(\xi - u) - w(\xi) \ge M(\xi) - M(\xi - u)$. We show that this is at least $(u/2)^\gamma$ for small $u$, for almost every depth $b$ whose new minimum is above $x_0 + h$, where $h > 0$ is fixed.

Let $u = 2^{-n} \le h$. Cut $[x_0 + h, x_1]$ into cells of length $u$, and call the depth $b$ *bad* for $u$ if $M(\xi) - M(\xi - u) < u^\gamma$. Two facts are enough.

- *Each cell has few bad depths.* If $\xi$ is in the cell $[x, x + u]$, then $M(\xi - u) \le M(x) \le M(\xi)$, so its bad depths lie between $M(x)$ and $M(x) + u^\gamma$.
- *Few cells have a new minimum.* Let $\varepsilon > 0$ be small. Up to a negligible probability, $w$ varies by at most $u^{H - \varepsilon}$ on the cell, so if the cell has a new minimum, $w \ge w(x) - 2u^{H - \varepsilon}$ on $[x_0, x]$. Seen backwards from $x$, this is a fractional Brownian path that stays above $-2u^{H - \varepsilon}$ over a length of at least $h$. A fractional Brownian path stays above $-\delta$ over a fixed length with probability $\delta^{(1 - H)/H + o(1)}$ as $\delta \to 0$ ([Molchan 1999](#molchan1999maximum)). So the cell has a new minimum with probability at most $u^{1 - H - \varepsilon'}$ for small $u$, where $\varepsilon' \to 0$ with $\varepsilon$.

There are at most $C/u$ cells, so the bad depths for $u$ have mean total length at most $C u^{\gamma - H - \varepsilon'}$. For small $\varepsilon$ the sum over $n$ is finite, so almost surely almost every depth is bad for only finitely many $n$. As $M$ is non-decreasing, the values of $u$ between $2^{-n}$ and $2^{-n + 1}$ follow. Almost surely, such depths exist for small $h$, as $M(x_0 + h) \to 0 < M(x_1)$. Now take all intervals with rational ends.

For the fractional derivative, extend the Brownian path to the levels below $0$ by an independent one; the law of $w$ does not change. Then $w$ is a positive multiple of a fractional Brownian path plus a path that is smooth above the level $0$ (the formula of Mandelbrot and Van Ness). The smooth path changes $w(\xi - u) - w(\xi)$ by at most a multiple of $u$, so the same levels pass the parabola test. ∎

In both corollaries, the levels where solutions arrive are exceptional: at a given level $\xi$, almost surely, none does. Otherwise $w(\xi - u) - w(\xi) \ge -\kappa\delta/\sigma$ for all $u \le \delta$ and every small $\delta$ ([Proposition 3](arrival-test.md#freeze-time), part 2). By scaling, this has the probability that a fractional Brownian path stays above $-\kappa\delta^{1 - H}/\sigma$ over the length $1$, which goes to $0$ with $\delta$. For the fractional derivative, the smooth path only makes the constant larger.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)

<a id="mishura2018fractional" name="mishura2018fractional"></a>Yuliya Mishura and Anton Yurchenko-Tytarenko (2018). Fractional Cox–Ingersoll–Ross process with non-zero “mean”. *Modern Stochastics: Theory and Applications* 5, 99–111. [doi:10.15559/18-vmsta97](https://doi.org/10.15559/18-vmsta97)

<a id="molchan1999maximum" name="molchan1999maximum"></a>G. M. Molchan (1999). Maximum of a fractional Brownian motion: probabilities of small values. *Communications in Mathematical Physics* 205, 97–111. [doi:10.1007/s002200050669](https://doi.org/10.1007/s002200050669)
