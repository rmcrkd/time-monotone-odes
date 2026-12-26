# Arrivals on random paths

Where do solutions of the [motivating example](4-motivating-example.md) arrive on the zero path, when its path $w$ is random? The tests in [e-arrival-test.md](e-arrival-test.md) need no probability; here they are applied to Brownian paths, and to rougher and smoother ones. Notation is in [1-setting.md](1-setting.md).

## Brownian zero paths

In the [motivating example](4-motivating-example.md), $f(t, x) = v + \kappa(\theta t - x) + \sigma w(x)$. Let $w$ be a Brownian path on the levels $x \ge 0$. [Proposition 5](e-arrival-test.md#slow-and-fast-lines) decides, for all parameters, whether solutions arrive on the zero path.

**Corollary (Brownian paths).** Consider the points $(\zeta(\xi), \xi)$ of the zero path with $\xi > 0$. Almost surely:

1. if $2\kappa\theta < \sigma^2$, every interval of levels contains a $\xi$ at which a solution arrives from below;
2. if $2\kappa\theta \ge \sigma^2$, no solution arrives from below at any of them.

*Status:* proved in Lean ([statement](#in-lean)). The condition is that of [Feller 1951](#feller1951two); his theorem is not used.

*Proof.* Let $a := \kappa\theta$. We draw slow and fast lines with their corners on a grid of levels, and follow $f$ from corner to corner.

*The chain.* Fix a level $x_0 \ge 0$, a value $r_0 > 0$, a height $X$ and a ratio $q > 1$. Start at the level $x_0$, at the time when $f = r_0$, and put the corners at the levels $x_0 + nh$, with $h = X/m$. As $w$ is continuous, on every fine grid $f$ stays within the factor $q$ along each line, as long as $f \ge \delta$ at its start, where $\delta > 0$ is fixed. A climb by $h$ takes the time $qh/r$ on a slow line and $h/(qr)$ on a fast line. So the values of $f$ at the corners are a Markov chain,

$$r \mapsto r + h\Big(\frac{A}{r} - \kappa\Big) + \sigma\sqrt{h}\ N, \qquad A = qa \ \text{(slow lines)}, \quad A = a/q \ \text{(fast lines)},$$

with an independent standard normal $N$ at each step.

*One step.* Let $g$ be smooth on $(0, \infty)$, cut off below $\delta/2$. By Taylor's theorem, one step from $r \in (\delta, \rho)$ changes the mean of $g$ by $h\ (Lg(r) + o(1))$ as $h \to 0$, uniformly in $r$, where

$$Lg := \Big(\frac{A}{r} - \kappa\Big) g' + \frac{\sigma^2}{2} g''.$$

We stop the chain when it leaves $(\delta, \rho)$, and add up the steps.

*Part 1.* Take $q$ so close to $1$ that $A = qa$ satisfies $2A < \sigma^2$. Let $p := \tfrac12(1 - 2A/\sigma^2)$, $g := r^p$ and $\rho := 1$. Then $Lg = -\tfrac12 p^2\sigma^2 r^{p - 2} - \kappa p\ r^{p - 1}$, which is at most $-\tfrac12 p^2\sigma^2$ on $(\delta, 1)$. So the mean of $g$ never exceeds $r_0^p$, and it falls at a fixed rate as long as the chain is in $(\delta, 1)$. Hence the chain leaves at $1$ or above with probability at most $r_0^p$, and is still in $(\delta, 1)$ after the height $X$ with probability at most a multiple of $r_0^p$. Together: on every fine grid, it stays above $\delta$ over the height $X$ with probability at most $K r_0^p$, where $K$ does not depend on $\delta$ or $r_0$.

Now suppose that no solution arrives on the zero path at a level in $(x_0, x_0 + X]$. Then the solution from the start climbs through all these levels, and by compactness $f \ge 2\delta$ on it for some $\delta > 0$. By [Proposition 5](e-arrival-test.md#slow-and-fast-lines), $f$ is at least as large on the slow lines, so the chain stays above $\delta$ on every fine grid. For each $\delta$ this has probability at most $K r_0^p$, and so has the union over $\delta$, as these events grow when $\delta$ falls. As $r_0$ is arbitrary, the probability is $0$. Take all rational $x_0$ and $X$.

*Part 2.* Let $g := -\log r + (r - e)^2$ with $e := \kappa/a$. For $A = a/q \ge a/2$,

$$Lg = \frac{\sigma^2/2 - A}{r^2} + \frac{\kappa - 2eA}{r} + 2A - 2\kappa r + 2e\kappa + \sigma^2.$$

The second term is at most $0$. As $\sigma^2 \le 2a$, the first is at most $(a - A)/\delta^2 \le 1$ if $q$ is close enough to $1$, given $\delta$. So $Lg$ is bounded above by a constant that does not depend on $\delta$ or $\rho$. Up to a constant, $g$ is at least $\log(1/\delta)$ where the chain leaves $(\delta, \rho)$, if $\rho$ is large. So, on every fine grid, the chain falls to $\delta$ within the height $X$ with probability at most $C/\log(1/\delta)$, where $C$ does not depend on $\delta$.

Now suppose that a solution arrives at $(\zeta(\xi), \xi)$ from below, with $\xi > 0$. On its way it passes a rational level $x_0 \ge 0$ at a point where $f > r_0 > 0$, with $r_0$ rational. Take a whole number $X \ge \xi - x_0$. The fast lines from the level $x_0$ with $f = r_0$ start earlier, so they come to each level first, and $f$ is no larger on them. If they climbed to the level $\xi$ with $f \ge \delta$ at the corners, $f$ would be positive on them there, and so at $(\zeta(\xi), \xi)$, where it is $0$. So for every $\delta > 0$ and $q > 1$, the chain falls to $\delta$ within the height $X$ on every fine grid. For each of the countably many $(x_0, r_0, X)$, this has probability at most $C/\log(1/\delta)$ for every $\delta$, so $0$. ∎

**Remark (the odds).** Let $\alpha := a/\sigma^2$. Without the term $-\kappa$, which does not matter near the zero path, and with $q = 1$, the function $g = r^{1 - 2\alpha}$ has $Lg = 0$ (if $2\alpha = 1$, take $g = \log r$). So the mean of $g(f)$ stays constant along the solution, and $f$ doubles before it halves with odds $2^{2\alpha - 1}$, at every scale. Falls win if $2\alpha < 1$; at $2\alpha = 1$ the two balance, and $f$ does not get to $0$. The proof does not use this. The two calculations, $Lg = 0$ and the odds, are in Lean ([statement](#in-lean)); the step between them, that the mean stays constant along the solution, is on paper: it needs Itô's formula, which Mathlib does not have.

## Rougher and smoother paths

In the Riemann–Liouville–Heston model ([McCrickerd 2021](#mccrickerd2021spatially), Definition 4.31, here with $\vartheta(t) = \theta t$), $w$ is instead a fractional derivative of a Brownian path, which is rougher; a fractional integral is smoother. Then the parameters no longer matter.

**Corollary (other paths).** Let $f(t, x) = v + \kappa(\theta t - x) + \sigma w(x)$, for any $\kappa, \theta, \sigma > 0$, and consider the points $(\zeta(\xi), \xi)$ of the zero path with $\xi > 0$.

1. *Smoother.* If $w$ is Hölder continuous on bounded intervals with an exponent above $1/2$, no solution arrives from below at any of them.
2. *Rougher.* If $w$ is a fractional Brownian path with $H < 1/2$, then almost surely every interval of levels contains a $\xi$ at which a solution arrives from below.

Part 1 covers fractional Brownian paths with $H > 1/2$ and fractional integrals, of any order, of a Brownian path. Part 2 covers its fractional derivatives of order $\tfrac12 - H$.

*Status:* part 1 is proved in Lean ([`not_arrivesFromBelow_of_holderOnWith`](../lean/TimeMonotoneODEs/Further/ParabolaTest.lean)), and so is part 2, from two estimates for the random path ([`ae_exists_arrivesFromBelow_of_rough`](../lean/TimeMonotoneODEs/Further/RoughArrivals.lean)). That fractional Brownian paths have both estimates is on paper: it is a theorem of Molchan, and a standard bound on their oscillation. A special case close to part 1 is known: fractional Cox–Ingersoll–Ross processes, a different model, stay positive for $H > 1/2$ ([Mishura and Yurchenko-Tytarenko 2018](#mishura2018fractional)).

The same scaling suggests why. A path with exponent $H$ changes $f$ from $r$ to $2r$ or $r/2$ over a climb of order $r^{1/H}$. The climb takes a time of order $r^{1/H - 1}$, so time pushes $f$ up by a share of order $r^{1/H - 2}$ of $r$. As $r \to 0$, this share vanishes if $H < 1/2$, and grows without bound if $H > 1/2$. Only at $H = 1/2$ is it the same at every scale, so only there do the parameters decide.

*Proof.* Part 1. For small $u$, $w(\xi - u) - w(\xi)$ is at most $C\sqrt u$ for every $C > 0$, and the [parabola test](e-arrival-test.md#a-simple-zero-path-a-parabola) applies.

Part 2. By the parabola test it is enough to find levels $\xi$ with $w(\xi - u) - w(\xi) \ge (u/2)^\gamma$ for small $u > 0$ and some $\gamma < 1/2$. Fix $\gamma \in (H, 1/2)$ and an interval $[x_0, x_1]$ of levels. Let $M(x) := \max_{[x_0, x]} (w(x_0) - w)$ be the depth of the path so far. Each depth $b \in (0, M(x_1)]$ is first attained at one level $\xi$, a *new minimum* of $w$. There $w(\xi - u) - w(\xi) \ge M(\xi) - M(\xi - u)$. We show that this is at least $(u/2)^\gamma$ for small $u$, for almost every depth $b$ whose new minimum is above $x_0 + h$, where $h > 0$ is fixed.

Let $u = 2^{-n} \le h$. Cut $[x_0 + h, x_1]$ into cells of length $u$, and call the depth $b$ *bad* for $u$ if $M(\xi) - M(\xi - u) < u^\gamma$. Two facts are enough.

- *Each cell has few bad depths.* If $\xi$ is in the cell $[x, x + u]$, then $M(\xi - u) \le M(x) \le M(\xi)$, so its bad depths lie between $M(x)$ and $M(x) + u^\gamma$.
- *Few cells have a new minimum.* Let $\varepsilon > 0$ be small. Up to a negligible probability, $w$ varies by at most $u^{H - \varepsilon}$ on the cell, so if the cell has a new minimum, $w \ge w(x) - u^{H - \varepsilon}$ on $[x_0, x]$. Seen backwards from $x$, this is a fractional Brownian path that stays above $-u^{H - \varepsilon}$ over a length of at least $h$. A fractional Brownian path stays above $-\delta$ over a fixed length with probability $\delta^{(1 - H)/H + o(1)}$ as $\delta \to 0$ ([Molchan 1999](#molchan1999maximum)). So the cell has a new minimum with probability at most $u^{1 - H - \varepsilon'}$ for small $u$, where $\varepsilon' \to 0$ with $\varepsilon$.

There are at most $C/u$ cells, so the bad depths for $u$ have mean total length at most $C u^{\gamma - H - \varepsilon'}$. For small $\varepsilon$ the sum over $n$ is finite, so almost surely almost every depth is bad for only finitely many $n$. As $M$ is non-decreasing, the values of $u$ between $2^{-n}$ and $2^{-n + 1}$ follow. Almost surely, such depths exist for small $h$, as $M(x_0 + h) \to 0 < M(x_1)$; the last inequality is Molchan's theorem again, now forwards from $x_0$, with $\delta \to 0$. Now take all intervals with rational ends.

For the fractional derivative, extend the Brownian path to the levels below $0$ by an independent one; the law of $w$ does not change. Then $w$ is a positive multiple of a fractional Brownian path plus a path that is smooth above the level $0$ (the formula of Mandelbrot and Van Ness). The smooth path changes $w(\xi - u) - w(\xi)$ by at most a multiple of $u$, so the same levels pass the parabola test. ∎

**A given level.** In both corollaries, the levels where solutions arrive are exceptional: at a given level $\xi$, almost surely, none does. Otherwise $w(\xi - u) - w(\xi) \ge -\kappa\delta/\sigma$ for all $u \le \delta$ and every small $\delta$ ([Proposition 3](e-arrival-test.md#freeze-time), part 2). By scaling, this has the probability that a fractional Brownian path stays above $-\kappa\delta^{1 - H}/\sigma$ over the length $1$, which goes to $0$ with $\delta$. For the fractional derivative, the smooth path only makes the constant larger. *Status:* proved in Lean ([statement](#in-lean)), for rough paths from the same estimates.

## In Lean

- [BrownianArrivals.lean](../lean/TimeMonotoneODEs/Further/BrownianArrivals.lean): `ae_exists_arrivesFromBelow_of_brownian` and `ae_not_arrivesFromBelow_of_brownian` are the two parts of the first corollary. They hold for every process that is a Brownian motion in the sense of Mathlib (`IsBrownianReal`); Mathlib does not yet construct one.
- [BrownianLevels.lean](../lean/TimeMonotoneODEs/Further/BrownianLevels.lean): `ae_not_arrivesFromBelow_of_brownian_level`, that at a given level no solution arrives; `ae_exists_brownian_lt` and `ae_exists_brownian_lt_before`, that a Brownian path falls below every line at once from a given level, forwards and backwards.
- [ParabolaTest.lean](../lean/TimeMonotoneODEs/Further/ParabolaTest.lean): `not_arrivesFromBelow_of_holderOnWith` is part 1 of the second.
- [RoughArrivals.lean](../lean/TimeMonotoneODEs/Further/RoughArrivals.lean): `ae_exists_arrivesFromBelow_of_rough` is part 2, for every continuous random path with the estimates `RoughEstimates`: Molchan's, scaled to any length, backwards and forwards from each level, and the bound on the oscillation. `ae_not_arrivesFromBelow_of_rough` is the last paragraph above. Mathlib has neither fractional Brownian motion nor Molchan's theorem.

The proofs are those above. For the first corollary, [GridLines.lean](../lean/TimeMonotoneODEs/Further/GridLines.lean) holds the part without probability, and [GridChain.lean](../lean/TimeMonotoneODEs/Further/GridChain.lean) the two bounds on the chain, and the remark on the odds (`generator_rpow_eq_zero`, `odds_eq`).

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)

<a id="mishura2018fractional" name="mishura2018fractional"></a>Yuliya Mishura and Anton Yurchenko-Tytarenko (2018). Fractional Cox–Ingersoll–Ross process with non-zero “mean”. *Modern Stochastics: Theory and Applications* 5, 99–111. [doi:10.15559/18-vmsta97](https://doi.org/10.15559/18-vmsta97)

<a id="molchan1999maximum" name="molchan1999maximum"></a>G. M. Molchan (1999). Maximum of a fractional Brownian motion: probabilities of small values. *Communications in Mathematical Physics* 205, 97–111. [doi:10.1007/s002200050669](https://doi.org/10.1007/s002200050669)
