# Arrivals on random paths

Where do solutions of the [motivating example](../4-fast-reversion.md) arrive on the zero path, when its path $w$ is random? The tests in [e-arrival-test.md](e-arrival-test.md) need no probability; here they are applied to Brownian paths, and to rougher and smoother ones. Notation is in [1-setting.md](../1-setting.md).

## Brownian zero paths

In the [motivating example](../4-fast-reversion.md), $f(t, x) = v + \kappa(\theta t - x) + \sigma w(x)$. Let $w$ be a Brownian path on the levels $x \ge 0$. [Proposition 5](e-arrival-test.md#lower-and-upper-polygons) decides, for all parameters, whether solutions arrive on the zero path.

**Corollary (Brownian paths).** Consider the points $(\zeta(\xi), \xi)$ of the zero path with $\xi > 0$. Almost surely:

1. if $2\kappa\theta < \sigma^2$, every interval of levels contains a $\xi$ at which a solution arrives from below;
2. if $2\kappa\theta \ge \sigma^2$, no solution arrives from below at any of them.

*Status:* proved in Lean ([statement](#in-lean)). The condition is that of [Feller 1951](#feller1951two); his theorem is not used.

*Proof.* Let $a := \kappa\theta$. We draw lower and upper polygons with their corners on a grid of levels, and follow $f$ from corner to corner.

*The chain.* Fix a level $x_0 \ge 0$, a value $r_0 > 0$, a height $X$ and a ratio $q > 1$. Start at the level $x_0$, at the time when $f = r_0$, and put the corners at the levels $x_0 + nh$, with $h = X/m$. As $w$ is continuous, on every fine grid $f$ stays within the factor $q$ along each line, as long as $f \ge \delta$ at its start, where $\delta > 0$ is fixed. A climb by $h$ takes the time $qh/r$ on the lower polygon and $h/(qr)$ on the upper one. So the values of $f$ at the corners are a Markov chain,

$$r \mapsto r + h\Big(\frac{A}{r} - \kappa\Big) + \sigma\sqrt{h}\ N, \qquad A = qa \ \text{(lower polygon)}, \quad A = a/q \ \text{(upper polygon)},$$

with an independent standard normal $N$ at each step.

*One step.* Let $g$ be smooth on $(0, \infty)$, cut off below $\delta/2$. By Taylor's theorem, one step from $r \in (\delta, \rho)$ changes the mean of $g$ by $h\ (Lg(r) + o(1))$ as $h \to 0$, uniformly in $r$, where

$$Lg := \Big(\frac{A}{r} - \kappa\Big) g' + \frac{\sigma^2}{2} g''.$$

We stop the chain when it leaves $(\delta, \rho)$, and add up the steps.

*Part 1.* Take $q$ so close to $1$ that $A = qa$ satisfies $2A < \sigma^2$. Let $p := \tfrac12(1 - 2A/\sigma^2)$, $g := r^p$ and $\rho := 1$. Then $Lg = -\tfrac12 p^2\sigma^2 r^{p - 2} - \kappa p\ r^{p - 1}$, which is at most $-\tfrac12 p^2\sigma^2$ on $(\delta, 1)$. So the mean of $g$ never exceeds $r_0^p$, and it falls at a fixed rate as long as the chain is in $(\delta, 1)$. Hence the chain leaves at $1$ or above with probability at most $r_0^p$, and is still in $(\delta, 1)$ after the height $X$ with probability at most a multiple of $r_0^p$. Together: on every fine grid, it stays above $\delta$ over the height $X$ with probability at most $K r_0^p$, where $K$ does not depend on $\delta$ or $r_0$.

Now suppose that no solution arrives on the zero path at a level in $(x_0, x_0 + X]$. Then the solution from the start climbs through all these levels, and by compactness $f \ge 2\delta$ on it for some $\delta > 0$. By [Proposition 5](e-arrival-test.md#lower-and-upper-polygons), $f$ is at least as large on the lower polygon, so the chain stays above $\delta$ on every fine grid. For each $\delta$ this has probability at most $K r_0^p$, and so has the union over $\delta$, as these events grow when $\delta$ falls. As $r_0$ is arbitrary, the probability is $0$. Take all rational $x_0$ and $X$.

*Part 2.* Let $g := -\log r + (r - e)^2$ with $e := \kappa/a$. For $A = a/q \ge a/2$,

$$Lg = \frac{\sigma^2/2 - A}{r^2} + \frac{\kappa - 2eA}{r} + 2A - 2\kappa r + 2e\kappa + \sigma^2.$$

The second term is at most $0$. As $\sigma^2 \le 2a$, the first is at most $(a - A)/\delta^2 \le 1$ if $q$ is close enough to $1$, given $\delta$. So $Lg$ is bounded above by a constant that does not depend on $\delta$ or $\rho$. Up to a constant, $g$ is at least $\log(1/\delta)$ where the chain leaves $(\delta, \rho)$, if $\rho$ is large. So, on every fine grid, the chain falls to $\delta$ within the height $X$ with probability at most $C/\log(1/\delta)$, where $C$ does not depend on $\delta$.

Now suppose that a solution arrives at $(\zeta(\xi), \xi)$ from below, with $\xi > 0$. On its way it passes a rational level $x_0 \ge 0$ at a point where $f > r_0 > 0$, with $r_0$ rational. Take a whole number $X \ge \xi - x_0$. The upper polygon from the level $x_0$ with $f = r_0$ starts earlier, so it comes to each level first, and $f$ is no larger on it. If they climbed to the level $\xi$ with $f \ge \delta$ at the corners, $f$ would be positive on them there, and so at $(\zeta(\xi), \xi)$, where it is $0$. So for every $\delta > 0$ and $q > 1$, the chain falls to $\delta$ within the height $X$ on every fine grid. For each of the countably many $(x_0, r_0, X)$, this has probability at most $C/\log(1/\delta)$ for every $\delta$, so $0$. ∎

**Remark (the odds).** Follow $f$ along the solution from a level $x_0 \ge 0$, starting at the time when $f = r$, and let $0 < c < r < b$. With $\alpha := a/\sigma^2$ and $\rho(u) := u^{-2\alpha} e^{2\kappa u/\sigma^2}$, the function $f$ comes to $b$ before it comes to $c$ with probability $\int_c^r \rho\ \big/ \int_c^b \rho$; otherwise, almost surely, it comes to $c$ first. For if $g' = \rho$ and $q = 1$, then $Lg = 0$, so the mean of $g$ hardly changes along the chain. The values of $f$ along the solution are between those on the upper and on the lower polygon, and we let $q \to 1$. As $r \to 0$, the odds that $f$ doubles before it halves tend to $2^{2\alpha - 1}$: falls win if $2\alpha < 1$, and at $2\alpha = 1$ the two balance. The proof above does not use this. *Status:* proved in Lean ([statement](#in-lean)).

## Rougher and smoother paths

In the Riemann–Liouville–Heston model ([McCrickerd 2021](#mccrickerd2021spatially), Definition 4.31, here with $\vartheta(t) = \theta t$), $w$ is instead a fractional derivative of a Brownian path, which is rougher; a fractional integral is smoother. Then the parameters no longer matter.

*The paths.* A *fractional Brownian path* with exponent $H \in (0, 1)$ is a centred Gaussian process $w$ on the levels $x \ge 0$, with continuous paths and the covariance $\tfrac12(x^{2H} + y^{2H} - |x - y|^{2H})$. Let $B$ be a Brownian path. Its *fractional integral* of order $\beta > 0$ and its *fractional derivative* of order $\alpha \in (0, \tfrac12)$ are

$$I^\beta B(x) := \frac{1}{\Gamma(\beta)} \int_0^x (x - u)^{\beta - 1} B(u)\ du, \qquad D^\alpha B(x) := \frac{1}{\Gamma(1 - \alpha)} \Big( \frac{B(x)}{x^\alpha} + \alpha \int_0^x \frac{B(x) - B(u)}{(x - u)^{1 + \alpha}}\ du \Big).$$

The second is the form of Marchaud; for $x > 0$ it is the derivative of $I^{1 - \alpha} B$.

**Corollary (other paths).** Almost surely, the following holds for the fields $f(t, x) = v + \kappa(\theta t - x) + \sigma w(x)$ with any $v$ and any $\kappa, \theta, \sigma > 0$, at the points $(\zeta(\xi), \xi)$ of the zero path with $\xi > 0$.

1. *Smoother.* Let $w$ be a fractional Brownian path with $H > 1/2$, or a fractional integral of a Brownian path, of any order. Then no solution arrives from below at any of these points.
2. *Rougher.* Let $w$ be a fractional Brownian path with $H < 1/2$, or a fractional derivative of a Brownian path of order $\alpha \in (0, \tfrac12)$. Then every interval of levels contains a $\xi$ at which a solution arrives from below.

*Status:* proved in Lean ([statement](#in-lean)). A special case close to part 1 is known: fractional Cox–Ingersoll–Ross processes, a different model, stay positive for $H > 1/2$ ([Mishura and Yurchenko-Tytarenko 2018](#mishura2018fractional)).

Scaling suggests why. A path with exponent $H$ changes $f$ from $r$ to $2r$ or $r/2$ over a climb of order $r^{1/H}$. The climb takes a time of order $r^{1/H - 1}$, so time pushes $f$ up by a share of order $r^{1/H - 2}$ of $r$. As $r \to 0$, this share vanishes if $H < 1/2$, and grows without bound if $H > 1/2$. Only at $H = 1/2$ is it the same at every scale, so only there do the parameters decide.

*Proof of part 1.* These paths are Hölder continuous on bounded intervals with an exponent above $1/2$. So $w(\xi - u) - w(\xi) \le C\sqrt u$ for every $C > 0$ and small $u$, and the [parabola test](e-arrival-test.md#a-simple-zero-path-a-parabola) applies.

*Proof of part 2.* We use four properties of $w$, with $H := \tfrac12 - \alpha$ for the fractional derivative. We call such a path *self-similar Gaussian* with exponent $H$.

- (a) $w$ is a centred Gaussian process.
- (b) The covariance of $w(lx)$ and $w(ly)$ is $l^{2H}$ times that of $w(x)$ and $w(y)$, for all $l \ge 0$.
- (c) Almost surely, $w$ is Hölder continuous on bounded intervals with every exponent below $H$.
- (d) There is a $c > 0$ such that $w$ has noise of its own at each level $x$ and scale $\eta \in (0, x]$: a standard normal $U$, jointly Gaussian with $w$, whose covariance with $w(x) - w(y)$ is at least $c\ \eta^H$ for all $y \le x - \eta$.

For (d), take the increment over $[x - \eta, x]$, of $w$ or of $B$, divided by its standard deviation. For the fractional derivative, $w(y)$ depends only on $B$ up to $y$, so its covariance with $U$ is $0$, and that of $w(x)$ is at least $\eta^H / \Gamma(1 - \alpha)$.

*Few near-minima.* Let $x_n := x_0 + n\eta \le R$ be a grid of levels. Call $n \ge 1$ a *near-minimum* if $w(x_n) \le w(x_j) + \eta^H$ for all $j < n$. For every $\delta > 0$, the mean number of near-minima is at most $K(R/\eta)^{H + \delta}$, where $K$ depends only on $\delta$ and the law of $w$.

First count the $n$ with $w(x_n) \le w(x_j) - \eta^H$ for all $j < n$. Each lowers the minimum by $\eta^H$, so there are at most $\max_n (w(x_0) - w(x_n))/\eta^H$. By (b), these are Gaussian variables with standard deviations of order at most $(R/\eta)^H$, so their maximum has a mean of order at most $(R/\eta)^H \log(R/\eta)$. Now fix $n$ and take $U$ from (d). A shift of $U$ by $-2/c$ lowers each $w(x_n) - w(x_j)$ by at least $2\eta^H$, so it turns a near-minimum into one of the $n$ just counted. Where $U \ge -m$, the shift changes the probability by a factor of at most $e^{2m/c + 2/c^2}$, and $U < -m$ has probability at most $e^{t^2/2 - tm}$ for every $t \ge 0$. With $m$ a small multiple of $\log(R/\eta)$ and $t$ large, the claim follows.

*Levels that pass the test.* By the parabola test it is enough to find levels $\xi$ with $w(\xi - u) - w(\xi) \ge (u/2)^\gamma$ for small $u > 0$ and some $\gamma < 1/2$. Fix $\gamma \in (H, 1/2)$ and an interval $[x_0, x_1]$. Let $M(x) := \max_{[x_0, x]} (w(x_0) - w)$ be the depth of the path so far. Each depth $b \in (0, M(x_1)]$ is first attained at one level $\xi$, a *new minimum* of $w$. There $w(\xi - u) - w(\xi) \ge M(\xi) - M(\xi - u)$. We show that this is at least $(u/2)^\gamma$ for small $u$, for almost every depth $b$. Let $u = 2^{-n}$, cut $[x_0, x_1]$ into cells of length $u$, and call the depth $b$ *bad* for $u$ if $M(\xi) - M(\xi - u) < u^\gamma$.

- *Each cell has few bad depths.* If $\xi$ is in the cell $[x, x + u]$, then $M(\xi - u) \le M(x) \le M(\xi)$, so its bad depths lie between $M(x)$ and $M(x) + u^\gamma$.
- *Few cells have a new minimum.* Let $\eta$ be a multiple of $u$ close to $u^s$, with $s < 1$. If the cell has a new minimum, then by (c), for small $u$, $w(x)$ is at most $\eta^H$ above the minimum of $w$ on $[x_0, x]$. So $x$ is a near-minimum of its grid of step $\eta$. There are $\eta/u$ such grids, so the mean number of these cells is of order at most $(\eta/u)\ \eta^{-H - \delta}$.

So the bad depths for $u$ have a mean total length of order at most $u^{\gamma - 1 + s(1 - H - \delta)}$. For $s$ near $1$ and small $\delta$ the exponent is positive, and the sum over $n$ is finite. So almost surely almost every depth is bad for only finitely many $n$. As $M$ is non-decreasing, the values of $u$ between $2^{-n}$ and $2^{-n + 1}$ follow. Now take all intervals with rational ends. Almost surely, there is no interval on which $w$ is non-decreasing, by the count of near-minima for $-w$; so inside each interval there is one with $M(x_1) > 0$. ∎

**A given level.** In both corollaries, the levels where solutions arrive are exceptional: at a given level $\xi > 0$, almost surely, none does. If one did, then $w(\xi) \le w(\xi - u) + \kappa u/\sigma$ for all small $u$ ([Proposition 3](e-arrival-test.md#freeze-time), part 2). By (b) this has the same probability at every level, up to a change of the slope and of the range of $u$; if it were positive, there would be too many near-minima. *Status:* proved in Lean ([statement](#in-lean)).

**Remark (persistence).** For a fractional Brownian path, [Molchan 1999](#molchan1999maximum) gives the order of the probability that it stays above $-\delta$ over a fixed length: $\delta^{(1 - H)/H + o(1)}$ as $\delta \to 0$. This also bounds the number of cells with a new minimum. The proof above does not use it, and it needs only (a) to (d).

## In Lean

- [BrownianArrivals.lean](../../lean/TimeMonotoneODEs/Appendices/RandomArrivals/BrownianArrivals.lean): `ae_exists_arrivesFromBelow_of_brownian` and `ae_not_arrivesFromBelow_of_brownian` are the two parts of the first corollary. They hold for every process that is a Brownian motion in the sense of Mathlib (`IsBrownianReal`); Mathlib does not yet construct one.
- [Odds.lean](../../lean/TimeMonotoneODEs/Appendices/RandomArrivals/Odds.lean): `measure_comesToBefore` and `tendsto_odds` are the remark on the odds.
- [BrownianLevels.lean](../../lean/TimeMonotoneODEs/Appendices/RandomArrivals/BrownianLevels.lean): `ae_not_arrivesFromBelow_of_brownian_level`, that at a given level no solution arrives; `ae_exists_brownian_lt` and `ae_exists_brownian_lt_before`, that a Brownian path falls below every line at once from a given level, forwards and backwards.
- [FractionalBrownian.lean](../../lean/TimeMonotoneODEs/Appendices/RandomArrivals/FractionalBrownian.lean): the second corollary for fractional Brownian paths. `IsFractionalBrownian.ae_forall_not_arrivesFromBelow` is part 1, and `IsFractionalBrownian.ae_exists_arrivesFromBelow` is part 2. Mathlib does not yet construct such a path.
- [FractionalPaths.lean](../../lean/TimeMonotoneODEs/Appendices/RandomArrivals/FractionalPaths.lean): the same for `fracIntegral` and `fracDeriv` of a Brownian path. `ae_forall_not_arrivesFromBelow_of_fracIntegral` is part 1, and `ae_exists_arrivesFromBelow_of_fracDeriv` is part 2; `ae_hasDerivAt_fracIntegral` is the remark on the form of Marchaud.
- [RoughArrivals.lean](../../lean/TimeMonotoneODEs/Appendices/RandomArrivals/RoughArrivals.lean) and [SelfSimilarGaussian.lean](../../lean/TimeMonotoneODEs/Appendices/RandomArrivals/SelfSimilarGaussian.lean): the proof of the second corollary, for every path with (a) to (d), `SelfSimilarGaussian`. `SelfSimilarGaussian.sum_measure_le_rpow` counts the near-minima, and `SelfSimilarGaussian.ae_not_arrivesFromBelow` is the paragraph on a given level.

The proofs are those above. For the first corollary, [GridLines.lean](../../lean/TimeMonotoneODEs/Appendices/RandomArrivals/GridLines.lean) holds the part without probability, and [GridChain.lean](../../lean/TimeMonotoneODEs/Appendices/RandomArrivals/GridChain.lean) the two bounds on the chain.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="feller1951two" name="feller1951two"></a>William Feller (1951). Two singular diffusion problems. *Annals of Mathematics* 54, 173–182. [doi:10.2307/1969318](https://doi.org/10.2307/1969318)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)

<a id="mishura2018fractional" name="mishura2018fractional"></a>Yuliya Mishura and Anton Yurchenko-Tytarenko (2018). Fractional Cox–Ingersoll–Ross process with non-zero “mean”. *Modern Stochastics: Theory and Applications* 5, 99–111. [doi:10.15559/18-vmsta97](https://doi.org/10.15559/18-vmsta97)

<a id="molchan1999maximum" name="molchan1999maximum"></a>G. M. Molchan (1999). Maximum of a fractional Brownian motion: probabilities of small values. *Communications in Mathematical Physics* 205, 97–111. [doi:10.1007/s002200050669](https://doi.org/10.1007/s002200050669)
