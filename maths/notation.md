# Notation and terms

Every symbol and term that has a definition here, in one place. *Standard* means that the literature uses the term in this sense. *Ours* means that we know of no standard term, or that the name is only a label for use here. The last column says where the term is defined, and its name in Lean.

## Conventions

- *Non-decreasing* and *non-increasing* allow equality; *strictly increasing* does not.
- $x^+ := \max(x, 0)$. $\psi(t+)$ is the limit of $\psi$ from the right.
- $\mathrm{C}^1$ is the set of functions with a continuous derivative.
- "Almost every level" means all levels outside a set of Lebesgue measure zero.
- Greek letters are paths, or parameters of a model; Latin letters are times, levels and fields. A subscript numbers a family, such as $\varphi_\varepsilon$.

## Symbols

| Symbol | Meaning | Defined in |
| --- | --- | --- |
| $t$, $x$ | a time and a level: a point $(t, x)$ of the plane | [1-setting.md](1-setting.md) |
| $f$ | the field of the equation $x' = f(t, x)$ | [1-setting.md](1-setting.md) |
| $(\tau, \xi)$ | the start: $x(\tau) = \xi$ | [1-setting.md](1-setting.md) |
| $\varphi$, $\psi$ | a solution, or another path | [1-setting.md](1-setting.md) |
| $\varphi^{-1}(x)$ | the first time at which $\varphi$ is at or above the level $x$: a generalised inverse. Lean: `firstTime` | [3-singular-limit.md](3-singular-limit.md#uniform-convergence) |
| $\zeta(x)$ | the zero path. Lean: `zeroPath` | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier) |
| $\overline{\varphi}(t)$, $\overline\varphi^\ast(t)$ | the barrier and the strict barrier. Lean: `barrier`, `strictBarrier` | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier), [3-singular-limit.md](3-singular-limit.md#statement) |
| $\varepsilon$, $f_\varepsilon$, $\varphi_\varepsilon$ | the parameter of the singular limit, its fields and their solutions | [3-singular-limit.md](3-singular-limit.md) |
| $h(t)$ | in the singular limit, the height of the spike at $t$ | [h-scaled-derivative.md](h-scaled-derivative.md#statement) |
| $g(x)$, $F(a, x)$ | $\varphi'$ as a function of the level, and its Godunov flux | [g-solution-space.md](g-solution-space.md#the-slope-as-a-function-of-the-level) |
| $w$, $v$, $\kappa$, $\theta$, $\sigma$ | the path and the parameters of the motivating example | [4-motivating-example.md](4-motivating-example.md) |
| $a$, $\gamma$ | the parameters of the fast-reversion limit | [5-fast-reversion.md](5-fast-reversion.md) |

## Hypotheses

These four labels are ours.

| Label | Meaning | Defined in |
| --- | --- | --- |
| (N) | $f(\cdot, x)$ is non-decreasing for every $x$. Lean: in `TimeMonotone` | [1-setting.md](1-setting.md) |
| (Z) | the zero path equals its essential upper limit at every level. Lean: `ZeroPathEqEssLimsup` | [1-setting.md](1-setting.md#the-hypothesis-z) |
| (C) | the strict barrier is the right-continuous version of the barrier. Lean: `StrictBarrierEqRightLim` | [3-singular-limit.md](3-singular-limit.md#statement) |
| (P) | the start is blocked below, and blocked above if $\tau < \zeta(\xi)$. Lean: `BlockedBelowAbove` | [c-other-starts.md](c-other-starts.md#the-condition-p) |

## Standard terms

| Term | Meaning | Defined in |
| --- | --- | --- |
| solution | a $\mathrm{C}^1$ function with $\varphi(\tau) = \xi$ and $\varphi' = f(t, \varphi)$. Lean: `IsSolution` | [1-setting.md](1-setting.md#solutions) |
| maximal solution | a solution that cannot be continued. Lean: `IsMaximalSolution` | [2-uniqueness.md](2-uniqueness.md#statement) |
| hypograph, strict epigraph | the points $(t, x)$ with $t \le \zeta(x)$; those with $t > \zeta(x)$ | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier) |
| essential upper limit | the upper limit, with null sets ignored. Lean: `essLimsup` | [b-ess-lim-sup.md](b-ess-lim-sup.md) |
| normal | of a semicontinuous function: equal to the upper envelope of its lower envelope ([Dilworth 1950](#dilworth1950normal)). Lean: `IsNormal` | [b-ess-lim-sup.md](b-ess-lim-sup.md) |
| critical value | a value $\varphi(u)$ with $\varphi'(u) = 0$ | [2-uniqueness.md](2-uniqueness.md#proof) |
| completed graph | the graph with a vertical segment added across each jump ([Whitt 2002](#whitt2002stochastic)). Lean: `completedGraph` | [3-singular-limit.md](3-singular-limit.md#graphs-and-the-distance-between-them) |
| Attouch–Wets distance | convergence of closed sets: the distance functions converge uniformly on bounded sets ([Beer 1993](#beer1993topologies)). Lean: `TendstoAttouchWets` | [3-singular-limit.md](3-singular-limit.md#graphs-and-the-distance-between-them) |
| variance | $\varphi'$ in the motivating example, for every path $w$; in the Heston model, it is the variance | [4-motivating-example.md](4-motivating-example.md) |
| fractional Brownian path, fractional integral, fractional derivative | paths $w$ that are rougher or smoother than a Brownian one. Lean: `IsFractionalBrownian`, `fracIntegral`, `fracDeriv` | [f-random-arrivals.md](f-random-arrivals.md#rougher-and-smoother-paths) |
| Godunov flux | the minimum of $g$ over $[a, x]$ if $a \le x$, its maximum over $[x, a]$ if not ([LeVeque 2002](#leveque2002finite)). Lean: `godunovFlux` | [g-solution-space.md](g-solution-space.md#connections) |
| drawdown | how far a path is below its running maximum | [h-scaled-derivative.md](h-scaled-derivative.md#the-fast-reversion-limit) |

## Our terms

| Term | Meaning | Defined in |
| --- | --- | --- |
| time-monotone | of a field: continuous, with (N). Lean: `TimeMonotone` | [1-setting.md](1-setting.md#time-monotone-fields) |
| arrives from below | of a solution at a point: it passes through the point, and was at a lower level earlier. Lean: `ArrivesFromBelow` | [1-setting.md](1-setting.md#solutions) |
| zero path | the last time at which $f(t, x) \le 0$, as a function of the level | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier) |
| barrier | the first level at or above the start at which $f \le 0$, as a function of time | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier) |
| strict barrier | the same with $f < 0$ | [3-singular-limit.md](3-singular-limit.md#statement) |
| stays within the bounds | of a solution: $\xi \le \varphi \le \overline{\varphi}$. Lean: `WithinBounds` | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier) |
| blocked, open | of a level $x$ at a time $t$: $t \le \zeta(x)$; $t > \zeta(x)$ | [a-zero-path.md](a-zero-path.md) |
| blocked below, blocked above | the two parts of (P). Lean: `BlockedBelow`, `BlockedAbove` | [c-other-starts.md](c-other-starts.md#the-condition-p) |
| viable | of a start: $f > 0$ there, or it is on the graph of $\zeta$ with its jumps filled in. Lean: `Viable` | [c-other-starts.md](c-other-starts.md#which-starts-have-p) |
| scaled derivative | $\varepsilon \varphi_\varepsilon'$ in the singular limit | [h-scaled-derivative.md](h-scaled-derivative.md#statement) |
| slow, fast | of a curve: slope at most $f$; at least $f$, almost everywhere. The standard terms are lower and upper solution. Lean: `IsSlowCurve` | [e-arrival-test.md](e-arrival-test.md#the-test) |
| finite climb | at a level, with time frozen: $\int dx / f < \infty$ just below it. Lean: `FiniteClimb` | [e-arrival-test.md](e-arrival-test.md#freeze-time) |
| slow lines, fast lines, corner | broken lines that bound a solution, and the points where they turn. Lean: `IsLine` | [e-arrival-test.md](e-arrival-test.md#slow-and-fast-lines) |
| self-similar Gaussian | a Gaussian path with the four properties that one proof uses. Lean: `SelfSimilarGaussian` | [f-random-arrivals.md](f-random-arrivals.md#rougher-and-smoother-paths) |
| new minimum, near-minimum, bad | used only in the same proof | [f-random-arrivals.md](f-random-arrivals.md#rougher-and-smoother-paths) |

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="beer1993topologies" name="beer1993topologies"></a>Gerald Beer (1993). *Topologies on Closed and Closed Convex Sets*. Springer. [doi:10.1007/978-94-015-8149-3](https://doi.org/10.1007/978-94-015-8149-3)

<a id="dilworth1950normal" name="dilworth1950normal"></a>R. P. Dilworth (1950). The normal completion of the lattice of continuous functions. *Transactions of the American Mathematical Society* 68, 427–438. [doi:10.1090/S0002-9947-1950-0034822-9](https://doi.org/10.1090/S0002-9947-1950-0034822-9)

<a id="leveque2002finite" name="leveque2002finite"></a>Randall J. LeVeque (2002). *Finite Volume Methods for Hyperbolic Problems*. Cambridge University Press. [doi:10.1017/CBO9780511791253](https://doi.org/10.1017/CBO9780511791253)

<a id="whitt2002stochastic" name="whitt2002stochastic"></a>Ward Whitt (2002). *Stochastic-Process Limits*. Springer. [doi:10.1007/b97479](https://doi.org/10.1007/b97479)
