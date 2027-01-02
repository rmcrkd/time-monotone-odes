# Notation and terms

Symbols, conditions and terms, each with a link to its definition.

## Symbols

| Symbol | Meaning | Defined in |
| --- | --- | --- |
| $t$, $x$ | a time and a level: a point $(t, x)$ of the plane | [1-setting.md](1-setting.md) |
| $f$ | the field of the equation $x' = f(t, x)$ | [1-setting.md](1-setting.md) |
| $(\tau, \xi)$ | the start: $x(\tau) = \xi$ | [1-setting.md](1-setting.md) |
| $\varphi$, $\psi$ | a solution, or another path | [1-setting.md](1-setting.md) |
| $\varphi^{-1}(x)$ | the first time at which $\varphi$ is at or above the level $x$: a generalised inverse. Lean: `firstTime` | [3-singular-limit.md](3-singular-limit.md#uniform-convergence) |
| $\zeta(x)$, $\zeta^\ast(x)$ | the zero path and the strict zero path. An asterisk means that $f \le 0$ becomes $f < 0$. Lean: `zeroPath`, `strictZeroPath` | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier) |
| $\overline{\varphi}(t)$, $\overline\varphi^\ast(t)$ | the barrier and the strict barrier. Lean: `barrier`, `strictBarrier` | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier), [3-singular-limit.md](3-singular-limit.md#the-bounds-without-z-and-c) |
| $\zeta_\ast(x)$ | the lower envelope of the zero path | [b-ess-lim-sup.md](appendices/b-ess-lim-sup.md#a-longer-chain) |
| $x^+$ | $\max(x, 0)$ | |
| $\psi(t+)$ | the limit of $\psi$ from the right at the time $t$ | |
| $\mathrm{C}^1$ | the functions with a continuous derivative | |
| $\varepsilon$, $f_\varepsilon$, $\varphi_\varepsilon$ | the parameter of the singular limit, its fields and their solutions | [3-singular-limit.md](3-singular-limit.md) |
| $h(t)$ | in the singular limit, the height of the spike at $t$ | [h-compositions.md](appendices/h-compositions.md#the-scaled-derivative) |
| $g(x)$, $F(a, x)$ | $\varphi'$ as a function of the level, and its Godunov flux | [g-solution-space.md](appendices/g-solution-space.md#the-slope-as-a-function-of-the-level) |
| $F_\varepsilon$, $F$ | functions of the time and the level, read along the solution in the singular limit | [h-compositions.md](appendices/h-compositions.md#statement) |
| $w$, $v$, $\kappa$, $\theta$, $\sigma$ | the path and the parameters of the square-root diffusion | [4-fast-reversion.md](4-fast-reversion.md) |
| $a$, $\gamma$ | the parameters of the fast-reversion limit | [4-fast-reversion.md](4-fast-reversion.md) |

## Conditions

These labels are ours.

| Label | Meaning | Defined in |
| --- | --- | --- |
| (N) | $f(\cdot, x)$ is non-decreasing for every $x$. Lean: in `TimeMonotone` | [1-setting.md](1-setting.md) |
| (Z) | the zero path equals its essential upper limit at every level. Lean: `ZeroPathEqEssLimsup` | [1-setting.md](1-setting.md#the-hypotheses-z-and-c) |
| (C) | at every level, the essential upper limit of the zero path equals the upper limit of the strict zero path. Lean: `EssLimsupEqLimsupStrict` | [1-setting.md](1-setting.md#the-hypotheses-z-and-c) |
| (P) | the start is blocked below, and blocked above if $\tau < \zeta(\xi)$. Lean: `BlockedBelowAbove` | [c-other-starts.md](appendices/c-other-starts.md#the-condition-p) |
| (M) | from the start up to each level, the supremum of the zero path is its essential supremum, if it is later than $\tau$. Lean: `SupEqEssSup` | [i-conditions.md](appendices/i-conditions.md#uniqueness-from-one-start) |

## Terms

In alphabetical order. The third column says whether the literature uses the term in this sense. If not, it names the nearest standard term that we know of.

| Term | Meaning | Standard | Defined in |
| --- | --- | --- | --- |
| almost every level | all levels outside a set of Lebesgue measure zero | yes | |
| arrives from below | of a solution at a point: it passes through the point, and was at a lower level earlier. Lean: `ArrivesFromBelow` | no | [1-setting.md](1-setting.md#solutions) |
| Attouch–Wets distance | convergence of closed sets: the distance functions converge uniformly on bounded sets ([Beer 1993](#beer1993topologies)). Lean: `TendstoAttouchWets` | yes | [3-singular-limit.md](3-singular-limit.md#graphs-and-the-distance-between-them) |
| barrier | the first level at or above the start at which $f \le 0$, as a function of time | no; nearest: first-passage process, a generalised inverse of a running maximum | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier) |
| barriers agree | from a start: the strict barrier is the right-continuous version of the barrier. Lean: `StrictBarrierEqRightLim` | no | [i-conditions.md](appendices/i-conditions.md#the-limit-from-one-start) |
| blocked below, blocked above | the two parts of (P). Lean: `BlockedBelow`, `BlockedAbove` | no | [c-other-starts.md](appendices/c-other-starts.md#the-condition-p) |
| blocked, open | of a level $x$ at a time $t$: $t \le \zeta(x)$; $t > \zeta(x)$ | no; nearest: in the hypograph, in the strict epigraph | [a-zero-path.md](appendices/a-zero-path.md) |
| completed graph | the graph with a vertical segment added across each jump ([Whitt 2002](#whitt2002stochastic)). Lean: `completedGraph` | yes | [3-singular-limit.md](3-singular-limit.md#graphs-and-the-distance-between-them) |
| critical value | a value $\varphi(u)$ with $\varphi'(u) = 0$ | yes | [2-uniqueness.md](2-uniqueness.md#proof) |
| drawdown | how far a path is below its running maximum | yes | [h-compositions.md](appendices/h-compositions.md#the-fast-reversion-limit) |
| essential supremum | the supremum, with null sets ignored | yes | [i-conditions.md](appendices/i-conditions.md#uniqueness-from-one-start) |
| essential upper limit | the upper limit, with null sets ignored. Lean: `essLimsup` | yes | [b-ess-lim-sup.md](appendices/b-ess-lim-sup.md) |
| finite climb | at a level, with time frozen: $\int dx / f < \infty$ just below it. Lean: `FiniteClimb` | no; nearest: the integral of Osgood's criterion converges | [e-arrival-test.md](appendices/e-arrival-test.md#freeze-time) |
| fractional Brownian path, fractional integral, fractional derivative | paths $w$ that are rougher or smoother than a Brownian one. Lean: `IsFractionalBrownian`, `fracIntegral`, `fracDeriv` | yes | [f-random-arrivals.md](appendices/f-random-arrivals.md#rougher-and-smoother-paths) |
| Godunov flux | the minimum of $g$ over $[a, x]$ if $a \le x$, its maximum over $[x, a]$ if not ([LeVeque 2002](#leveque2002finite)). Lean: `godunovFlux` | yes | [g-solution-space.md](appendices/g-solution-space.md#connections) |
| hypograph, strict epigraph | the points $(t, x)$ with $t \le \zeta(x)$; those with $t > \zeta(x)$ | yes | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier) |
| lower polygon, upper polygon, corner | broken lines that bound a solution, and the points where they turn. Lean: `IsLine` | no; nearest: Euler's polygon, with other slopes | [e-arrival-test.md](appendices/e-arrival-test.md#lower-and-upper-polygons) |
| lower solution, upper solution | a Lipschitz curve with slope at most $f$, or at least $f$, at almost every time. Lean: `IsLowerSolution` | yes | [e-arrival-test.md](appendices/e-arrival-test.md#the-test) |
| maximal solution | a solution that cannot be continued. Lean: `IsMaximalSolution` | yes | [2-uniqueness.md](2-uniqueness.md#statement) |
| new minimum, near-minimum, bad | levels of a self-similar Gaussian path, used only in one proof | no; nearest: record | [f-random-arrivals.md](appendices/f-random-arrivals.md#rougher-and-smoother-paths) |
| non-decreasing, non-increasing | equality is allowed; *strictly* increasing or decreasing excludes it | yes | |
| normal | of a semicontinuous function: equal to the upper envelope of its lower envelope ([Dilworth 1950](#dilworth1950normal)). Lean: `IsNormal` | yes | [b-ess-lim-sup.md](appendices/b-ess-lim-sup.md) |
| scaled derivative | $\varepsilon \varphi_\varepsilon'$ in the singular limit | no | [h-compositions.md](appendices/h-compositions.md#the-scaled-derivative) |
| self-similar Gaussian | a Gaussian path with the four properties that one proof uses. Lean: `SelfSimilarGaussian` | no; nearest: self-similar Gaussian process, without the last two properties | [f-random-arrivals.md](appendices/f-random-arrivals.md#rougher-and-smoother-paths) |
| solution | a $\mathrm{C}^1$ function with $\varphi(\tau) = \xi$ and $\varphi' = f(t, \varphi)$. Lean: `IsSolution` | yes | [1-setting.md](1-setting.md#solutions) |
| stays within the bounds | of a solution: $\xi \le \varphi \le \overline{\varphi}$. Lean: `WithinBounds` | no | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier) |
| strict barrier | the first level at or above the start at which $f < 0$, as a function of time | no | [3-singular-limit.md](3-singular-limit.md#the-bounds-without-z-and-c) |
| strict zero path | the last time at which $f(t, x) < 0$, as a function of the level | no | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier) |
| time-monotone | of a field: continuous, with (N). Lean: `TimeMonotone` | no; papers say that $f$ is non-decreasing in $t$ | [1-setting.md](1-setting.md#time-monotone-fields) |
| variance | $\varphi'$ in the equation of the square-root diffusion, for every path $w$; in the Heston model, it is the variance | yes | [4-fast-reversion.md](4-fast-reversion.md) |
| viable | of a start: $f > 0$ there, or it is on the graph of $\zeta$ with its jumps filled in. Lean: `Viable` | no; viability theory is not meant | [c-other-starts.md](appendices/c-other-starts.md#which-starts-have-p) |
| zero path | the last time at which $f(t, x) \le 0$, as a function of the level | no; nearest: nullcline or zero isocline, the whole set $f = 0$ | [1-setting.md](1-setting.md#the-zero-path-and-the-barrier) |

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="beer1993topologies" name="beer1993topologies"></a>Gerald Beer (1993). *Topologies on Closed and Closed Convex Sets*. Springer. [doi:10.1007/978-94-015-8149-3](https://doi.org/10.1007/978-94-015-8149-3)

<a id="dilworth1950normal" name="dilworth1950normal"></a>R. P. Dilworth (1950). The normal completion of the lattice of continuous functions. *Transactions of the American Mathematical Society* 68, 427–438. [doi:10.1090/S0002-9947-1950-0034822-9](https://doi.org/10.1090/S0002-9947-1950-0034822-9)

<a id="leveque2002finite" name="leveque2002finite"></a>Randall J. LeVeque (2002). *Finite Volume Methods for Hyperbolic Problems*. Cambridge University Press. [doi:10.1017/CBO9780511791253](https://doi.org/10.1017/CBO9780511791253)

<a id="whitt2002stochastic" name="whitt2002stochastic"></a>Ward Whitt (2002). *Stochastic-Process Limits*. Springer. [doi:10.1007/b97479](https://doi.org/10.1007/b97479)
