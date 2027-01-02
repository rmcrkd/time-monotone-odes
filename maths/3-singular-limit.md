# Result 2: the singular limit

For $\varepsilon > 0$, consider

$$\varepsilon x' = f_\varepsilon(t, x), \qquad x(\tau) = \xi,$$

where each field $f_\varepsilon$ is time-monotone, and $f_\varepsilon \to f$ uniformly on compact sets as $\varepsilon \to 0$; so $f$ is time-monotone. Notation is in [1-setting.md](1-setting.md). The factor $1/\varepsilon$ speeds the field up, and the solutions press against the barrier $\overline{\varphi}$ of $f$, which can jump.

## Statement

Let $\varphi_\varepsilon$ be a maximal solution with $\xi \le \varphi_\varepsilon \le \overline\varphi_\varepsilon$, where $\overline\varphi_\varepsilon$ is the barrier of $f_\varepsilon$. If it blows up, put $\varphi_\varepsilon = \infty$ from then on.

**Theorem 2.** Let $f$ have (Z) and (C), and let the start be as in Theorem 1: $f(\tau, \xi) > 0$, or a solution of $x' = f(t, x)$ arrives there from below. Then, as $\varepsilon \to 0$:

1. $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ at every $t > \tau$ where the barrier is continuous, which is at all but countably many times;
2. the graphs of $\varphi_\varepsilon$ converge in Attouch–Wets distance to the completed graph of the barrier.

*Status:* proved in Lean ([statement](#in-lean); [axioms, as checked in CI](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml)).

<p align="center"><img alt="Solutions of εx′ = f(t,x) press against the barrier as ε falls" src="../figures/singular_limit.svg"></p>

The same field for every $\varepsilon$, $f_\varepsilon(t,x) = f(t,x) = t - \zeta(x)$, with a Brownian zero path $\zeta$. It is strictly increasing in time, so (Z) and (C) hold, and for every other family $f_\varepsilon \to f$ the graphs converge to the same limit. As $\varepsilon$ falls, the solutions press against the barrier, and on each of its jumps they climb the vertical segment of the completed graph. The barrier need not be finite: where $\overline{\varphi}(t) = \infty$, the solutions tend to $\infty$, or have blown up. Uniqueness is not used; under the assumptions of Result 1, for each $f_\varepsilon$, the theorem applies to the unique solution. There is no rate, and nothing is differentiable, unlike in Tikhonov's theorem, which asks that the root of $f(t, \cdot) = 0$ be an isolated, stable rest point ([Tikhonov 1952](#tikhonov1952systems)).

**Remark (every start).** If $f$ is strictly increasing in time, Theorem 2 holds from every start, also where $f(\tau, \xi) = 0$. In general, (Z) and (C) are not enough there. The exact condition: [i-conditions.md](appendices/i-conditions.md#from-many-starts). *Status:* proved in Lean ([statement](#in-lean)).

## The bounds, without (Z) and (C)

The solutions for $f_\varepsilon = f$ do not pass a level while $f$ is zero there, but those for a family slightly above $f$ can. So without (Z) and (C) a second barrier matters, the *strict barrier*:

$$\overline\varphi^\ast(t) := \inf\lbrace x \ge \xi : f(t, x) < 0 \rbrace \in [\xi, \infty].$$

Both barriers are non-decreasing. The barrier is left-continuous, as $\lbrace f \le 0 \rbrace$ is closed, and the strict barrier is right-continuous, as $\lbrace f < 0 \rbrace$ is open (both [in Lean](../lean/TimeMonotoneODEs/Appendices/ZeroPath.lean)).

**Remark (bounds).** From every start, with neither (Z) nor (C), for every $t > \tau$, as $\varepsilon \to 0$,

$$\overline{\varphi}(t) \le \liminf \varphi_\varepsilon(t) \le \limsup \varphi_\varepsilon(t) \le \overline\varphi^\ast(t).$$

If $f_\varepsilon = f$ for every $\varepsilon$, both parts of Theorem 2 hold, and part 1 at every $t > \tau$. *Status:* proved in Lean ([statement](#in-lean)).

## Graphs, and the distance between them

The *completed graph* of $\overline{\varphi}$ is its graph over $[\tau, \infty)$ with a vertical segment added across each jump, and one at $\tau$ from $\xi$ up to $\overline{\varphi}(\tau+)$: the points $(t, x)$ with $t \ge \tau$, $x \ge \xi$, $\overline{\varphi}(s) \le x$ for $s \in [\tau, t)$, and $x \le \overline{\varphi}(s)$ for $s > t$.

These graphs are closed and unbounded. Closed sets $\Gamma_\varepsilon$ converge to $\Gamma$ in *Attouch–Wets distance* if

$$\sup_{|p| \le R} \big| d(p, \Gamma_\varepsilon) - d(p, \Gamma) \big| \to 0 \quad \text{for every } R,$$

where $d(p, \Gamma)$ is the distance from the point $p$ to the set ([Beer 1993](#beer1993topologies), Chapter 3). This is Hausdorff convergence on bounded sets, without trouble at their edges: nothing is cut.

**Remark (why not Hausdorff distance).** The fields converge on compact sets, and Attouch–Wets convergence asks the same of the graphs, no more. So it needs nothing from the barrier. If the barrier is infinite after a time $T$, its completed graph climbs to infinity by the time $T$, along a vertical half-line if the barrier jumps to $\infty$, and the graphs of the solutions converge to it. The usual Hausdorff distance compares whole graphs at once, and it fails in two ways ([in Lean](#in-lean)):

- *Far away.* For $f_\varepsilon(t, x) = (1 + \varepsilon) t - x$ from $(0, 0)$, the barrier of the limit is $t$, and $\varphi_\varepsilon(t) = (1 + \varepsilon)(t - \varepsilon + \varepsilon e^{-t/\varepsilon})$, so $\varphi_\varepsilon(t) - t \to \infty$ as $t \to \infty$. So the Hausdorff distance between the graphs is infinite for every $\varepsilon$.
- *At a cut.* If the graphs are cut at a time $T$ at which the barrier jumps, the limit need not exist, as the second example [below](#z-and-c-are-jointly-sharp) shows.

It works up to a time $T$ at which the barrier is finite and continuous ([corollary](#uniform-convergence), part 3); for completed graphs this is Skorokhod's $M_2$ convergence ([Whitt 2002](#whitt2002stochastic)).

## Uniform convergence

Where the barrier is continuous, or strictly increasing, the convergence of graphs is uniform convergence. For a non-decreasing path $\psi$, let

$$\psi^{-1}(x) := \inf\lbrace t \ge \tau : \psi(t) \ge x \rbrace$$

be the first time at which it comes to the level $x$: its inverse, if it is continuous and strictly increasing.

**Corollary.** In the setting of Theorem 2, or whenever the graphs converge as in its part 2:

1. If the barrier is continuous and finite, then $\varphi_\varepsilon \to \overline{\varphi}$ uniformly on compact subsets of $(\tau, \infty)$, and of $[\tau, \infty)$ if $\overline{\varphi}(\tau) = \xi$.
2. If the barrier is strictly increasing as long as it is finite, then $\varphi_\varepsilon^{-1} \to \overline{\varphi}^{-1}$ uniformly on $[\xi, X]$, for every level $X$ that the barrier passes.
3. If the barrier is continuous and finite at a time $T > \tau$, then the graphs over $[\tau, T]$ converge in Hausdorff distance to the completed graph over $[\tau, T]$.

*Status:* proved in Lean ([statement](#in-lean)). There, part 1 is local: on $[a, b]$, if the barrier is continuous at each time of $[a, b]$ and finite.

By [a-zero-path.md](appendices/a-zero-path.md), $\overline{\varphi}^{-1}(x)$ is the running maximum of $\zeta$ over $[\xi, x)$, or $\tau$ if that is larger. Part 2 applies if each $f(\cdot, x)$ is strictly increasing and $f(t, \xi) > 0$ for $t > \tau$. This is the case of the [fast-reversion limit](4-fast-reversion.md), where the barrier can jump, but the inverses converge uniformly.

**Proof.** The paths are non-decreasing. So, by the convergence of graphs, for $s < t$ and small $\varepsilon$: if $\overline{\varphi}(t) < y$, then $\varphi_\varepsilon(s) < y$; and if $\overline{\varphi}(s) > y$, then $\varphi_\varepsilon(t) > y$. Under part 1, this gives convergence at each time. Under part 2, the barrier is above $x$ at every time after $\overline{\varphi}^{-1}(x)$, so it gives $\varphi_\varepsilon^{-1}(x) \to \overline{\varphi}^{-1}(x)$ at each level; and $\overline{\varphi}^{-1}$ is continuous, as the barrier is not constant on any interval. Non-decreasing functions that converge at each point to a continuous limit converge uniformly on compact intervals (Pólya). For part 3, near the time $T$ replace a point past $T$ by the point of the same graph at $T$; it is close, as $\varphi_\varepsilon(T) \to \overline{\varphi}(T)$. ∎

## (Z) and (C) are jointly sharp

**Theorem 2′.** Let $f$ be time-monotone. These are equivalent:

1. (Z) and (C) hold;
2. the region $\lbrace f \le 0 \rbrace$ is the closure of $\lbrace f < 0 \rbrace$;
3. for every family of time-monotone fields $f_\varepsilon \to f$, uniformly on compact sets, each point of $\lbrace f \le 0 \rbrace$ is a limit of points of $\lbrace f_\varepsilon \le 0 \rbrace$.

Then, if $\lbrace f \le 0 \rbrace$ is not empty, $\lbrace f_\varepsilon \le 0 \rbrace \to \lbrace f \le 0 \rbrace$ in Attouch–Wets distance. *Status:* proved in Lean ([statement](#in-lean)).

This sharpness is about the region, not the solutions: if (Z) or (C) fails, then for some family, points of the region are lost in the limit. The solutions from the starts of Theorem 2 need a little less, (Z), and (C) at the levels where $\zeta$ is larger than at all levels just below: [Proposition 12](appendices/i-conditions.md#from-many-starts). That 2 gives convergence is a known result for sets defined by inequalities, and so is a converse ([Molchanov 1998](#molchanov1998limit)).

**Proof.** *1 ⇔ 2.* By the two inequalities, 1 says that $\limsup_{y \to x} \zeta^\ast(y) = \zeta(x)$ at every level $x$: for every $s < \zeta(x)$, there are levels $y$ arbitrarily close to $x$ with $f(s, y) < 0$. So each point $(t, x)$ with $t \le \zeta(x)$ is a limit of points where $f < 0$. Conversely, let $s < t \le \zeta(x)$. If points $(s', y)$ with $f(s', y) < 0$ tend to $(t, x)$, then $s' > s$ in the end, and $f(s, y) < 0$ by (N). *2 ⇒ 3.* Close to each point of the region, there is a point where $f < 0$, and $f_\varepsilon < 0$ there for small $\varepsilon$. *3 ⇒ 2.* Take $f_\varepsilon := f + \varepsilon$: where $f_\varepsilon \le 0$, $f < 0$. *Convergence.* Around each point where $f > 0$, there is a neighbourhood on which $f_\varepsilon > 0$ for small $\varepsilon$. So the limit points of $\lbrace f_\varepsilon \le 0 \rbrace$ are in the region, and the last lines of the proof of Theorem 2 apply. ∎

Two examples of how the solutions depend on the family; each field is time-monotone with (Z), and positive at the start ([in Lean](#in-lean)).

- **Without (C), the limit depends on the family.** Let $f(t, x) := (1 - x)^+ - (x - 2)^+$, which is zero on $[1, 2]$, from the start $(0, 0)$, so $\overline{\varphi} = 1$ and $\overline\varphi^\ast = 2$. For $f_\varepsilon = f$ the solutions tend to $1$; for $f_\varepsilon = f + \sqrt{\varepsilon}$ they rise from $1$ to $2$ at the speed $1/\sqrt{\varepsilon}$, and tend to $2$. (C) fails on the levels $[1, 2]$, where $\zeta = \infty$ and $\zeta^\ast = -\infty$.

  <p align="center"><img alt="Two families from one start: for f the solutions tend to the barrier, for f + √ε to the strict barrier" src="../figures/strict_barrier.svg"></p>

- **At a jump, no limit.** Let $f(t, x) := t - \zeta(x)$ with $\zeta$ continuous, $\zeta(x) = x$ for $x \le 1$, $2 - x$ on $[1, 3/2]$ and $x - 1$ for $x \ge 3/2$, from the start $(0, -1)$. The field is strictly increasing in time, so (C) holds, and the barrier jumps at $t = 1$ from $1$ to $2$. At $t = 1$ the solutions for $f$ tend to $1$, and those for $f + \varepsilon^{1/3}$ tend to $2$.

**Remark (convergence of the zero paths).** Both parts of Theorem 2 also hold, from every start, if (Z) and (C) are replaced by a condition on the family: $\zeta_\varepsilon(x) \to \zeta(x)$ at every level $x \ge \xi$, where $\zeta_\varepsilon$ is the zero path of $f_\varepsilon$. For let $t' > t$ with $y := \overline{\varphi}(t') < \infty$. Then $\zeta(y) \ge t' > t$, so $f_\varepsilon(t, y) \le 0$ for small $\varepsilon$, and $\varphi_\varepsilon(t) \le y$. This is often easy to check, and it covers a fixed field. Neither assumption implies the other: in the first example, a fixed field fails (C); and $1 - x$ has (Z) and (C), but at the level $1$ its zero path is $\infty$, and that of $1 - x + \varepsilon$ is $-\infty$. *Status:* proved in Lean ([statement](#in-lean)).

## Proof of Theorem 2

Each $\varphi_\varepsilon$ is non-decreasing, as $f_\varepsilon \ge 0$ between $\xi$ and $\overline\varphi_\varepsilon$ (Result 1, Step 1).

**Step 1 (lower bound).** Let $\xi \le x < \overline{\varphi}(t)$. Then $f(t, \cdot) > 0$ on $[\xi, x]$, so by compactness there are $s \in [\tau, t)$ and $m > 0$ with $f_\varepsilon(s, \cdot) \ge m$ on $[\xi, x]$ for small $\varepsilon$, and by (N) also at later times. If $\varphi_\varepsilon(t) \le x$, then $\varphi_\varepsilon$ rises at speed at least $m/\varepsilon$ on $[s, t]$, so $m (t - s) \le \varepsilon (x - \xi)$. This fails for small $\varepsilon$.

**Step 2 (upper bound).** Let $x \ge \xi$ with $f(t, x) < 0$. Then $f_\varepsilon(t, x) < 0$ for small $\varepsilon$, so $\varphi_\varepsilon(t) \le \overline\varphi_\varepsilon(t) \le x$. In particular, $\varphi_\varepsilon$ has not blown up by $t$.

**Step 3 ((Z) and (C)).** We show that $\overline\varphi^\ast(s) \le \overline{\varphi}(t)$ for $\tau \le s < t$. Let $y := \overline{\varphi}(t) < \infty$. Then $f(t, y) \le 0$, so $s < \zeta(y)$, and by (Z) and (C) there are levels $z$ arbitrarily close to $y$ with $f(s, z) < 0$. If $y > \xi$, then $z \ge \xi$ for those close enough, so $\overline\varphi^\ast(s) \le y$. Let $y = \xi$. Then $f(\tau, \xi) \le f(t, \xi) \le 0$, so a solution arrives at the start from below. It first came to each level just below $\xi$ at a time when $f \ge 0$ there, so by (N) $f(s, \cdot) \ge 0$ at these levels. So again $z \ge \xi$.

**Step 4 (part 1).** Let $\overline{\varphi}$ be continuous at $t$. Then $\limsup \varphi_\varepsilon(t) \le \overline\varphi^\ast(t) \le \overline{\varphi}(t')$ for every $t' > t$, by Steps 2 and 3. Let $t' \downarrow t$. For a fixed field, $\varphi_\varepsilon \le \overline{\varphi}$ replaces this at every $t$.

**Step 5 (part 2).** By Steps 2 and 3, $\limsup \varphi_\varepsilon(s) \le \overline{\varphi}(t)$ for $\tau < s < t$; for a fixed field, this is clear. Write $\Gamma_\varepsilon$ for the graph of $\varphi_\varepsilon$, and $\Gamma$ for the completed graph.

- *Each point $(t, x)$ of $\Gamma$ is a limit of points of $\Gamma_\varepsilon$.* Let $\delta > 0$. Just before $t$ (or at $\tau$, if $t = \tau$), $\varphi_\varepsilon \le x + \delta$ for small $\varepsilon$; just after $t$, $\varphi_\varepsilon \ge x - \delta$. In between, by continuity, $\varphi_\varepsilon$ is within $\delta$ of $x$.
- *Each limit point $(t, x)$ of points $(t_\varepsilon, x_\varepsilon) \in \Gamma_\varepsilon$ is on $\Gamma$.* If $s < t$, then $t_\varepsilon > u$ for some $u \in (s, t)$, so $x_\varepsilon \ge \varphi_\varepsilon(u)$, and $x \ge \overline{\varphi}(u) \ge \overline{\varphi}(s)$. In the same way, $x \le \overline{\varphi}(s)$ if $s > t$.

By the first, $\limsup d(p, \Gamma_\varepsilon) \le d(p, \Gamma)$ for each point $p$; by the second and compactness, $\liminf d(p, \Gamma_\varepsilon) \ge d(p, \Gamma)$. Distance functions are $1$-Lipschitz, so this convergence is uniform on bounded sets. ∎

## Connections

[McCrickerd 2021](#mccrickerd2021spatially) proves the limit for moving fields that are strictly increasing in time and converge uniformly (Theorem 3.17 there, as uniform convergence of the exit times). The same limit appears in several fields under different names: [literature.md](literature.md#the-singular-limit). Its use for the square-root diffusion: [4-fast-reversion.md](4-fast-reversion.md). What the derivatives $\varepsilon \varphi_\varepsilon'$, and other functions of the solution, do in the limit: [h-compositions.md](appendices/h-compositions.md). Which paths are limits: all non-decreasing ones ([g-solution-space.md](appendices/g-solution-space.md#which-paths-are-singular-limits)).

## In Lean

In [SingularLimit.lean](../lean/TimeMonotoneODEs/SingularLimit.lean): `singularLimit_tendsto` and `singularLimit_graph` are the two parts of Theorem 2, and `singularLimit_bounds` is the remark on the bounds. Step 3 is `strictBarrierEqRightLim_of_start` in [Barriers.lean](../lean/TimeMonotoneODEs/SingularLimit/Barriers.lean). The rest is in [Appendices/](../lean/TimeMonotoneODEs/Appendices/):

- [LimitZeroPath.lean](../lean/TimeMonotoneODEs/Appendices/LimitZeroPath.lean): `singularLimit_tendsto_of_fixed` and `singularLimit_graph_of_fixed`, a fixed field; `singularLimit_tendsto_of_zeroPath` and `singularLimit_graph_of_zeroPath`, the remark on the zero paths;
- [UniformLimit.lean](../lean/TimeMonotoneODEs/Appendices/UniformLimit.lean): `singularLimit_uniform` and `singularLimit_firstTime`, parts 1 and 2 of the corollary, and the same for any graphs that converge; `firstTime` is the inverse;
- [HausdorffLimit.lean](../lean/TimeMonotoneODEs/Appendices/HausdorffLimit.lean): `singularLimit_hausdorffDist`, part 3;
- [LimitExamples.lean](../lean/TimeMonotoneODEs/Appendices/LimitExamples.lean): `exists_two_limits` and `exists_two_limits_at_jump`, the two examples; `exists_hausdorffEDist_eq_top`, the infinite Hausdorff distance; `exists_two_limits` and `exists_not_tendsto_zeroPath` also show that neither condition in the remark implies the other;
- [Stability.lean](../lean/TimeMonotoneODEs/Appendices/Stability.lean): `zeroPathEqEssLimsup_and_iff_closure`, `zeroPathEqEssLimsup_and_iff_stable` and `tendstoAttouchWets_nonpos`, Theorem 2′;
- [ZeroPath.lean](../lean/TimeMonotoneODEs/Appendices/ZeroPath.lean): `StrictInTime.strictBarrierEqRightLim`, the remark on every start, with `singularLimit_tendsto_of_barriers` and `singularLimit_graph_of_barriers` in SingularLimit.lean.

`SingularFamily` holds the setting: the fields `g ε`, their convergence, and the solutions `φ ε`, with values in $[-\infty, \infty]$ (`IsMaximalSolution`). `completedGraph` is the set of points above, and `TendstoAttouchWets` says that the distance functions converge locally uniformly. Lean's distance on $\mathbb{R}^2$ is the maximum of the two coordinate distances, not the Euclidean one; the two are within a factor $\sqrt{2}$, and give the same limits.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="beer1993topologies" name="beer1993topologies"></a>Gerald Beer (1993). *Topologies on Closed and Closed Convex Sets*. Springer. [doi:10.1007/978-94-015-8149-3](https://doi.org/10.1007/978-94-015-8149-3)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)

<a id="molchanov1998limit" name="molchanov1998limit"></a>Ilya S. Molchanov (1998). A limit theorem for solutions of inequalities. *Scandinavian Journal of Statistics* 25, 235–242. [doi:10.1111/1467-9469.00100](https://doi.org/10.1111/1467-9469.00100)

<a id="tikhonov1952systems" name="tikhonov1952systems"></a>A. N. Tikhonov (1952). Systems of differential equations containing small parameters in the derivatives. *Matematicheskii Sbornik (N.S.)* 31(73), 575–586. <https://www.mathnet.ru/eng/sm5548>

<a id="whitt2002stochastic" name="whitt2002stochastic"></a>Ward Whitt (2002). *Stochastic-Process Limits*. Springer. [doi:10.1007/b97479](https://doi.org/10.1007/b97479)
