# Result 2: the singular limit

Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md).

For $\varepsilon > 0$, consider

$$\varepsilon x' = f_\varepsilon(t, x), \qquad x(\tau) = \xi,$$

where each field $f_\varepsilon$ is time-monotone, and $f_\varepsilon \to f$ uniformly on compact sets as $\varepsilon \to 0$; so $f$ is time-monotone. The factor $1/\varepsilon$ speeds the field up, and the solutions press against the barrier $\overline{\varphi}$ of $f$, which can jump.

## Statement

A fixed field cannot push a solution through a level where it touches zero, but a moving field can. So a second barrier matters, the *strict barrier*, the first level at or above the start at which $f$ is negative:

$$\overline\varphi^\ast(t) := \inf\lbrace x \ge \xi : f(t, x) < 0 \rbrace \in [\xi, \infty].$$

Let $\varphi_\varepsilon$ be a maximal solution with $\xi \le \varphi_\varepsilon \le \overline\varphi_\varepsilon$, where $\overline\varphi_\varepsilon$ is the barrier of $f_\varepsilon$. If it blows up, put $\varphi_\varepsilon = \infty$ from then on.

**Theorem 2.** For every $t > \tau$, as $\varepsilon \to 0$,

$$\overline{\varphi}(t) \le \liminf \varphi_\varepsilon(t) \le \limsup \varphi_\varepsilon(t) \le \overline\varphi^\ast(t).$$

Now assume **(C)**: $\overline\varphi^\ast(t) = \overline{\varphi}(t+)$ for every $t \ge \tau$, so the strict barrier is the right-continuous version of the barrier. Then:

1. $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ at every $t > \tau$ where the barrier is continuous, which is at all but countably many times;
2. the graphs of $\varphi_\varepsilon$ converge in Attouch–Wets distance to the completed graph of the barrier.

If the field does not move, $f_\varepsilon = f$, both parts hold without (C), and part 1 at every $t > \tau$.

*Status:* proved in Lean ([statement](#in-lean); [axioms, as checked in CI](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml)).

<p align="center"><img alt="Solutions of εx′ = f(t,x) press against the barrier as ε falls" src="../figures/singular_limit.svg"></p>

One fixed field, $f(t,x) = t - \zeta(x)$, with a Brownian zero path $\zeta$. As $\varepsilon$ falls, the solutions press against the barrier, and on each of its jumps they climb the vertical segment of the completed graph.

The barriers may be infinite: where $\overline{\varphi}(t) = \infty$, the solutions tend to $\infty$, or have blown up. Uniqueness is not used; under the assumptions of Result 1, for each $f_\varepsilon$, the theorem applies to the unique solution. There is no rate, and nothing is differentiable, unlike in Tikhonov's theorem, which asks that the root of $f(t, \cdot) = 0$ be an isolated, stable rest point ([Tikhonov 1952](#tikhonov1952systems)).

## Graphs, and the distance between them

The *completed graph* of $\overline{\varphi}$ is its graph over $[\tau, \infty)$ with a vertical segment added across each jump, and one at $\tau$ from $\xi$ up to $\overline{\varphi}(\tau+)$: the points $(t, x)$ with $t \ge \tau$, $x \ge \xi$, $\overline{\varphi}(s) \le x$ for $s \in [\tau, t)$, and $x \le \overline{\varphi}(s)$ for $s > t$.

These graphs are closed and unbounded. Closed sets $\Gamma_\varepsilon$ converge to $\Gamma$ in *Attouch–Wets distance* if

$$\sup_{|p| \le R} \big| d(p, \Gamma_\varepsilon) - d(p, \Gamma) \big| \to 0 \quad \text{for every } R,$$

where $d(p, \Gamma)$ is the distance from the point $p$ to the set ([Beer 1993](#beer1993topologies), Chapter 3). This is Hausdorff convergence on bounded sets, without trouble at their edges: nothing is cut. If a graph is cut at a time $T$ at which the barrier jumps, the limit need not exist, as the second example below shows. Over $[\tau, T]$, with the barrier finite and continuous at $T$, part 2 gives convergence in the usual Hausdorff distance, which for completed graphs is Skorokhod's $M_2$ convergence ([Whitt 2002](#whitt2002stochastic)).

## (C) is sharp

(C) holds if each $f(\cdot, x)$ is strictly increasing: if $s < t$ and $x := \overline{\varphi}(t) < \infty$, then $f(s, x) < f(t, x) \le 0$, so $\overline\varphi^\ast(s) \le \overline{\varphi}(t)$. It fails where $f$ touches zero without a change of sign over a period of time.

**Theorem 2′.** If (C) fails, there is a time at which the barrier is continuous, but at which the solutions for $f_\varepsilon = f + \sqrt{\varepsilon}$ do not tend to it.

*Status:* proved in Lean (`sharpness_limit`).

If $f(\tau, \xi) \ge 0$, such solutions exist, by Peano's theorem. So for such $f$, (C) is exactly the condition under which part 1 holds for every family $f_\varepsilon \to f$.

**Proof.** As $\lbrace f < 0 \rbrace$ is open, $\overline{\varphi}(s+) \le \overline\varphi^\ast(s)$ always. If (C) fails at $s$, take $M$ strictly between the two. Then $f(s, \cdot) \ge 0$ on $[\xi, M]$, and by (N) also at later times. So the solutions for $f + \sqrt{\varepsilon}$ rise there at speed at least $1/\sqrt{\varepsilon}$, and pass $M$ just after $s$. But $\overline{\varphi} < M$ just after $s$. ∎

Two examples; each $f_\varepsilon$ in them is time-monotone, with (P) and (Z).

- **Without (C), the limit depends on the family.** Let $f(t, x) := (x - 1)^2 (2 - x)$, from the start $(0, 0)$, so $\overline{\varphi} = 1$ and $\overline\varphi^\ast = 2$. For $f - \varepsilon$ the solutions tend to $1$; for $f + \varepsilon$ they pass the level $1$ and tend to $2$.
- **At a jump, no limit.** Let $f(t, x) := t - \zeta(x)$ with $\zeta$ continuous, $\zeta(x) = x$ for $x \le 1$, $2 - x$ on $[1, 3/2]$ and $x - 1$ for $x \ge 3/2$, from the start $(0, -1)$. The field is strictly increasing in time, and the barrier jumps at $t = 1$ from $1$ to $2$. At $t = 1$ the solutions for $f - \varepsilon^{1/3}$ tend to $1$, and those for $f + \varepsilon^{1/3}$ tend to $2$.

**Remark (convergence of the zero paths).** Parts 1 and 2 also hold if (C) is replaced by a condition on the family: $\zeta_\varepsilon(x) \to \zeta(x)$ at every level $x \ge \xi$, where $\zeta_\varepsilon$ is the zero path of $f_\varepsilon$. For let $t' > t$ with $y := \overline{\varphi}(t') < \infty$. Then $\zeta(y) \ge t' > t$, so $f_\varepsilon(t, y) \le 0$ for small $\varepsilon$, and $\varphi_\varepsilon(t) \le y$. This is often easy to check, and it covers a fixed field. Neither condition implies the other, and this one is not sharp: in the first example, the zero path of $f + \varepsilon^3$ at the level $1$ does not converge, but the solutions still tend to $1$, as they pass this level too slowly.

## Proof of Theorem 2

Each $\varphi_\varepsilon$ is non-decreasing, as $f_\varepsilon \ge 0$ between $\xi$ and $\overline\varphi_\varepsilon$ (Result 1, Step 1).

**Step 1 (lower bound).** Let $\xi \le x < \overline{\varphi}(t)$. Then $f(t, \cdot) > 0$ on $[\xi, x]$, so by compactness there are $s \in [\tau, t)$ and $m > 0$ with $f_\varepsilon(s, \cdot) \ge m$ on $[\xi, x]$ for small $\varepsilon$, and by (N) also at later times. If $\varphi_\varepsilon(t) \le x$, then $\varphi_\varepsilon$ rises at speed at least $m/\varepsilon$ on $[s, t]$, so $m (t - s) \le \varepsilon (x - \xi)$. This fails for small $\varepsilon$.

**Step 2 (upper bound).** Let $x \ge \xi$ with $f(t, x) < 0$. Then $f_\varepsilon(t, x) < 0$ for small $\varepsilon$, so $\varphi_\varepsilon(t) \le \overline\varphi_\varepsilon(t) \le x$. In particular, $\varphi_\varepsilon$ has not blown up by $t$.

**Step 3 (part 1).** Where $\overline{\varphi}$ is continuous, (C) gives $\overline\varphi^\ast(t) = \overline{\varphi}(t)$. For a fixed field, $\varphi_\varepsilon \le \overline{\varphi}$ replaces Step 2 at every $t$.

**Step 4 (part 2).** The upper bound under (C), or for a fixed field, gives $\limsup \varphi_\varepsilon(s) \le \overline{\varphi}(t)$ for $s < t$. Write $\Gamma_\varepsilon$ for the graph of $\varphi_\varepsilon$, and $\Gamma$ for the completed graph.

- *Each point $(t, x)$ of $\Gamma$ is a limit of points of $\Gamma_\varepsilon$.* Let $\delta > 0$. Just before $t$ (or at $\tau$, if $t = \tau$), $\varphi_\varepsilon \le x + \delta$ for small $\varepsilon$; just after $t$, $\varphi_\varepsilon \ge x - \delta$. In between, by continuity, $\varphi_\varepsilon$ is within $\delta$ of $x$.
- *Each limit point $(t, x)$ of points $(t_\varepsilon, x_\varepsilon) \in \Gamma_\varepsilon$ is on $\Gamma$.* If $s < t$, then $t_\varepsilon > u$ for some $u \in (s, t)$, so $x_\varepsilon \ge \varphi_\varepsilon(u)$, and $x \ge \overline{\varphi}(u) \ge \overline{\varphi}(s)$. In the same way, $x \le \overline{\varphi}(s)$ if $s > t$.

By the first, $\limsup d(p, \Gamma_\varepsilon) \le d(p, \Gamma)$ for each point $p$; by the second and compactness, $\liminf d(p, \Gamma_\varepsilon) \ge d(p, \Gamma)$. Distance functions are $1$-Lipschitz, so this convergence is uniform on bounded sets. ∎

## Connections

[McCrickerd 2021](#mccrickerd2021spatially) proves the limit for moving fields that are strictly increasing in time and converge uniformly (Theorem 3.17 there, as uniform convergence of the exit times). The same limit appears in several fields under different names: [literature.md](literature.md#the-singular-limit). Its use for the square-root diffusion: [fast-reversion.md](fast-reversion.md).

## In Lean

In [SingularLimit.lean](../lean/TimeMonotoneODEs/SingularLimit.lean): `singularLimit_bounds`, `singularLimit_tendsto` and `singularLimit_graph` are Theorem 2, in this order, and `singularLimit_tendsto_of_fixed` and `singularLimit_graph_of_fixed` its last sentence. Theorem 2′ is `sharpness_limit`, in [LimitSharpness.lean](../lean/TimeMonotoneODEs/Further/LimitSharpness.lean).

`SingularFamily` holds the setting: the fields `g ε`, their convergence, and the solutions `φ ε`, with values in $[-\infty, \infty]$ (`IsMaximalSolution`). (C) is `StrictBarrierEqRightLim`. `completedGraph` is the set of points above, and `TendstoAttouchWets` says that the distance functions converge locally uniformly. Lean's distance on $\mathbb{R}^2$ is the maximum of the two coordinate distances, not the Euclidean one; the two are within a factor $\sqrt{2}$, and give the same limits.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="beer1993topologies" name="beer1993topologies"></a>Gerald Beer (1993). *Topologies on Closed and Closed Convex Sets*. Springer. [doi:10.1007/978-94-015-8149-3](https://doi.org/10.1007/978-94-015-8149-3)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)

<a id="tikhonov1952systems" name="tikhonov1952systems"></a>A. N. Tikhonov (1952). Systems of differential equations containing small parameters in the derivatives. *Matematicheskii Sbornik (N.S.)* 31(73), 575–586. <https://www.mathnet.ru/eng/sm5548>

<a id="whitt2002stochastic" name="whitt2002stochastic"></a>Ward Whitt (2002). *Stochastic-Process Limits*. Springer. [doi:10.1007/b97479](https://doi.org/10.1007/b97479)
