# Result 2: the singular limit

Notation is in [setting.md](setting.md), and the hypotheses in [hypotheses.md](hypotheses.md).

Speed the field up: for $\varepsilon > 0$, consider

$$\varepsilon x' = f(t, x), \qquad x(\tau) = \xi.$$

The factor $1/\varepsilon$ does not change where $f \le 0$, so the zero path and the barrier do not change. As $\varepsilon \to 0$, the solutions press against the barrier $\overline{\varphi}$, which can jump.

## Statement

The *completed graph* of $\overline{\varphi}$ over $[\tau, T]$ is its graph with a vertical segment added across each jump, and one at $\tau$ from $\xi$ up to $\overline{\varphi}(\tau+)$.

**Theorem 2.** Let $f$ be time-monotone, with (B). For each $\varepsilon > 0$, let $\varphi_\varepsilon$ be a solution of $\varepsilon x' = f(t, x)$, $x(\tau) = \xi$, that stays within the bounds. Then, as $\varepsilon \to 0$:

1. $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ for every $t > \tau$;
2. for every $T > \tau$, the graph of $\varphi_\varepsilon$ over $[\tau, T]$ converges to the completed graph of $\overline{\varphi}$ over $[\tau, T]$ in Hausdorff distance.

*Status:* proved in Lean ([statement](#in-lean); [axioms, as checked in CI](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml)).

<p align="center"><img alt="Solutions of εx′ = f(t,x) press against the barrier as ε falls" src="../figures/singular_limit.svg"></p>

One field, $f(t,x) = t - \zeta(x)$, with a Brownian zero path $\zeta$. As $\varepsilon$ falls, the solutions press against the barrier, and on each of its jumps they climb the vertical segment of the completed graph.

If $f(\tau, \xi) \ge 0$, a solution within the bounds exists for each $\varepsilon$; if $f(\tau, \xi) < 0$, none does, as it would fall below $\xi$ at once. It is global under (B). Under (P) and (Z), every solution stays within the bounds (Result 1), so the theorem applies to the unique solution. Uniqueness is not used.

The convergence is from below, and there is no rate. This is a one-sided Tikhonov theorem without differentiability. Tikhonov asks that the root of $f(t, \cdot) = 0$ be an isolated, stable rest point ([Tikhonov 1952](#tikhonov1952systems)). Here the first root $\overline{\varphi}(t)$ attracts from below only, and nothing is differentiable.

## Proof

**Step 1 (the barrier is left-continuous).** For $x \ge \xi$, $x \ge \overline{\varphi}(t)$ exactly when $\min_{[\xi, x]} f(t, \cdot) \le 0$. The minimum is continuous in $(t, x)$, so the epigraph of $\overline{\varphi}$ is closed. A non-decreasing function with a closed epigraph is left-continuous.

**Step 2 (pointwise limit).** Each $\varphi_\varepsilon$ is non-decreasing (Result 1, Step 1, which uses $f(\tau, \xi) \ge 0$; this holds, as $\varphi_\varepsilon$ does not fall below $\xi$). Fix $t > \tau$ and $\eta > 0$, and put $x_1 := \overline{\varphi}(t) - \eta$. We may assume $x_1 > \xi$. By Step 1, there is $s \in [\tau, t)$ with $\overline{\varphi}(s) > x_1$. Then $f > 0$ on the compact set $[s, t] \times [\xi, x_1]$, so $f \ge m$ there for some $m > 0$. If $\varphi_\varepsilon(t) < x_1$, then $\varphi_\varepsilon \le x_1$ on $[s, t]$, so $\varphi_\varepsilon' \ge m / \varepsilon$ there, and

$$\varphi_\varepsilon(t) \ge \xi + \frac{m (t - s)}{\varepsilon}.$$

This fails once $\varepsilon < m(t - s)/(x_1 - \xi)$. So $\overline{\varphi}(t) - \eta \le \varphi_\varepsilon(t) \le \overline{\varphi}(t)$ for all small $\varepsilon$.

**Step 3 (Hausdorff limit).** Parametrise both graphs by the arc coordinate $r = t + x$. Along the graph of $\varphi_\varepsilon$, let $t_\varepsilon(r)$ be the time at which $t + \varphi_\varepsilon(t) = r$. Along the completed graph, let $\overline{t}(r) := \sup\lbrace t \ge \tau : t + \overline{\varphi}(t) \le r \rbrace$. Both maps are non-decreasing and 1-Lipschitz. Step 2 and $\varphi_\varepsilon \le \overline{\varphi}$ give $t_\varepsilon \to \overline{t}$ pointwise. A pointwise convergent family of 1-Lipschitz functions converges uniformly on compact sets. The points $(t_\varepsilon(r), r - t_\varepsilon(r))$ and $(\overline{t}(r), r - \overline{t}(r))$ are within $\sqrt{2}\ |t_\varepsilon(r) - \overline{t}(r)|$ of each other. This gives the Hausdorff convergence. ∎

## Moving fields

Now let the field move as well:

$$\varepsilon x' = f_\varepsilon(t, x), \qquad x(\tau) = \xi,$$

where each $f_\varepsilon$ is time-monotone, and $f_\varepsilon \to f$ uniformly on compact sets as $\varepsilon \to 0$; so $f$ is time-monotone. Write $\overline\varphi_\varepsilon$ for the barrier of $f_\varepsilon$. A fixed field cannot push a solution through a level where it touches zero, but a moving field can. So the bound above is the *strict barrier*, the first level at or above the start at which $f$ is negative:

$$\overline\varphi^\ast(t) := \inf\lbrace x \ge \xi : f(t, x) < 0 \rbrace \in [\xi, \infty].$$

By (N) it is non-decreasing, and as $\lbrace f < 0 \rbrace$ is open, it is right-continuous. So $\overline\varphi^\ast(t) \ge \overline{\varphi}(t+)$, the right limit of the barrier.

**(C)** $\overline\varphi^\ast(t) = \overline{\varphi}(t+)$ for every $t \ge \tau$: the strict barrier is the right-continuous version of the barrier.

(C) fails where $f$ touches zero without a change of sign over a period of time, as in the first example below. It holds when each $f(\cdot, x)$ is strictly increasing: for $s < t$, $f(s, \overline{\varphi}(t)) < f(t, \overline{\varphi}(t)) \le 0$, so $\overline\varphi^\ast(s) \le \overline{\varphi}(t)$, and so $\overline\varphi^\ast(s) \le \overline{\varphi}(s+)$.

**Theorem 2′.** Let $f_\varepsilon \to f$ as above, with (B) and (C) for $f$. For each small $\varepsilon > 0$, let $\varphi_\varepsilon$ be a solution of $\varepsilon x' = f_\varepsilon(t, x)$, $x(\tau) = \xi$, over $[\tau, T)$, that stays within its bounds, those of $f_\varepsilon$. Then, as $\varepsilon \to 0$:

1. for every $t \in (\tau, T)$, the limit points of $\varphi_\varepsilon(t)$ lie in $[\overline{\varphi}(t), \overline{\varphi}(t+)]$, the vertical segment of the completed graph at $t$; so $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ wherever the barrier is continuous, which is at all but countably many times;
2. for every such time $T_0 < T$, the graph of $\varphi_\varepsilon$ over $[\tau, T_0]$ converges to the completed graph of $\overline{\varphi}$ over $[\tau, T_0]$ in Hausdorff distance.

*Status:* proved on paper (below); not yet in Lean.

Under (P) and (Z) for each $f_\varepsilon$, the theorem applies to the unique solutions (Theorem 1). For finite $T$, Step 2 at $t = T$ also shows that, for small $\varepsilon$, they are bounded, so they exist over $[\tau, T)$. For $f_\varepsilon = f$, Theorem 2 gives more: the limit at every time, with no (C).

(C) is sharp: without it, the limit depends on the family. Say $\overline\varphi^\ast(s_0) > \overline{\varphi}(s_0+)$. Then $f(s_0, \cdot) \ge 0$ on $[\xi, \overline\varphi^\ast(s_0))$, and by (N) also at later times. So for $f_\varepsilon = f + \sqrt{\varepsilon}$, a solution rises through this interval after $s_0$ at speed at least $\varepsilon^{-1/2}$: at times just after $s_0$, its limit is at least $\overline\varphi^\ast(s_0)$, above the completed graph of $\overline{\varphi}$. For $f_\varepsilon = f$, the limit is that completed graph (Theorem 2).

Two examples show that Theorem 2′ cannot give more; each $f_\varepsilon$ in them is time-monotone, with (P) and (Z).

- **Without (C), the limit depends on the family.** Let $f(t, x) := (x - 1)^2 (2 - x)$, from the start $(0, 0)$, so $\overline{\varphi} = 1$. For $f - \varepsilon$ the solutions tend to $1$; for $f + \varepsilon$ they pass the level $1$ and tend to $2$.
- **At a jump, no limit.** Let $f(t, x) := t - \zeta(x)$ with $\zeta$ continuous, $\zeta(x) = x$ for $x \le 1$, $2 - x$ on $[1, 3/2]$ and $x - 1$ for $x \ge 3/2$, from the start $(0, -1)$. The field is strictly increasing in time, and the barrier jumps at $t = 1$ from $1$ to $2$. At $t = 1$ the solutions for $f - \varepsilon^{1/3}$ tend to $1$, and those for $f + \varepsilon^{1/3}$ tend to $2$.

**Proof.** Fix $T_1 \in (\tau, T)$, $t \in (\tau, T_1]$ and $\eta > 0$. Each step holds for all small $\varepsilon$.

*Step 1 (lower bound).* As in Step 2 of Theorem 2, if $x_1 := \overline{\varphi}(t) - \eta > \xi$, pick $s \in [\tau, t)$ with $\overline{\varphi}(s) > x_1$. Then $f(s, \cdot) > 0$ on $[\xi, x_1]$, and by (N) on the compact set $[s, T_1] \times [\xi, x_1]$. So $f_\varepsilon \ge m > 0$ there. As $\varphi_\varepsilon \ge \xi$, it rises at speed at least $m/\varepsilon$ while below $x_1$, so it comes to $x_1$ by time $s + \varepsilon (x_1 - \xi)/m < t$; as $f_\varepsilon > 0$ at the level $x_1$, it cannot fall back through it. So $\varphi_\varepsilon \ge x_1$ on $[t, T_1]$.

*Step 2 (upper bound).* By (C), $\overline\varphi^\ast(t) = \overline{\varphi}(t+)$, so there is $x_0 \in [\xi, \overline{\varphi}(t+) + \eta)$ with $f(t, x_0) < 0$. Then $f_\varepsilon(t, x_0) < 0$, so $\overline\varphi_\varepsilon(t) \le x_0$. Barriers are non-decreasing, so $\varphi_\varepsilon(s) \le \overline\varphi_\varepsilon(s) \le x_0$ for $s \le t$.

*Step 3 (limits).* Part 1 follows from Steps 1 and 2, and $\varphi_\varepsilon \ge \xi$. For part 2, take $T_1 = T_0$, and times $\tau = t_0 < t_1 < \dots < t_n = T_0$ less than $\eta$ apart; Steps 1 and 2 hold at all of them. For $t \in [t_i, t_{i+1}]$, $\varphi_\varepsilon(t)$ lies between $\overline{\varphi}(t_i) - \eta$ (for $i = 0$, $\xi$) and $\overline{\varphi}(t_{i+1}+) + \eta \le \overline{\varphi}(t_{i+2}) + \eta$ (for $i = n - 1$, $\overline{\varphi}(T_0) + \eta$, by continuity at $T_0$). The completed graph over $[t_i, t_{i+2}]$ passes through every level in between. Conversely, let $(s, y)$ be a point of the completed graph with $s \in [t_i, t_{i+1})$; at $s = T_0$, $y = \overline{\varphi}(T_0)$ is within $\eta$ of $\varphi_\varepsilon(T_0)$. Then $\varphi_\varepsilon(t_{i-1}) \le y + \eta$ (for $i = 0$, $\varphi_\varepsilon(\tau) = \xi \le y$) and $\varphi_\varepsilon(t_{i+1}) \ge y - \eta$. So $\varphi_\varepsilon$ passes within $\eta$ of $y$ between these times. ∎

## Connections

The Hausdorff limit comes from [McCrickerd 2021](#mccrickerd2021spatially), for moving fields that are strictly increasing in time and converge uniformly (Theorem 3.17 there, as uniform convergence of the exit times). Its example is the fast-reversion limit of [Mechkov 2015](#mechkov2015fast). That work uses the right-continuous version of the barrier, defined with $f < 0$ in place of $f \le 0$. Claude (Anthropic) saw that the left-continuous version, used here, also gives the pointwise limit at every time.

The same limit appears in several fields under different names. See [literature.md](literature.md).

## In Lean

In [SingularLimit.lean](../lean/TimeMonotoneODEs/SingularLimit.lean): `singularLimit_pointwise` and `singularLimit_hausdorff` (Theorem 2), and `completedGraph`, with `mem_completedGraph_iff`, which says what the completed graph is. The other definitions are listed in [setting.md](setting.md#in-lean) and [hypotheses.md](hypotheses.md#in-lean).

Lean writes the completed graph through the arc coordinate $r = t + x$ of Step 3, and `mem_completedGraph_iff` shows that this is the graph with its jumps filled in: above each time it is the segment between the left and right limits of the barrier. Lean's distance on $\mathbb{R}^2$ is the maximum of the two coordinate distances, not the Euclidean one; the two are within a factor $\sqrt{2}$, so the limit is the same. `graphOn` is Mathlib's graph of a function over a set. `hausdorffEDist` is the Hausdorff distance with values in $[0, \infty]$; Lean's real-valued `hausdorffDist` would read an infinite distance as $0$.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)

<a id="mechkov2015fast" name="mechkov2015fast"></a>Serguei Mechkov (2015). Fast-Reversion Limit of the Heston Model. SSRN preprint. [doi:10.2139/ssrn.2418631](https://doi.org/10.2139/ssrn.2418631)

<a id="tikhonov1952systems" name="tikhonov1952systems"></a>A. N. Tikhonov (1952). Systems of differential equations containing small parameters in the derivatives. *Matematicheskii Sbornik (N.S.)* 31(73), 575–586. <https://www.mathnet.ru/eng/sm5548>
