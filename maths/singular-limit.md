# Result 2: the singular limit

Notation and hypotheses are in [setting.md](setting.md).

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

**Step 2 (pointwise limit).** Each $\varphi_\varepsilon$ is non-decreasing (Result 1, Step 1, which uses $f(\tau, \xi) \ge 0$; this holds, as $\varphi_\varepsilon$ does not fall below $\xi$). Fix $t > \tau$ and $\eta > 0$, and put $x_* := \overline{\varphi}(t) - \eta$. We may assume $x_* > \xi$. By Step 1, there is $s \in [\tau, t)$ with $\overline{\varphi}(s) > x_*$. Then $f > 0$ on the compact set $[s, t] \times [\xi, x_*]$, so $f \ge m$ there for some $m > 0$. If $\varphi_\varepsilon(t) < x_*$, then $\varphi_\varepsilon \le x_*$ on $[s, t]$, so $\varphi_\varepsilon' \ge m / \varepsilon$ there, and

$$\varphi_\varepsilon(t) \ge \xi + \frac{m (t - s)}{\varepsilon}.$$

This fails once $\varepsilon < m(t - s)/(x_* - \xi)$. So $\overline{\varphi}(t) - \eta \le \varphi_\varepsilon(t) \le \overline{\varphi}(t)$ for all small $\varepsilon$.

**Step 3 (Hausdorff limit).** Parametrise both graphs by the arc coordinate $r = t + x$. Along the graph of $\varphi_\varepsilon$, let $t_\varepsilon(r)$ be the time at which $t + \varphi_\varepsilon(t) = r$. Along the completed graph, let $\overline{t}(r) := \sup\lbrace t \ge \tau : t + \overline{\varphi}(t) \le r \rbrace$. Both maps are non-decreasing and 1-Lipschitz. Step 2 and $\varphi_\varepsilon \le \overline{\varphi}$ give $t_\varepsilon \to \overline{t}$ pointwise. A pointwise convergent family of 1-Lipschitz functions converges uniformly on compact sets. The points $(t_\varepsilon(r), r - t_\varepsilon(r))$ and $(\overline{t}(r), r - \overline{t}(r))$ are within $\sqrt{2}\ |t_\varepsilon(r) - \overline{t}(r)|$ of each other. This gives the Hausdorff convergence. ∎

## Moving fields

Now let the field move as well:

$$\varepsilon x' = f_\varepsilon(t, x), \qquad x(\tau) = \xi,$$

where each $f_\varepsilon$ is continuous, and $f_\varepsilon \to f$ uniformly on compact sets as $\varepsilon \to 0$. The fields $f_\varepsilon$ need not be time-monotone. A fixed field cannot push a solution through a level where it touches zero, but a moving field can. So the bound above is the *strict barrier*, the first level at or above the start at which $f$ is negative:

$$\overline{\varphi}^*(t) := \inf\lbrace x \ge \xi : f(t, x) < 0 \rbrace \in [\xi, \infty].$$

By (N) it is non-decreasing, and as $\lbrace f < 0 \rbrace$ is open, it is right-continuous. So $\overline{\varphi}^*(t) \ge \overline{\varphi}(t+)$, the right limit of the barrier.

**(C)** $\overline{\varphi}^*(t) = \overline{\varphi}(t+)$ for every $t \ge \tau$: the strict barrier is the right-continuous version of the barrier.

(C) fails, for example, where $f$ touches zero without a change of sign over a period of time, as in the first example below. It holds when each $f(\cdot, x)$ is strictly increasing: for $s < t$, $f(s, \overline{\varphi}(t)) < f(t, \overline{\varphi}(t)) = 0$, so $\overline{\varphi}^*(s) \le \overline{\varphi}(t)$, and so $\overline{\varphi}^*(s) \le \overline{\varphi}(s+)$.

**Theorem 2′.** Let $f$ be time-monotone, with (P) and (B), and let $f_\varepsilon \to f$ as above. For each small $\varepsilon > 0$, let $\varphi_\varepsilon$ be a solution of $\varepsilon x' = f_\varepsilon(t, x)$, $x(\tau) = \xi$, over $[\tau, T)$. Then, as $\varepsilon \to 0$:

1. $\overline{\varphi}(t) \le \liminf \varphi_\varepsilon(t) \le \limsup \varphi_\varepsilon(t) \le \overline{\varphi}^*(t)$ for every $t \in (\tau, T)$;
2. under (C), the limit points of $\varphi_\varepsilon(t)$ lie in $[\overline{\varphi}(t), \overline{\varphi}(t+)]$, the vertical segment of the completed graph at $t$. So $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ wherever the barrier is continuous, which is at all but countably many times. And for every such time $T_0 < T$, the graph of $\varphi_\varepsilon$ over $[\tau, T_0]$ converges to the completed graph of $\overline{\varphi}$ over $[\tau, T_0]$ in Hausdorff distance.

*Status:* proved on paper (below); not yet in Lean.

Under (C), Steps 1 and 3 below also show that, for small $\varepsilon$, every solution exists over $[\tau, T)$. For a fixed field and solutions within the bounds, Theorem 2 gives more: the limit at every time, with no (C). Two examples show that Theorem 2′ cannot give more.

- **Without (C), no limit.** Let $f(t, x) := (x - 1)^2 (2 - x)$, from the start $(0, 0)$. Then $\overline{\varphi} = 1$ and $\overline{\varphi}^* = 2$. For $f - \varepsilon$ the solutions tend to $1$; for $f + \varepsilon$ they pass the level $1$ and tend to $2$. So both bounds of part 1 are attained.
- **At a jump, no limit.** Let $f(t, x) := t - \zeta(x)$ with $\zeta$ continuous, $\zeta(x) = x$ for $x \le 1$, $2 - x$ on $[1, 3/2]$ and $x - 1$ for $x \ge 3/2$, from the start $(0, 0)$. The field is strictly increasing in time, and the barrier jumps at $t = 1$ from $1$ to $2$. At $t = 1$ the solutions for $f - \varepsilon^{1/3}$ tend to $1$, and those for $f + \varepsilon^{1/3}$ tend to $2$.

**Proof.** Fix $T_1 \in (\tau, T)$ and $\eta > 0$. Each step holds for all small $\varepsilon$.

*Step 1 (no escape downward).* By (P), some level $y \in (\xi - \eta, \xi)$ has $f(\tau, y) > 0$. By (N), $f(\cdot, y) \ge f(\tau, y)$, so $f_\varepsilon(\cdot, y) > 0$ on $[\tau, T_1]$. A solution cannot fall through a level where the field is positive, so $\varphi_\varepsilon \ge \xi - \eta$ on $[\tau, T_1]$. If $\overline{\varphi}(t) = \xi$, this is the lower bound of part 1.

*Step 2 (lower bound).* As in Step 2 of Theorem 2, if $x_* := \overline{\varphi}(t) - \eta > \xi$, pick $s \in [\tau, t)$ with $\overline{\varphi}(s) > x_*$. Then $f(s, \cdot) > 0$ on $[\xi, x_*]$, so, by continuity, on $[\xi - \eta', x_*]$ for some $\eta' \in (0, \eta)$, and by (N) on the compact set $[s, T_1] \times [\xi - \eta', x_*]$. So $f_\varepsilon \ge m > 0$ there, and by Step 1 for $\eta'$ the solution stays above $\xi - \eta'$. It cannot fall through $x_*$ after $s$, and below $x_*$ it rises at speed at least $m/\varepsilon$. So $\varphi_\varepsilon \ge x_*$ on $[t, T_1]$.

*Step 3 (upper bound).* If $\overline{\varphi}^*(t) < \infty$, pick $x_0 < \overline{\varphi}^*(t) + \eta$ with $f(t, x_0) < 0$; then $x_0 > \xi$, as $f(t, \xi) \ge f(\tau, \xi) \ge 0$. By (N), $f(s, x_0) \le f(t, x_0) < 0$ for $s \le t$, so $f_\varepsilon(\cdot, x_0) < 0$ on $[\tau, t]$. A solution cannot rise through a level where the field is negative, so $\varphi_\varepsilon < x_0$ on $[\tau, t]$.

*Step 4 (limits, under (C)).* Part 2 at each time follows from Steps 1 to 3. For the graphs, take $T_1 = T_0$, and times $\tau = t_0 < t_1 < \dots < t_n = T_0$ less than $\eta$ apart; Steps 1 to 3 hold at all of them. For $t \in [t_i, t_{i+1}]$, $\varphi_\varepsilon(t)$ lies between $\overline{\varphi}(t_i) - \eta$ (for $i = 0$, $\xi - \eta$) and $\overline{\varphi}^*(t_{i+1}) + \eta \le \overline{\varphi}(t_{i+2}) + \eta$ (for $i = n - 1$, $\overline{\varphi}(T_0) + \eta$, by continuity at $T_0$). The completed graph over $[t_i, t_{i+2}]$ passes through every level in between. Conversely, let $(s, y)$ be a point of the completed graph with $s \in [t_i, t_{i+1})$; at $s = T_0$, $y = \overline{\varphi}(T_0)$ is within $\eta$ of $\varphi_\varepsilon(T_0)$. Then $\varphi_\varepsilon(t_{i-1}) \le y + \eta$ (for $i = 0$, $\varphi_\varepsilon(\tau) = \xi \le y$) and $\varphi_\varepsilon(t_{i+1}) \ge y - \eta$. So $\varphi_\varepsilon$ passes within $\eta$ of $y$ between these times. ∎

## Connections

The Hausdorff limit comes from [McCrickerd 2021](#mccrickerd2021spatially), for moving fields that are strictly increasing in time and converge uniformly (Theorem 3.17 there, as uniform convergence of the exit times). Its example is the fast-reversion limit of [Mechkov 2015](#mechkov2015fast). That work uses the right-continuous version of the barrier, defined with $f < 0$ in place of $f \le 0$. Claude (Anthropic) saw that the left-continuous version, used here, also gives the pointwise limit at every time.

The same limit appears in several fields under different names. See [literature.md](literature.md).

## In Lean

The statements as Lean proves them, the definitions they add, and a lemma that says what the completed graph is, copied from [lean/](../lean/); the other definitions are at the end of [setting.md](setting.md#in-lean).

```lean
theorem singularLimit_pointwise (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) {T : ℝ}
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ ε > 0, IsSolution (fun t x ↦ f t x / ε) τ ξ T (φ ε))
    (hW : ∀ ε > 0, WithinBounds f τ ξ T (φ ε)) {t : ℝ} (ht : t ∈ Ioo τ T) :
    Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t))

theorem singularLimit_hausdorff (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ)
    (hφ : ∀ ε > 0, IsSolution (fun t x ↦ f t x / ε) τ ξ T (φ ε))
    (hW : ∀ ε > 0, WithinBounds f τ ξ T (φ ε)) (hT₀ : T₀ ∈ Ioo τ T) :
    Tendsto (fun ε ↦ hausdorffEDist ((Icc τ T₀).graphOn (φ ε)) (completedGraph f τ ξ T₀))
      (𝓝[>] 0) (𝓝 0)

noncomputable def completedGraph (f : ℝ → ℝ → ℝ) (τ ξ T₀ : ℝ) : Set (ℝ × ℝ) :=
  (fun r ↦ (barrierArcTime f τ ξ T₀ r, r - barrierArcTime f τ ξ T₀ r)) ''
    Icc (τ + ξ) (T₀ + barrier f ξ T₀)

theorem mem_completedGraph_iff (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) (hτ : τ ≤ T₀)
    {t x : ℝ} : (t, x) ∈ completedGraph f τ ξ T₀ ↔ t ∈ Icc τ T₀ ∧ ξ ≤ x ∧
      x ≤ barrier f ξ T₀ ∧ (∀ s ∈ Ico τ t, barrier f ξ s ≤ x) ∧
      ∀ s ∈ Ioc t T₀, x ≤ barrier f ξ s

noncomputable def barrierArcTime (f : ℝ → ℝ → ℝ) (τ ξ T₀ : ℝ) (r : ℝ) : ℝ :=
  sSup (insert τ {t | t ∈ Icc τ T₀ ∧ t + barrier f ξ t ≤ r})
```

Lean writes the completed graph through the arc coordinate $r = t + x$ of Step 3, and `mem_completedGraph_iff` shows that this is the graph with its jumps filled in: above each time it is the segment between the left and right limits of the barrier. Lean's distance on $\mathbb{R}^2$ is the maximum of the two coordinate distances, not the Euclidean one; the two are within a factor $\sqrt{2}$, so the limit is the same. `graphOn` is Mathlib's graph of a function over a set. `hausdorffEDist` is the Hausdorff distance with values in $[0, \infty]$; Lean's real-valued `hausdorffDist` would read an infinite distance as $0$.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)

<a id="mechkov2015fast" name="mechkov2015fast"></a>Serguei Mechkov (2015). Fast-Reversion Limit of the Heston Model. SSRN preprint. [doi:10.2139/ssrn.2418631](https://doi.org/10.2139/ssrn.2418631)

<a id="tikhonov1952systems" name="tikhonov1952systems"></a>A. N. Tikhonov (1952). Systems of differential equations containing small parameters in the derivatives. *Matematicheskii Sbornik (N.S.)* 31(73), 575–586. <https://www.mathnet.ru/eng/sm5548>
