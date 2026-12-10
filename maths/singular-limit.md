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

## Connections

The Hausdorff limit comes from [McCrickerd 2021](#mccrickerd2021spatially), which uses the right-continuous version of the barrier, defined with $f < 0$ in place of $f \le 0$. Claude (Anthropic) saw that the left-continuous version, used here, also gives the pointwise limit at every time.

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

<a id="tikhonov1952systems" name="tikhonov1952systems"></a>A. N. Tikhonov (1952). Systems of differential equations containing small parameters in the derivatives. *Matematicheskii Sbornik (N.S.)* 31(73), 575–586. <https://www.mathnet.ru/eng/sm5548>
