# Result 2: the singular limit

Notation and hypotheses are in [setting.md](setting.md).

Speed the field up: for $\varepsilon > 0$, consider

$$\varepsilon x' = f(t, x), \qquad x(\tau) = \xi.$$

The factor $1/\varepsilon$ does not change the zero set or the barrier. As $\varepsilon \to 0$, the solutions press against the barrier $\overline{\varphi}$, which can jump.

## Statement

The *completed graph* of $\overline{\varphi}$ over $[\tau, T]$ is its graph with a vertical segment added across each jump, and one at $\tau$ from $\xi$ up to $\overline{\varphi}(\tau+)$.

**Theorem 2.** Let $f$ be in the class, with $f(\tau, \xi) \ge 0$ and (B). For each $\varepsilon > 0$, let $\varphi_\varepsilon$ be a solution of $\varepsilon x' = f(t, x)$, $x(\tau) = \xi$, that stays within the bounds. Then, as $\varepsilon \to 0$:

1. $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ for every $t > \tau$;
2. for every $T > \tau$, the graph of $\varphi_\varepsilon$ over $[\tau, T]$ converges to the completed graph of $\overline{\varphi}$ over $[\tau, T]$ in Hausdorff distance.

*Status:* proved in Lean, as `TimeMonotoneODEs.singularLimit_pointwise` and `TimeMonotoneODEs.singularLimit_hausdorff`.

A solution within the bounds exists for each $\varepsilon$. It is global under (B). Under (P) and (Z), every solution stays within the bounds (Result 1), so the theorem applies to the unique solution. Uniqueness is not used.

The convergence is from below, and there is no rate. This is a one-sided Tikhonov theorem without differentiability. Tikhonov asks that the root of $f(t, \cdot) = 0$ be an isolated, stable rest point [@tikhonov_1952]. Here the first root $\overline{\varphi}(t)$ attracts from below only, and nothing is differentiable.

## Proof

**Step 1 (the barrier is left-continuous).** For $x \ge \xi$, $x \ge \overline{\varphi}(t)$ exactly when $\min_{[\xi, x]} f(t, \cdot) \le 0$. The minimum is continuous in $(t, x)$, so the epigraph of $\overline{\varphi}$ is closed. A non-decreasing function with a closed epigraph is left-continuous.

**Step 2 (pointwise limit).** Each $\varphi_\varepsilon$ is non-decreasing (Result 1, Step 1). Fix $t > \tau$ and $\eta > 0$, and put $x_* := \overline{\varphi}(t) - \eta$. We may assume $x_* > \xi$. By Step 1, there is $s \in [\tau, t)$ with $\overline{\varphi}(s) > x_*$. Then $f > 0$ on the compact set $[s, t] \times [\xi, x_*]$, so $f \ge m$ there for some $m > 0$. If $\varphi_\varepsilon(t) < x_*$, then $\varphi_\varepsilon \le x_*$ on $[s, t]$, so $\varphi_\varepsilon' \ge m / \varepsilon$ there, and

$$\varphi_\varepsilon(t) \ge \xi + \frac{m (t - s)}{\varepsilon}.$$

This fails once $\varepsilon < m(t - s)/(x_* - \xi)$. So $\overline{\varphi}(t) - \eta \le \varphi_\varepsilon(t) \le \overline{\varphi}(t)$ for all small $\varepsilon$.

**Step 3 (Hausdorff limit).** Parametrise both graphs by the arc coordinate $r = t + x$. Along the graph of $\varphi_\varepsilon$, let $t_\varepsilon(r)$ be the time at which $t + \varphi_\varepsilon(t) = r$. Along the completed graph, let $\overline{t}(r) := \sup\{t \ge \tau : t + \overline{\varphi}(t) \le r\}$. Both maps are non-decreasing and 1-Lipschitz. Step 2 and $\varphi_\varepsilon \le \overline{\varphi}$ give $t_\varepsilon \to \overline{t}$ pointwise. A pointwise convergent family of 1-Lipschitz functions converges uniformly on compact sets. The points $(t_\varepsilon(r), r - t_\varepsilon(r))$ and $(\overline{t}(r), r - \overline{t}(r))$ are within $\sqrt{2}\,|t_\varepsilon(r) - \overline{t}(r)|$ of each other. This gives the Hausdorff convergence. ∎

## Connections

The same limit appears in several fields under different names.

- **Rate-independent systems.** For separable fields with a smooth loading, this is the quasistatic, or vanishing-viscosity, limit [@mielke_2012; @rossi_2013]. Step 3 uses the arc-length parametrisation introduced there [@efendiev_2006].
- **Probability and finance.** For the square-root diffusion, it is the fast-reversion limit, in which the reversion speed and the volatility grow together [@mechkov_2015]. For fields strictly increasing in time, the limit and the convergence of the inverses are in [@mccrickerd_2021].
- **Physics.** The quasistatic limit of a driven domain wall [@alessandro_1990] is a standard object [@colaiori_2008]. It is written as a first passage and a running maximum in [@ledoussal_2009].
- **Path spaces.** Hausdorff convergence of completed graphs is Skorokhod's $M_2$ convergence [@skorokhod_1956; @whitt_2002].
