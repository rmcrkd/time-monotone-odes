# Result 2: the singular limit

Notation and hypotheses are in [setting.md](setting.md).

Speed the field up: for $\varepsilon > 0$, consider

$$\varepsilon x' = f(t, x), \qquad x(\tau) = \xi.$$

The factor $1/\varepsilon$ does not change where $f \le 0$, so the zero path and the barrier do not change. As $\varepsilon \to 0$, the solutions press against the barrier $\overline{\varphi}$, which can jump.

## Statement

The *completed graph* of $\overline{\varphi}$ over $[\tau, T]$ is its graph with a vertical segment added across each jump, and one at $\tau$ from $\xi$ up to $\overline{\varphi}(\tau+)$.

**Theorem 2.** Let $f$ be in the class, with $f(\tau, \xi) \ge 0$ and (B). For each $\varepsilon > 0$, let $\varphi_\varepsilon$ be a solution of $\varepsilon x' = f(t, x)$, $x(\tau) = \xi$, that stays within the bounds. Then, as $\varepsilon \to 0$:

1. $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ for every $t > \tau$;
2. for every $T > \tau$, the graph of $\varphi_\varepsilon$ over $[\tau, T]$ converges to the completed graph of $\overline{\varphi}$ over $[\tau, T]$ in Hausdorff distance.

*Status:* proved in Lean, as `TimeMonotoneODEs.singularLimit_pointwise` and `TimeMonotoneODEs.singularLimit_hausdorff`.

<p align="center"><img alt="Solutions of εx′ = f(t,x) press against the barrier as ε falls" src="../figures/singular_limit.svg"></p>

One field, $f(t,x) = t - \zeta(x)$, with a Brownian zero path $\zeta$. As $\varepsilon$ falls, the solutions press against the barrier, and on each of its jumps they climb the vertical segment of the completed graph.

A solution within the bounds exists for each $\varepsilon$. It is global under (B). Under (P) and (Z), every solution stays within the bounds (Result 1), so the theorem applies to the unique solution. Uniqueness is not used.

The convergence is from below, and there is no rate. This is a one-sided Tikhonov theorem without differentiability. Tikhonov asks that the root of $f(t, \cdot) = 0$ be an isolated, stable rest point ([Tikhonov 1952](#tikhonov1952systems)). Here the first root $\overline{\varphi}(t)$ attracts from below only, and nothing is differentiable.

## Proof

**Step 1 (the barrier is left-continuous).** For $x \ge \xi$, $x \ge \overline{\varphi}(t)$ exactly when $\min_{[\xi, x]} f(t, \cdot) \le 0$. The minimum is continuous in $(t, x)$, so the epigraph of $\overline{\varphi}$ is closed. A non-decreasing function with a closed epigraph is left-continuous.

**Step 2 (pointwise limit).** Each $\varphi_\varepsilon$ is non-decreasing (Result 1, Step 1). Fix $t > \tau$ and $\eta > 0$, and put $x_* := \overline{\varphi}(t) - \eta$. We may assume $x_* > \xi$. By Step 1, there is $s \in [\tau, t)$ with $\overline{\varphi}(s) > x_*$. Then $f > 0$ on the compact set $[s, t] \times [\xi, x_*]$, so $f \ge m$ there for some $m > 0$. If $\varphi_\varepsilon(t) < x_*$, then $\varphi_\varepsilon \le x_*$ on $[s, t]$, so $\varphi_\varepsilon' \ge m / \varepsilon$ there, and

$$\varphi_\varepsilon(t) \ge \xi + \frac{m (t - s)}{\varepsilon}.$$

This fails once $\varepsilon < m(t - s)/(x_* - \xi)$. So $\overline{\varphi}(t) - \eta \le \varphi_\varepsilon(t) \le \overline{\varphi}(t)$ for all small $\varepsilon$.

**Step 3 (Hausdorff limit).** Parametrise both graphs by the arc coordinate $r = t + x$. Along the graph of $\varphi_\varepsilon$, let $t_\varepsilon(r)$ be the time at which $t + \varphi_\varepsilon(t) = r$. Along the completed graph, let $\overline{t}(r) := \sup\lbrace t \ge \tau : t + \overline{\varphi}(t) \le r \rbrace$. Both maps are non-decreasing and 1-Lipschitz. Step 2 and $\varphi_\varepsilon \le \overline{\varphi}$ give $t_\varepsilon \to \overline{t}$ pointwise. A pointwise convergent family of 1-Lipschitz functions converges uniformly on compact sets. The points $(t_\varepsilon(r), r - t_\varepsilon(r))$ and $(\overline{t}(r), r - \overline{t}(r))$ are within $\sqrt{2}\ |t_\varepsilon(r) - \overline{t}(r)|$ of each other. This gives the Hausdorff convergence. ∎

## Connections

The same limit appears in several fields under different names.

- **Rate-independent systems.** For separable fields with a smooth loading, this is the quasistatic, or vanishing-viscosity, limit ([Mielke et al. 2012](#mielke2012bv); [Rossi and Savaré 2013](#rossi2013characterization)). Step 3 uses the arc-length parametrisation introduced there ([Efendiev and Mielke 2006](#efendiev2006rate)).
- **Probability and finance.** For the square-root diffusion, it is the fast-reversion limit, in which the reversion speed and the volatility grow together ([Mechkov 2015](#mechkov2015fast)). For fields strictly increasing in time, the limit and the convergence of the inverses are in [McCrickerd 2021](#mccrickerd2021spatially).
- **Physics.** The quasistatic limit of a driven domain wall ([Alessandro et al. 1990](#alessandro1990domain)) is a standard object ([Colaiori 2008](#colaiori2008exactly)). It is written as a first passage and a running maximum in [Le Doussal and Wiese 2009](#ledoussal2009driven).
- **Path spaces.** Hausdorff convergence of completed graphs is Skorokhod's $M_2$ convergence ([Skorokhod 1956](#skorokhod1956limit); [Whitt 2002](#whitt2002stochastic)).

## References

<!-- references: written by scripts/references.py; do not edit -->

- <a id="alessandro1990domain" name="alessandro1990domain"></a>Bruno Alessandro, Cinzia Beatrice, Giorgio Bertotti and Arianna Montorsi (1990). Domain-wall dynamics and Barkhausen effect in metallic ferromagnetic materials. I. Theory. *Journal of Applied Physics* 68, 2901–2907. [doi:10.1063/1.346423](https://doi.org/10.1063/1.346423)
- <a id="colaiori2008exactly" name="colaiori2008exactly"></a>Francesca Colaiori (2008). Exactly solvable model of avalanches dynamics for Barkhausen crackling noise. *Advances in Physics* 57, 287–359. [doi:10.1080/00018730802420614](https://doi.org/10.1080/00018730802420614)
- <a id="efendiev2006rate" name="efendiev2006rate"></a>Messoud Efendiev and Alexander Mielke (2006). On the rate-independent limit of systems with dry friction and small viscosity. *Journal of Convex Analysis* 13, 151–167. [doi:10.68381/jca13010](https://doi.org/10.68381/jca13010)
- <a id="ledoussal2009driven" name="ledoussal2009driven"></a>Pierre Le Doussal and Kay Jörg Wiese (2009). Driven particle in a random landscape: disorder correlator, avalanche distribution, and extreme value statistics of records. *Physical Review E* 79, 051105. [doi:10.1103/PhysRevE.79.051105](https://doi.org/10.1103/PhysRevE.79.051105)
- <a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)
- <a id="mechkov2015fast" name="mechkov2015fast"></a>Serguei Mechkov (2015). Fast-Reversion Limit of the Heston Model. SSRN preprint. [doi:10.2139/ssrn.2418631](https://doi.org/10.2139/ssrn.2418631)
- <a id="mielke2012bv" name="mielke2012bv"></a>Alexander Mielke, Riccarda Rossi and Giuseppe Savaré (2012). BV solutions and viscosity approximations of rate-independent systems. *ESAIM: Control, Optimisation and Calculus of Variations* 18, 36–80. [doi:10.1051/cocv/2010054](https://doi.org/10.1051/cocv/2010054)
- <a id="rossi2013characterization" name="rossi2013characterization"></a>Riccarda Rossi and Giuseppe Savaré (2013). A characterization of energetic and BV solutions to one-dimensional rate-independent systems. *Discrete and Continuous Dynamical Systems, Series S* 6, 167–191. [doi:10.3934/dcdss.2013.6.167](https://doi.org/10.3934/dcdss.2013.6.167)
- <a id="skorokhod1956limit" name="skorokhod1956limit"></a>A. V. Skorokhod (1956). Limit theorems for stochastic processes. *Theory of Probability and its Applications* 1, 261–290. [doi:10.1137/1101022](https://doi.org/10.1137/1101022)
- <a id="tikhonov1952systems" name="tikhonov1952systems"></a>A. N. Tikhonov (1952). Systems of differential equations containing small parameters in the derivatives. *Matematicheskii Sbornik (N.S.)* 31(73), 575–586. <https://www.mathnet.ru/eng/sm5548>
- <a id="whitt2002stochastic" name="whitt2002stochastic"></a>Ward Whitt (2002). *Stochastic-Process Limits*. Springer. [doi:10.1007/b97479](https://doi.org/10.1007/b97479)
