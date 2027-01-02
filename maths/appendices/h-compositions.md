# Compositions in the singular limit

In the singular limit, the solutions of $\varepsilon x' = f_\varepsilon(t, x)$ converge to the barrier, which can jump. This file is about functions of the solution. In the [motivating example](../4-fast-reversion.md), these are the variance $\varphi'$ and the path $w$ read along the solution, $w(\varphi(t))$. At each jump of the barrier, both make an excursion in no time. Notation is in [1-setting.md](../1-setting.md) and [3-singular-limit.md](../3-singular-limit.md), and all terms are in [notation.md](../notation.md).

## Statement

**Theorem 6.** Let $F_\varepsilon \to F$ uniformly on compact sets, where $F$ is a continuous function of the time and the level, with values in $\mathbb{R}^m$. Assume that the graphs of $\varphi_\varepsilon$ converge as in [Theorem 2](../3-singular-limit.md#statement), and that the barrier is finite. Then, as $\varepsilon \to 0$, the graphs of

$$t \mapsto F_\varepsilon(t, \varphi_\varepsilon(t))$$

converge in Attouch–Wets distance to the set of points $(t, F(t, x))$ with $(t, x)$ on the completed graph of the barrier.

*Status:* proved in Lean ([statement](#in-lean)).

So at a time at which the barrier is continuous, the limit has one value, $F(t, \overline{\varphi}(t))$. At a jump, it has all values of $F(t, \cdot)$ between the two ends of the jump. The examples:

- $F_\varepsilon(t, x) = x$ gives back Theorem 2.
- $F_\varepsilon(t, x) = w(x)$ gives the limit of $w(\varphi_\varepsilon(t))$, for every continuous $w$. At a jump, it has all values that $w$ takes over the levels of the jump.
- $F_\varepsilon = f_\varepsilon$ gives the limit of $\varepsilon \varphi_\varepsilon'$, the subject of the next section.
- $F_\varepsilon(t, x) = (x, w(x), f_\varepsilon(t, x))$ gives all three at once, so they converge jointly.

*Proof.* The graph of $t \mapsto F_\varepsilon(t, \varphi_\varepsilon(t))$ is the image of the graph of $\varphi_\varepsilon$ under $(t, x) \mapsto (t, F_\varepsilon(t, x))$. These maps converge to $(t, x) \mapsto (t, F(t, x))$ uniformly on compact sets, and up to a given time the graphs stay in a compact set, as the barrier is finite. So the images converge to the image of the completed graph. ∎

For fields that are strictly increasing in time, the limits of $w(\varphi_\varepsilon)$ and of $\varepsilon \varphi_\varepsilon'$ are in [McCrickerd 2021](#mccrickerd2021spatially), as Theorems 3.26 and 3.24. New here are the fields, those of Theorem 2, and one statement for both.

## The scaled derivative

The equation gives the *scaled derivative* directly:

$$\varepsilon \varphi_\varepsilon'(t) = f_\varepsilon(t, \varphi_\varepsilon(t)).$$

On the completed graph of the barrier, $f \ge 0$. For $t \ge \tau$, let $h(t)$ be the maximum of $f(t, \cdot)$ over its vertical segment at the time $t$. If the barrier is continuous at $t > \tau$, that segment is one point, and $h(t) = 0$.

**Corollary (the scaled derivative).** Under the assumptions of Theorem 6, as $\varepsilon \to 0$:

1. $\varepsilon \varphi_\varepsilon'(t) \to 0$ at every $t > \tau$ where the barrier is continuous, so at all but countably many times.
2. The graphs of $\varepsilon \varphi_\varepsilon'$ converge in Attouch–Wets distance to the set of points $(t, y)$ with $t \ge \tau$ and $0 \le y \le h(t)$: the axis, with a vertical segment of height $h(t)$ at each jump.
3. If the barrier is strictly increasing, then, uniformly for $x \in [\xi, X]$, for every level $X$ that it passes,

$$\varepsilon \varphi_\varepsilon'\big(\varphi_\varepsilon^{-1}(x)\big) \to f\big(\overline{\varphi}^{-1}(x), x\big).$$

*Status:* proved in Lean ([statement](#in-lean)).

<p align="center"><img alt="Above, solutions of εx′ = f(t,x) press against the barrier as ε falls. Below, their scaled derivatives tend to zero, except for a spike at each jump of the barrier" src="../../figures/scaled_derivative.svg"></p>

The field is $f(t, x) = t - \zeta(x)$, with the Brownian zero path of the figure in [3-singular-limit.md](../3-singular-limit.md#statement).

In part 2, the limit has no information inside a jump except its height. Part 3 keeps it: as a function of the level, the scaled derivative has a continuous limit, even where the barrier jumps. For fields that are strictly increasing in time, part 3 is Lemma 3.23 of [McCrickerd 2021](#mccrickerd2021spatially).

**Proof.** *Part 1.* $f_\varepsilon(t, \varphi_\varepsilon(t)) \to f(t, \overline{\varphi}(t)) = 0$, as $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ and $f_\varepsilon \to f$ uniformly on compact sets.

*Part 2.* By Theorem 6, the limit above the time $t$ is the set of values of $f(t, \cdot)$ on a segment. It is an interval, its least value is $0$, taken at the top of the segment, and its greatest is $h(t)$.

*Part 3.* The left side is $f_\varepsilon(\varphi_\varepsilon^{-1}(x), x)$, and $\varphi_\varepsilon^{-1} \to \overline{\varphi}^{-1}$ uniformly by the [corollary](../3-singular-limit.md#uniform-convergence) to Theorem 2. ∎

## The fast-reversion limit

In the [fast-reversion limit](../4-fast-reversion.md), $\zeta(x) = x - \gamma w(x)$, the limit field is $t - \zeta(x)$, and $\overline{\varphi}^{-1}$ is the running maximum of $\zeta$. So part 3 becomes the following.

**Corollary.** As $a \to \infty$, uniformly for $x$ in compact sets,

$$\frac{1}{a}\ \varphi_a'\big(\varphi_a^{-1}(x)\big) \to \max_{0 \le y \le x} \zeta(y) - \zeta(x).$$

*Status:* proved in Lean ([statement](#in-lean)).

The limit is how far $\zeta$ is below its running maximum: its *drawdown*. The barrier jumps at a time $t$ when $\zeta$ falls below its maximum $t$ and later returns to it, and $h(t)$ is the greatest drawdown in between.

**Remark (a point process).** Let $w$ be a Brownian path. Then the drawdown is a reflected Brownian motion with drift, each jump of the barrier is one of its excursions from $0$, and $t$, the running maximum, is its local time at $0$. By Itô's excursion theory ([Revuz and Yor 1999](#revuz1999continuous), Chapter XII), the points $(t, h(t))$ at the jumps form a Poisson point process. Its rate in time is constant, and the rate of the points with $h > y$ is

$$\frac{2 / \gamma^2}{e^{2 y / \gamma^2} - 1}.$$

So the time until the first spike higher than $y$ is exponential with this rate, which is the law of the maximum at the first drawdown of size $y$ ([Lehoczky 1977](#lehoczky1977formulas)). The rate tends to $\infty$ as $y \to 0$: almost surely, there are spikes in every interval of time, but only finitely many higher than $y$.

*Status:* not in Lean; it applies the classical theory.

## The same formula as for the solution space

Appendix g also uses the derivative as a function of the level: there, $\varphi'(\varphi^{-1}(x))$ determines a field for a given path. The field is the Godunov flux of this function ([g-solution-space.md](g-solution-space.md#connections)). The height $h(t)$ has the same form: it is the maximum of $f(t, \cdot)$ between two levels, the ends of the jump.

## In Lean

In [Compositions.lean](../../lean/TimeMonotoneODEs/Appendices/Compositions.lean): `singularLimit_comp` is Theorem 6, with values in any metric space whose closed balls are compact. `singularLimit_scaledDeriv_tendsto`, `singularLimit_scaledDeriv` and `singularLimit_scaledDeriv_level` are the corollary on the scaled derivative, in this order, and `SingularFamily.eq_zero_of_mem_completedGraph` says that $h(t) = 0$ where the barrier is continuous. `fastReversion_scaledDeriv` is the corollary on the fast-reversion limit. Part 1 there asks only that $\varphi_\varepsilon(t) \to \overline{\varphi}(t) < \infty$ at the time $t$, and part 3 allows a barrier that becomes infinite. `firstTime` is the inverse.

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="lehoczky1977formulas" name="lehoczky1977formulas"></a>John P. Lehoczky (1977). Formulas for stopped diffusion processes with stopping times based on the maximum. *The Annals of Probability* 5, 601–607. [doi:10.1214/aop/1176995770](https://doi.org/10.1214/aop/1176995770)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)

<a id="revuz1999continuous" name="revuz1999continuous"></a>Daniel Revuz and Marc Yor (1999). *Continuous Martingales and Brownian Motion*, third edition. Springer. [doi:10.1007/978-3-662-06400-9](https://doi.org/10.1007/978-3-662-06400-9)
