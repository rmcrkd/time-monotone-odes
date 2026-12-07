# Result 1: forward uniqueness

Notation and hypotheses are in [setting.md](setting.md).

## Statement

**Theorem 1.** Let $f$ be in the class, and assume (P) and (Z). Then any two solutions agree wherever both are defined, and every solution is non-decreasing.

*Status:* proved in Lean, as `TimeMonotoneODEs.uniqueness` and `TimeMonotoneODEs.monotoneOn_solution`.

<p align="center"><img alt="One field with four marked levels" src="../figures/uniqueness.svg"></p>

One field, with four marked levels. At a step, at an oscillation and at a spike of $\zeta$, (Z) holds: the solution waits on the barrier or passes, and it is unique. At the cusp, $\zeta(4)$ exceeds its essential upper limit, so (Z) fails, and a second solution leaves the bounds.

A solution exists by Peano's theorem, and so a unique maximal solution exists ([Hartman 2002](#hartman2002ordinary)). Under (B) it stays below the barrier, so it is global. *Status:* not yet in Lean; it waits for Peano's theorem in Mathlib ([PR #42148](https://github.com/leanprover-community/mathlib4/pull/42148)).

The field can vanish along the solution: at every time when the solution stands still, $f = 0$ there. Classical criteria (Lipschitz, Osgood, Kamke) control $f$ near the solution in $x$. Here $f$ has no regularity in $x$. The hypotheses read only the zero set of $f$.

## Why each hypothesis is needed

- Without (Z): $f(t, x) = |x - 1|^{1/2}$ satisfies (P) from $(0, 0)$. The level $1$ is flat for all time. A solution reaches it at $t = 2$, then may stay there for any length of time before it leaves.
- Without (P): for $f(t, x) = \sqrt{x \vee 0}$ from $(0, 0)$, the classical $x' = \sqrt{x}$, the solutions $0$ and $t^2/4$ both exist.
- Without (N): $f(t, x) = 1 + \sqrt{|x - t|}$ is positive everywhere. With $y = x - t$ the equation becomes $y' = \sqrt{|y|}$, which has many solutions.

(Z) is sharp as a condition on $\zeta$. If (Z) fails at a level $x$, then some field in the class with the same zero path has two different solutions from a start below $x$ at which (P) holds. One of them leaves the bounds. *Status:* proved in Lean, as `TimeMonotoneODEs.sharpness`.

(Z) is not necessary for a given field. For example, $f(t, x) = |x - 1|$ fails (Z), but it is Lipschitz, so its solutions are unique. (Z) is the weakest condition that reads $\zeta$ alone.

## Idea of the proof

A solution can only fail to be unique by leaving the bounds $\xi \le \varphi \le \overline{\varphi}$. Within the bounds, a comparison argument gives uniqueness with no further hypothesis. (P) stops a solution from leaving downward. (Z) stops it from leaving upward: to rise through a level where $f$ is not positive, a solution must stand still there, and it can stand still at only a null set of levels.

## Proof

**Step 1 (within the bounds, solutions are non-decreasing).** Within the bounds, $\varphi'(t) = f(t, \varphi(t))$ is positive below the barrier and zero on it.

**Step 2 (uniqueness within the bounds).** Let $\varphi$ and $\psi$ be solutions within the bounds over $[\tau, T)$. For $\eta > 0$ compare $\varphi$ with the time-advanced copy

$$\hat\psi(t) := \psi\big(t + \eta(1 + t - \tau)\big).$$

At $\tau$, $\hat\psi(\tau) \ge \xi = \varphi(\tau)$, because $\psi \ge \xi$. Suppose that $\varphi > \hat\psi$ at some time. Let $r$ be the first time after which this occurs, and write $x_r := \varphi(r) = \hat\psi(r)$ and $\hat r := r + \eta(1 + r - \tau) > r$.

- If $f(r, x_r) > 0$, then by (N) $\hat\psi'(r) = (1 + \eta) f(\hat r, x_r) > f(r, x_r) = \varphi'(r)$. So $\hat\psi > \varphi$ just after $r$. This is a contradiction.
- If $f(r, x_r) = 0$, then also $f(\hat r, x_r) = 0$; otherwise $\hat\psi'(r) > 0 = \varphi'(r)$, and the same contradiction follows. By (N), $f(\cdot, x_r) = 0$ on $[r, \hat r]$. So $\overline{\varphi} \le x_r$ there, and $\varphi \le x_r \le \hat\psi$ on $[r, \hat r]$, because $\hat\psi$ is non-decreasing (Step 1). This is a contradiction.

So $\varphi \le \hat\psi$. Let $\eta \to 0$: then $\varphi \le \psi$. By symmetry, $\varphi = \psi$. The upper bound is used in the second case only.

**Step 3 (lower bound, from (P)).** Suppose $\varphi(t_1) < \xi$. Pick a level $y$ with $\max(\varphi(t_1), \xi - \delta) < y < \xi$, and let $u$ be the first time with $\varphi(u) = y$. Then $\varphi > y$ before $u$, so $\varphi'(u) \le 0$. But $\varphi'(u) = f(u, y) \ge f(\tau, y) > 0$. This is a contradiction.

**Step 4 (upper bound, from (Z)).** Suppose that $\varphi(t_1) > y$ for a level $y \ge \xi$ with $f(t_1, y) \le 0$. Then $\zeta(y) \ge t_1$. Let $m < t_1$ be the first time with $\varphi(m) = \tfrac12 (y + \varphi(t_1))$, so $\varphi(m) > y$. Take a level $z$ with $|z - y| < \min(\delta, \varphi(m) - y)$ and $f(m, z) \le 0$:

- $z < \xi$ is impossible, by (P) and (N);
- if $z = \xi$, then $\varphi'(\tau) = f(\tau, \xi) \le f(m, \xi) \le 0 \le f(\tau, \xi)$, so $\varphi'(\tau) = 0$;
- if $z > \xi$, let $u \le m$ be the first time with $\varphi(u) = z$. The solution arrives from below, so $\varphi'(u) \ge 0$, while $\varphi'(u) = f(u, z) \le f(m, z) \le 0$. So $\varphi'(u) = 0$.

In each case $z$ is a *critical value* of $\varphi$: a value $\varphi(u)$ with $\varphi'(u) = 0$. The critical values of a $C^1$ function form a null set (Sard's theorem in one dimension). So $f(m, \cdot) > 0$, that is $\zeta < m$, almost everywhere near $y$, and

$$\mathrm{ess\ lim\ sup}_{x \to y} \zeta(x) \le m < t_1 \le \zeta(y).$$

This contradicts (Z).

**Conclusion.** By Steps 3 and 4, every solution stays within the bounds. By Step 2, any two solutions agree. By Step 1, the solution is non-decreasing. ∎

## Prior work

- For separable fields $f(t, x) = F(x) + G(t)$: uniqueness when $G$ is strictly increasing ([Caballero et al. 2013](#caballero2013lamperti)), and among solutions with no "spontaneous generation" ([Caballero et al. 2017](#caballero2017affine)). For continuous fields, such solutions are exactly those within the bounds. Step 2 is their comparison argument, extended to fields that need not be separable.
- For fields strictly increasing in time ([McCrickerd 2021](#mccrickerd2021spatially)). There $\zeta$ is continuous, so (Z) holds at every level.
- Wend's time-change proof ([Wend 1969](#wend1969existence)) also gives Step 2, if its use of absolute continuity is replaced by Lebesgue's inequality for monotone functions.
- For autonomous fields, the classical criterion asks how fast $f$ vanishes: $\int dx / f$ must diverge into the zero set ([Fjordholm 2018](#fjordholm2018sharp)). (Z) asks only where $f$ vanishes.
- Separable fields of this kind are the time-change equations of continuous-state branching processes with immigration ([Caballero et al. 2013](#caballero2013lamperti)) and rate-independent systems under a non-decreasing loading ([Mielke et al. 2012](#mielke2012bv)).

## References

<!-- references: written by scripts/references.py; do not edit -->

- <a id="caballero2013lamperti" name="caballero2013lamperti"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2013). A Lamperti-type representation of continuous-state branching processes with immigration. *The Annals of Probability* 41, 1585–1627. [doi:10.1214/12-aop766](https://doi.org/10.1214/12-aop766)
- <a id="caballero2017affine" name="caballero2017affine"></a>M. Emilia Caballero, José Luis Pérez Garmendia and Gerónimo Uribe Bravo (2017). Affine processes on $\mathbb{R}_+^m \times \mathbb{R}^n$ and multiparameter time changes. *Annales de l'Institut Henri Poincaré, Probabilités et Statistiques* 53, 1280–1304. [doi:10.1214/16-AIHP755](https://doi.org/10.1214/16-AIHP755)
- <a id="fjordholm2018sharp" name="fjordholm2018sharp"></a>Ulrik Skre Fjordholm (2018). Sharp uniqueness conditions for one-dimensional, autonomous ordinary differential equations. *Comptes Rendus Mathématique* 356, 916–921. [doi:10.1016/j.crma.2018.07.008](https://doi.org/10.1016/j.crma.2018.07.008)
- <a id="hartman2002ordinary" name="hartman2002ordinary"></a>Philip Hartman (2002). *Ordinary Differential Equations*, second edition. SIAM. [doi:10.1137/1.9780898719222](https://doi.org/10.1137/1.9780898719222)
- <a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)
- <a id="mielke2012bv" name="mielke2012bv"></a>Alexander Mielke, Riccarda Rossi and Giuseppe Savaré (2012). BV solutions and viscosity approximations of rate-independent systems. *ESAIM: Control, Optimisation and Calculus of Variations* 18, 36–80. [doi:10.1051/cocv/2010054](https://doi.org/10.1051/cocv/2010054)
- <a id="wend1969existence" name="wend1969existence"></a>D. V. V. Wend (1969). Existence and uniqueness of solutions of ordinary differential equations. *Proceedings of the American Mathematical Society* 23, 27–33. [doi:10.1090/S0002-9939-1969-0245879-4](https://doi.org/10.1090/S0002-9939-1969-0245879-4)
