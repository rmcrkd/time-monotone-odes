# Result 1: forward uniqueness

Notation, and the hypothesis (Z), are in [1-setting.md](1-setting.md).

## Statement

**Theorem 1.** Let $f$ be time-monotone with (Z). Then solutions are unique from every start where $f > 0$: any two agree wherever both are defined. The same holds at every start where a solution arrives from below.

*Status:* proved in Lean ([statement](#in-lean); [axioms, as checked in CI](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml)).

<p align="center"><img alt="One field with four marked levels" src="../figures/uniqueness.svg"></p>

One field, with four marked levels. At a step, at an oscillation and at a spike of $\zeta$, (Z) holds: the solution stays on the barrier for some time or passes, and it is unique. At the cusp, $\zeta(4)$ exceeds its essential upper limit, so (Z) fails, and a second solution leaves the bounds.

**Points where $f > 0$ are the rule.** A solution that rises from the level $x_0$ to the level $\xi$ passes almost every level between them, and so a dense set of levels, at a point where $f > 0$ (Step 5 below). So if a solution rises from $-\infty$ to $\infty$, it has such a point at almost every level, and it is unique from each of them on. In time they can be rare: a solution may stay at one level for as long as the field vanishes there. *Status:* proved in Lean ([statement](#in-lean)).

**The field can vanish along the solution**: at every time when the solution stands still, $f = 0$ there. Classical criteria (Lipschitz, Osgood, Kamke) control $f$ near the solution in $x$. Here $f$ has no regularity in $x$, and (Z) reads only where $f$ vanishes.

**Existence.** From every start with $f(\tau, \xi) \ge 0$ there is a maximal solution within the bounds, the smallest one; it may blow up, but not before the barrier is infinite. Under Theorem 1 it is the only maximal solution. *Status:* proved in Lean ([statement](#in-lean)), with a proof of Peano's theorem for scalar equations, which Mathlib does not have yet.

**From one start.** (Z) is about every level. From one start, a weaker condition is enough, and (C), the hypothesis of Result 2, gives it too: [i-conditions.md](appendices/i-conditions.md).

Points on the zero path where a solution arrives: [e-arrival-test.md](appendices/e-arrival-test.md). All other starts: [c-other-starts.md](appendices/c-other-starts.md).

## Idea of the proof

A solution can only fail to be unique by leaving the bounds $\xi \le \varphi \le \overline{\varphi}$: within them, a comparison argument gives uniqueness with no further hypothesis. From a start where $f > 0$, no solution leaves downward, as $f$ stays positive on the level $\xi$. (Z) stops a solution from leaving upward: to rise through a level where $f$ is not positive, a solution must stand still there, and it can stand still at only a null set of levels. A solution that arrives from below has passed a point where $f > 0$, and it is unique from there on.

## Proof

Steps 1 to 4 are for a start where $f(\tau, \xi) > 0$.

**Step 1 (within the bounds, solutions are non-decreasing).** Within the bounds, $\varphi'(t) = f(t, \varphi(t))$ is positive below the barrier and zero on it.

**Step 2 (uniqueness within the bounds).** Let $\varphi$ and $\psi$ be solutions within the bounds over $[\tau, T)$. For $\eta > 0$ compare $\varphi$ with the time-advanced copy

$$\hat\psi(t) := \psi\big(t + \eta(1 + t - \tau)\big).$$

At $\tau$, $\hat\psi(\tau) \ge \xi = \varphi(\tau)$, because $\psi \ge \xi$. If $\varphi \le \hat\psi$ fails later, let $r$ be the last time up to which it holds. Then $\varphi(r) = \hat\psi(r)$; write $y$ for this level, and $\hat r := r + \eta(1 + r - \tau) > r$. There are two cases.

- If $f(\hat r, y) > 0$, the copy is strictly faster: by (N), $\hat\psi'(r) = (1 + \eta) f(\hat r, y) > f(\hat r, y) \ge f(r, y) = \varphi'(r)$. So $\varphi < \hat\psi$ just after $r$.
- If $f(\hat r, y) \le 0$, then by (N), $f(\cdot, y) \le 0$ up to $\hat r$, so $\overline{\varphi} \le y$ there. So $\varphi \le y = \hat\psi(r) \le \hat\psi$ on $[r, \hat r]$, because $\hat\psi$ is non-decreasing (Step 1).

In both cases $\varphi \le \hat\psi$ just after $r$. This is a contradiction, so $\varphi \le \hat\psi$. Let $\eta \to 0$: then $\varphi \le \psi$. By symmetry, $\varphi = \psi$.

**Step 3 (lower bound).** Suppose $\varphi(t_1) < \xi$, and let $r < t_1$ be the last time before $t_1$ with $\varphi(r) = \xi$. By (N), $\varphi'(r) = f(r, \xi) \ge f(\tau, \xi) > 0$. So $\varphi > \xi$ just after $r$. This is a contradiction.

**Step 4 (upper bound, from (Z)).** Suppose that $\varphi(t_1) > y$ for a level $y \ge \xi$ with $f(t_1, y) \le 0$, so $\zeta(y) \ge t_1$. As $f(t_1, \xi) > 0$, $y > \xi$. Let $m < t_1$ be the first time with $\varphi(m) = \tfrac12 (y + \varphi(t_1))$, so $\varphi(m) > y$. Take a level $z \in (\xi, \varphi(m))$ with $f(m, z) \le 0$, and let $u \le m$ be the first time with $\varphi(u) = z$. The solution comes to $z$ from below, so $\varphi'(u) \ge 0$, while $\varphi'(u) = f(u, z) \le f(m, z) \le 0$. So $\varphi'(u) = 0$, and $z$ is a *critical value* of $\varphi$: a value $\varphi(u)$ with $\varphi'(u) = 0$. The critical values of a $\mathrm{C}^1$ function form a null set (Sard's theorem in one dimension). So $f(m, \cdot) > 0$, that is $\zeta < m$, at almost every level of $(\xi, \varphi(m))$, and

$$\mathrm{ess\ lim\ sup}_{x \to y} \zeta(x) \le m < t_1 \le \zeta(y),$$

which contradicts (Z). So every solution stays within the bounds. By Step 2, any two agree.

**Step 5 (starts where a solution arrives).** Let $\varphi$ arrive at $(\tau, \xi)$ from below, from the level $x_0 < \xi$. For $z \in (x_0, \xi)$, let $u$ be the first time with $\varphi(u) = z$; then $f(u, z) = \varphi'(u) \ge 0$. If $f(u, z) = 0$, then $z$ is a critical value of $\varphi$. So at almost every such level $f(u, z) > 0$. Take one. Every solution from $(\tau, \xi)$ continues $\varphi$, and so gives a solution from $(u, z)$, where $f > 0$. By Steps 1 to 4 these agree. ∎

## Solutions that stay at or above the start

Only Step 3 reads the field below the start. Without it, the proof gives:

**Remark (starts where the field is zero).** Let $f$ be time-monotone with (Z) at every level above $\xi$, and let $f(t, \xi) > 0$ for $t > \tau$. Then any two solutions from $(\tau, \xi)$ with $\varphi \ge \xi$ agree wherever both are defined. Exactly one maximal solution has $\varphi \ge \xi$. *Status:* proved in Lean ([statement](#in-lean)).

This allows a start on the zero path, and $f$ need not be defined below $\xi$. If $f$ is strictly increasing in time, the hypotheses hold at every start from which such a solution exists. The remark does not exclude a solution that falls below $\xi$: see the [motivating example](4-fast-reversion.md#a-start-with-zero-variance).

**Remark (solutions are non-decreasing).** Let $f$ be time-monotone. Every solution that stays at or above its start is non-decreasing. So every solution is, from a start where $f > 0$ or where a solution arrives from below. This does not need (Z): the example with a [cusp](appendices/d-examples.md) has two solutions from a start where $f > 0$, and both are non-decreasing. *Status:* proved in Lean ([statement](#in-lean)).

*Proof.* Let $z := \varphi(t) \ge \xi$. If $z > \xi$, let $u \le t$ be the first time with $\varphi(u) = z$. The solution comes to $z$ from below, so $f(u, z) = \varphi'(u) \ge 0$, and by (N), $\varphi'(t) = f(t, z) \ge 0$. If $z = \xi$, the same holds with $u = \tau$, as $\varphi \ge \xi$ gives $\varphi'(\tau) \ge 0$. From a start where $f > 0$, every solution stays at or above $\xi$ (Step 3); where a solution arrives, every solution continues one from such a start (Step 5). ∎

## (Z) is sharp

**Theorem 1′.** Let $\zeta$ be the zero path of a time-monotone field. If (Z) fails at a level $x$, then some time-monotone field with zero path $\zeta$ has two different solutions from a start below $x$ where it is positive.

*Status:* proved in Lean ([statement](#in-lean); [axioms, as checked in CI](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml)).

So (Z) is exactly the condition on $\zeta$ for uniqueness from every start where $f > 0$ ([Proposition 2](appendices/b-ess-lim-sup.md#what-z-gives)). It is not necessary for a given field: see [d-examples.md](appendices/d-examples.md).

*Proof.* Let $H := \lbrace (t, y) : t \le \zeta(y) \rbrace$, which is closed; with each point it contains every earlier point at the same level. So $D(t, y) := \min(1, \mathrm{dist}((t, y), H))$ is continuous and non-decreasing in time, and it vanishes exactly on $H$.

Take $s_0$ with $\mathrm{ess\ lim\ sup}_{y \to x} \zeta(y) < s_0 < \zeta(x)$. Then $\zeta < s_0$ at almost every level of some interval $I$ around $x$. The set $B := \lbrace \zeta \ge s_0 \rbrace$ is closed, contains $x$, and is null in $I$. Take a continuous $h \ge 0$ that vanishes exactly on $B$, with $1/h$ integrable on $I$ (Lean builds one, `profile`). Let

$$g(t, y) := \max\big(D(t, y),\ \min(1, (t - s_0)^+)\  h(y)\big).$$

It is time-monotone, and it vanishes exactly on $H$: at a point of $H$ with $t > s_0$, $\zeta(y) > s_0$, so $h(y) = 0$. So its zero path is $\zeta$. Start at a time $\tau \in (s_0, \zeta(x))$, at a level $\xi \in I$ below $x$ with $\zeta(\xi) < s_0$, so $g(\tau, \xi) > 0$. With $G(y) := \int_\xi^y dz/h(z)$, the path $u(t) := G^{-1}\big(\int_\tau^t \min(1, r - s_0)\  dr\big)$ solves $u' = \min(1, t - s_0)\  h(u)$, as for autonomous equations ([Fjordholm 2018](#fjordholm2018sharp)). If $\xi$ is close enough to $x$, it passes $x$ before the time $\zeta(x)$. As $g \ge \min(1, t - s_0)\  h$, the largest solution of $x' = g$ from $(\tau, \xi)$ stays at or above $u$ ([Hartman 2002](#hartman2002ordinary), Chapter III, Theorem 4.1), and passes $x$ too. The smallest one stays within the bounds, so at or below $x$ until $\zeta(x)$. ∎

## Where (Z) comes from

(Z) came in three steps. In [McCrickerd 2021](#mccrickerd2021spatially), the zero path is continuous. The author weakened this: at each level, $\zeta$ must be continuous from the left or from the right. Claude (Anthropic) helped to weaken it further, to (Z). By Theorem 1′, no weaker condition on $\zeta$ alone gives uniqueness.

## Prior work

See [literature.md](literature.md).

## In Lean

- [Uniqueness.lean](../lean/TimeMonotoneODEs/Uniqueness.lean): `uniqueness_of_pos` and `uniqueness_of_arrives` are the two parts of Theorem 1, `uniqueness_of_ge` is the first remark, and `IsSolution.monotoneOn_of_ge`, `IsSolution.monotoneOn_of_pos` and `IsSolution.monotoneOn_of_arrives`, in [Monotone.lean](../lean/TimeMonotoneODEs/Appendices/Monotone.lean), are the second. `IsSolution.ae_exists_pos`, in [WithinBounds.lean](../lean/TimeMonotoneODEs/Uniqueness/WithinBounds.lean), says that a solution that rises passes almost every level at a point where $f > 0$. The proofs follow the steps above.
- [Sharpness.lean](../lean/TimeMonotoneODEs/Appendices/Sharpness.lean): `sharpness` is Theorem 1′.
- [MaximalSolution.lean](../lean/TimeMonotoneODEs/Appendices/MaximalSolution.lean): `exists_isMaximalSolution` (a maximal solution exists), `IsMaximalSolution.eqOn` (it is the only one), `existsUnique_isMaximalSolution_of_ge` (the last sentence of the first remark) and `exists_isSolution_forall` (if the barrier is finite, a global solution exists). [Existence.lean](../lean/TimeMonotoneODEs/Appendices/Existence.lean): `exists_isSolution` (Peano's theorem).

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="fjordholm2018sharp" name="fjordholm2018sharp"></a>Ulrik Skre Fjordholm (2018). Sharp uniqueness conditions for one-dimensional, autonomous ordinary differential equations. *Comptes Rendus Mathématique* 356, 916–921. [doi:10.1016/j.crma.2018.07.008](https://doi.org/10.1016/j.crma.2018.07.008)

<a id="hartman2002ordinary" name="hartman2002ordinary"></a>Philip Hartman (2002). *Ordinary Differential Equations*, second edition. SIAM. [doi:10.1137/1.9780898719222](https://doi.org/10.1137/1.9780898719222)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)
