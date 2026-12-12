# Result 1: forward uniqueness

Notation and hypotheses are in [setting.md](setting.md).

## Statement

**Theorem 1.** Let $f$ be time-monotone, and assume (P) and (Z). Then any two solutions agree wherever both are defined, and every solution is non-decreasing.

*Status:* proved in Lean ([statement](#in-lean); [axioms, as checked in CI](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml)).

<p align="center"><img alt="One field with four marked levels" src="../figures/uniqueness.svg"></p>

One field, with four marked levels. At a step, at an oscillation and at a spike of $\zeta$, (Z) holds: the solution waits on the barrier or passes, and it is unique. At the cusp, $\zeta(4)$ exceeds its essential upper limit, so (Z) fails, and a second solution leaves the bounds.

A solution exists by Peano's theorem, and so a unique maximal solution exists ([Hartman 2002](#hartman2002ordinary)). Under (B) it stays below the barrier, so it is global. *Status:* not yet in Lean; it waits for Peano's theorem in Mathlib ([PR #42148](https://github.com/leanprover-community/mathlib4/pull/42148)).

The field can vanish along the solution: at every time when the solution stands still, $f = 0$ there. Classical criteria (Lipschitz, Osgood, Kamke) control $f$ near the solution in $x$. Here $f$ has no regularity in $x$. The hypotheses read only where $f$ vanishes.

## (Z) is sharp

**Theorem 1′.** If (Z) fails at a level $x$, then some time-monotone field with the same zero path has two different solutions from a start below $x$ at which (P) holds. One of them leaves the bounds.

*Status:* proved in Lean ([statement](#in-lean); [axioms, as checked in CI](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml)).

So a condition on $\zeta$ alone that gives uniqueness for every field with that zero path, from every start with (P), implies (Z) at every level. (Z) is not necessary for a given field, and each other hypothesis is needed too: see [examples.md](examples.md).

## The start

**Proposition 1.** If a solution reaches $\xi$ from below at time $\tau$, that is $x_0 < \varphi(\tau) = \xi$ for a solution $\varphi$ from an earlier start $(t_0, x_0)$, then (P) holds at $(\tau, \xi)$.

*Status:* proved in Lean ([statement](#in-lean)).

So Theorem 1 applies at every start reached from below at which (Z) holds. A condition weaker than (P) adds only starts that are not reached; positivity just below $\xi$ excludes some that are ([examples.md](examples.md#needed-and-sharp)). The converse fails: $f = t - x$ satisfies (P) at $(0, 0)$, but its solution arrives from above, because whether a start is reached depends on $f$ before $\tau$ ([open-questions.md](open-questions.md#which-starts-are-reached)).

*Proof.* Let $y \in (x_0, \xi)$ with $f(\tau, y) \le 0$, and let $u$ be the first time with $\varphi(u) = y$. The solution arrives from below, so $\varphi'(u) \ge 0$; by (N), $0 \le f(u, y) \le f(\tau, y) \le 0$. So $y$ is a critical value of $\varphi$, and these form a null set (Sard's theorem in one dimension, as in Step 4 below). So $f(\tau, \cdot) > 0$ at almost every level of $(x_0, \xi)$. ∎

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

**Step 3 (lower bound, from (P)).** Suppose $\varphi(t_1) < \xi$. By (P), pick a level $y \in (\varphi(t_1), \xi)$ with $f(\tau, y) > 0$, and let $u$ be the first time with $\varphi(u) = y$. Then $\varphi > y$ before $u$, so $\varphi'(u) \le 0$. But $\varphi'(u) = f(u, y) \ge f(\tau, y) > 0$. This is a contradiction.

**Step 4 (upper bound, from (Z)).** Suppose that $\varphi(t_1) > y$ for a level $y \ge \xi$ with $f(t_1, y) \le 0$. Then $\zeta(y) \ge t_1$. Let $m < t_1$ be the first time with $\varphi(m) = \tfrac12 (y + \varphi(t_1))$, so $\varphi(m) > y$. Take a level $z$ with $|z - y| < \min(\delta, \varphi(m) - y)$ and $f(m, z) \le 0$:

- if $z < \xi$, then $f(\tau, z) \le f(m, z) \le 0$ by (N); by (P), these levels form a null set;
- if $z = \xi$, then $\varphi'(\tau) = f(\tau, \xi) \le f(m, \xi) \le 0 \le f(\tau, \xi)$, so $\varphi'(\tau) = 0$;
- if $z > \xi$, let $u \le m$ be the first time with $\varphi(u) = z$. The solution arrives from below, so $\varphi'(u) \ge 0$, while $\varphi'(u) = f(u, z) \le f(m, z) \le 0$. So $\varphi'(u) = 0$.

In the other two cases $z$ is a *critical value* of $\varphi$: a value $\varphi(u)$ with $\varphi'(u) = 0$. The critical values of a $C^1$ function form a null set (Sard's theorem in one dimension). So $f(m, \cdot) > 0$, that is $\zeta < m$, almost everywhere near $y$, and

$$\mathrm{ess\ lim\ sup}_{x \to y} \zeta(x) \le m < t_1 \le \zeta(y).$$

This contradicts (Z).

**Conclusion.** By Steps 3 and 4, every solution stays within the bounds. By Step 2, any two solutions agree. By Step 1, the solution is non-decreasing. ∎

## Where (Z) comes from

(Z) came in three steps. In [McCrickerd 2021](#mccrickerd2021spatially), the zero path is continuous. The author weakened this: at each level, $\zeta$ must be continuous from the left or from the right. Claude (Anthropic) helped to weaken it further, to (Z). By Theorem 1′, no weaker condition on $\zeta$ alone gives uniqueness.

## Prior work

See [literature.md](literature.md).

## In Lean

The statements as Lean proves them, copied from [lean/](../lean/); the definitions are at the end of [setting.md](setting.md#in-lean).

```lean
theorem uniqueness (hf : TimeMonotone f) (hP : PositiveBelowStart f τ ξ) (hZ : ConditionZ f τ ξ)
    (h₁ : IsSolution f τ ξ T₁ φ₁) (h₂ : IsSolution f τ ξ T₂ φ₂) :
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂))

theorem monotoneOn_solution (hf : TimeMonotone f) (hP : PositiveBelowStart f τ ξ)
    (hZ : ConditionZ f τ ξ) (hφ : IsSolution f τ ξ T φ) : MonotoneOn φ (Ico τ T)

theorem positiveBelowStart_of_reaches (hf : TimeMonotone f) {t₀ x₀ : ℝ}
    (hφ : IsSolution f t₀ x₀ T φ) (hτ : τ ∈ Ioo t₀ T) (hx₀ : x₀ < φ τ) :
    PositiveBelowStart f τ (φ τ)

theorem sharpness (hf : TimeMonotone f) {x : ℝ} (hx : zeroPath f x ≠ essLimsup (zeroPath f) x) :
    ∃ (g : ℝ → ℝ → ℝ) (τ ξ : ℝ), ξ < x ∧ TimeMonotone g ∧ PositiveBelowStart g τ ξ ∧
      zeroPath g = zeroPath f ∧ ∃ (T : ℝ) (φ₁ φ₂ : ℝ → ℝ), IsSolution g τ ξ T φ₁ ∧
        IsSolution g τ ξ T φ₂ ∧ ¬ WithinBounds g τ ξ T φ₁ ∧ ¬ EqOn φ₁ φ₂ (Ico τ T)
```

## References

<!-- references: written by scripts/references.py; do not edit -->

<a id="hartman2002ordinary" name="hartman2002ordinary"></a>Philip Hartman (2002). *Ordinary Differential Equations*, second edition. SIAM. [doi:10.1137/1.9780898719222](https://doi.org/10.1137/1.9780898719222)

<a id="mccrickerd2021spatially" name="mccrickerd2021spatially"></a>Ryan McCrickerd (2021). On spatially irregular ordinary differential equations and a pathwise volatility modelling framework. PhD thesis, Imperial College London. [doi:10.25560/92202](https://doi.org/10.25560/92202)
