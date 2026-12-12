# Setting

All results are about the scalar initial value problem

$$x' = f(t, x), \qquad x(\tau) = \xi,$$

where $f : \mathbb{R}^2 \to \mathbb{R}$ is continuous. The field need not be Lipschitz, or even differentiable, in $x$.

## Time-monotone fields

**(N)** Each $f(\cdot, x)$ is non-decreasing.

The field is *time-monotone* if it is continuous and satisfies (N). The results put no separate condition on the start: (P) gives $f(\tau, \xi) \ge 0$ by continuity, and so does any solution that does not fall below $\xi$.

## Solutions

A *solution* over $[\tau, T)$, with $T \in (\tau, \infty]$, is a $C^1$ function $\varphi$ with $\varphi(\tau) = \xi$ and $\varphi'(t) = f(t, \varphi(t))$ for all $t$; at $\tau$ the derivative is one-sided.

## The zero path and the barrier

The *zero path* is the last time at which the level $x$ is not positive:

$$\zeta(x) := \sup\lbrace t : f(t, x) \le 0 \rbrace \in [-\infty, \infty].$$

Under (N) and continuity, $f(t, x) > 0$ exactly when $t > \zeta(x)$. So $\lbrace f \le 0 \rbrace$ is the *hypograph* of $\zeta$, the set where $t \le \zeta(x)$.

The *barrier* is the first level at or above the start at which the field is not positive:

$$\overline{\varphi}(t) := \inf\lbrace x \ge \xi : f(t, x) \le 0 \rbrace \in [\xi, \infty].$$

Two facts follow from continuity. They are used throughout:

$$f(t, x) > 0 \ \text{ for } \xi \le x < \overline{\varphi}(t), \qquad f(t, \overline{\varphi}(t)) = 0 \ \text{ when } \overline{\varphi}(t) < \infty.$$

By (N), the barrier is non-decreasing. A solution *stays within the bounds* if $\xi \le \varphi \le \overline{\varphi}$ on its domain.

## Hypotheses

Each hypothesis below is a condition on where $f$ vanishes.

**(P)** For some $\delta > 0$, $f(\tau, \cdot) > 0$ at almost every level in $[\xi - \delta, \xi)$.

As $f(\tau, \cdot)$ is continuous, (P) says that $f(\tau, \cdot) \ge 0$ just below $\xi$, with zeros only on a null set. Every start that a solution reaches from below satisfies (P) ([Proposition 1](uniqueness.md#the-start)). Under (P), $\zeta < \tau$ at almost every level just below $\xi$, so (Z) at the level $\xi$ reads only the levels above it.

**(Z)** At every level $x \ge \xi$ with $\zeta(x) > \tau$,

$$\zeta(x) = \mathrm{ess\ lim\ sup}_{y \to x} \zeta(y).$$

The essential upper limit ignores null sets of levels. Since $\zeta$ is upper semicontinuous, "$\ge$" always holds. So (Z) says: for every time $s < \zeta(x)$, the levels $y$ near $x$ with $f(s, y) \le 0$ have positive measure.

**(B)** The barrier is finite: $\overline{\varphi}(t) < \infty$ for every $t \ge \tau$. Only global existence and the singular limit use (B).

(P) holds when $f(\tau, \xi) > 0$. (Z) holds at every level where $\zeta$ is continuous from one side. For example, if each $f(\cdot, x)$ is strictly increasing, then $\zeta$ is continuous. More examples, and what fails without each hypothesis: [examples.md](examples.md).

## In Lean

Each definition as Lean states it, in the order above, copied from [lean/](../lean/) (CI checks the copy). Lean proves the theorems from these definitions, so they are what a reader must check against the text. Where the two differ in form, a note says why they agree.

```lean
structure TimeMonotone : Prop where
  continuous : Continuous (Function.uncurry f)
  monotone : Monotone f

structure IsSolution (T : ℝ) (φ : ℝ → ℝ) : Prop where
  init : φ τ = ξ
  deriv : ∀ t ∈ Ico τ T, HasDerivWithinAt φ (f t (φ t)) (Ico τ T) t

noncomputable def zeroPath (x : ℝ) : EReal :=
  sSup ((fun t : ℝ ↦ (t : EReal)) '' {t | f t x ≤ 0})

def zeroLevels (t : ℝ) : Set ℝ := {x | ξ ≤ x ∧ f t x ≤ 0}

noncomputable def barrier (t : ℝ) : ℝ := sInf (zeroLevels f ξ t)

def BelowZeroLevels (t x : ℝ) : Prop := ∀ y ∈ zeroLevels f ξ t, x ≤ y

def WithinBounds (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico τ T, ξ ≤ φ t ∧ BelowZeroLevels f ξ t (φ t)

def PositiveBelowStart : Prop := ∀ᶠ x in 𝓝[<] ξ ⊓ ae volume, 0 < f τ x

noncomputable def essLimsup (ζ : ℝ → EReal) (x : ℝ) : EReal :=
  limsup ζ (𝓝[≠] x ⊓ ae volume)

def ConditionZ (f : ℝ → ℝ → ℝ) (τ ξ : ℝ) : Prop :=
  ∀ x, ξ ≤ x → (τ : EReal) < zeroPath f x → zeroPath f x = essLimsup (zeroPath f) x

def FiniteBarrier : Prop := ∀ t ≥ τ, (zeroLevels f ξ t).Nonempty
```

In Lean, $T$ is finite; a solution over $[\tau, \infty)$ is one over every $[\tau, T)$. Lean asks only for the derivative. It is continuous, as $f$ and $\varphi$ are, so $\varphi$ is $C^1$.

`Monotone f` uses the pointwise order on functions: $s \le t$ gives $f(s, x) \le f(t, x)$ at every level $x$, which is (N). `PositiveBelowStart` reads "for almost every $x < \xi$ close enough to $\xi$, $f(\tau, x) > 0$", which is (P) (`positiveBelowStart_iff`); `essLimsup` uses the same filter, with `ae volume`.

In Lean the barrier is a real number, and $\inf \emptyset$ is $0$, not $\infty$. So `WithinBounds` reads $\varphi \le \overline{\varphi}$ as "$\varphi$ lies at or below every zero level", which is right also where $\overline{\varphi} = \infty$.
