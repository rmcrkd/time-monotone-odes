# Setting

All results are about the scalar initial value problem

$$x' = f(t, x), \qquad x(\tau) = \xi,$$

where $f : \mathbb{R}^2 \to \mathbb{R}$ is continuous. The field need not be Lipschitz, or even differentiable, in $x$.

Each definition is followed by its Lean form, copied from [lean/TimeMonotoneODEs/](../lean/TimeMonotoneODEs/) (CI checks the copy). Lean proves the theorems from these definitions, so they are what a reader must check against the text. Where the two differ in form, a note says why they agree.

## The class

**(N)** Each $f(\cdot, x)$ is non-decreasing.

The field and the start are *in the class* if $f$ is continuous, satisfies (N), and $f(\tau, \xi) \ge 0$.

```lean
def NondecreasingInTime : Prop := ∀ x, Monotone fun t => f t x

structure InClass : Prop where
  continuous : Continuous (Function.uncurry f)
  mono : NondecreasingInTime f
  nonneg_start : 0 ≤ f τ ξ
```

## Solutions

A *solution* over $[\tau, T)$, with $T \in (\tau, \infty]$, is a $C^1$ function $\varphi$ with $\varphi(\tau) = \xi$ and $\varphi'(t) = f(t, \varphi(t))$ for all $t$; at $\tau$ the derivative is one-sided.

```lean
structure IsSolution (T : ℝ) (φ : ℝ → ℝ) : Prop where
  init : φ τ = ξ
  deriv : ∀ t ∈ Ico τ T, HasDerivWithinAt φ (f t (φ t)) (Ico τ T) t
```

In Lean, $T$ is finite; a solution over $[\tau, \infty)$ is one over every $[\tau, T)$. Lean asks only for the derivative. It is continuous, as $f$ and $\varphi$ are, so $\varphi$ is $C^1$.

## The zero path and the barrier

The *zero path* is the last time at which the level $x$ is not positive:

$$\zeta(x) := \sup\lbrace t : f(t, x) \le 0 \rbrace \in [-\infty, \infty].$$

Under (N) and continuity, $f(t, x) > 0$ exactly when $t > \zeta(x)$. So $\lbrace f \le 0 \rbrace$ is the *hypograph* of $\zeta$, the set where $t \le \zeta(x)$.

```lean
noncomputable def zeroPath (x : ℝ) : EReal :=
  sSup ((fun t : ℝ => (t : EReal)) '' {t | f t x ≤ 0})
```

The *barrier* is the first level at or above the start at which the field is not positive:

$$\overline{\varphi}(t) := \inf\lbrace x \ge \xi : f(t, x) \le 0 \rbrace \in [\xi, \infty].$$

Two facts follow from continuity. They are used throughout:

$$f(t, x) > 0 \ \text{ for } \xi \le x < \overline{\varphi}(t), \qquad f(t, \overline{\varphi}(t)) = 0 \ \text{ when } \overline{\varphi}(t) < \infty.$$

By (N), the barrier is non-decreasing. A solution *stays within the bounds* if $\xi \le \varphi \le \overline{\varphi}$ on its domain.

```lean
def zeroLevels (t : ℝ) : Set ℝ := {x | ξ ≤ x ∧ f t x ≤ 0}

noncomputable def barrier (t : ℝ) : ℝ := sInf (zeroLevels f ξ t)

def BelowZeroLevels (t x : ℝ) : Prop := ∀ y ∈ zeroLevels f ξ t, x ≤ y

def WithinBounds (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico τ T, ξ ≤ φ t ∧ BelowZeroLevels f ξ t (φ t)

def RespectsBounds (T : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t ∈ Ico τ T, ξ ≤ φ t ∧ φ t ≤ barrier f ξ t
```

In Lean the barrier is a real number, and $\inf \emptyset$ is $0$, not $\infty$. So `WithinBounds` reads $\varphi \le \overline{\varphi}$ as "$\varphi$ lies at or below every zero level", which is right also where $\overline{\varphi} = \infty$. `RespectsBounds` reads it literally; it is used only under (B), where the two agree (`respectsBounds_iff_withinBounds`).

## Hypotheses

Each hypothesis below is a condition on where $f$ vanishes.

**(P)** For some $\delta > 0$, $f(\tau, \cdot) > 0$ on $[\xi - \delta, \xi)$.

```lean
def PositiveBelowStart : Prop := ∃ δ > 0, ∀ x ∈ Ico (ξ - δ) ξ, 0 < f τ x
```

**(Z)** At every level $x \ge \xi$ with $\zeta(x) > \tau$,

$$\zeta(x) = \mathrm{ess\ lim\ sup}_{y \to x} \zeta(y).$$

The essential upper limit ignores null sets of levels. Since $\zeta$ is upper semicontinuous, "$\ge$" always holds. So (Z) says: for every time $s < \zeta(x)$, the levels $y$ near $x$ with $f(s, y) \le 0$ have positive measure.

```lean
noncomputable def essLimsup (ζ : ℝ → EReal) (x : ℝ) : EReal :=
  limsup ζ (𝓝[≠] x ⊓ ae volume)

def ConditionZ (f : ℝ → ℝ → ℝ) (τ ξ : ℝ) : Prop :=
  ∀ x, ξ ≤ x → (τ : EReal) < zeroPath f x → zeroPath f x = essLimsup (zeroPath f) x
```

**(B)** The barrier is finite: $\overline{\varphi}(t) < \infty$ for every $t \ge \tau$. Only global existence and the singular limit use (B).

```lean
def FiniteBarrier : Prop := ∀ t, τ ≤ t → (zeroLevels f ξ t).Nonempty
```

(P) holds when $f(\tau, \xi) > 0$. (Z) holds at every level where $\zeta$ is continuous from one side. For example, if each $f(\cdot, x)$ is strictly increasing, then $\zeta$ is continuous. More examples, and what fails without each hypothesis: [examples.md](examples.md).
