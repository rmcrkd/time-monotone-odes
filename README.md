# Time-monotone ODEs

<p align="center">
  <a href="#what-lean-checks"><img alt="Lean proofs" src="https://img.shields.io/github/actions/workflow/status/rmcrkd/time-monotone-odes/lean.yml?branch=main&label=Lean%20proofs"></a>
  <a href="lean/lakefile.toml"><img alt="Mathlib" src="https://img.shields.io/badge/dynamic/toml?url=https%3A%2F%2Fraw.githubusercontent.com%2Frmcrkd%2Ftime-monotone-odes%2Fmain%2Flean%2Flakefile.toml&query=%24.require%5B0%5D.rev&label=Mathlib&color=4F2683"></a>
  <a href="LICENSE"><img alt="licence" src="https://img.shields.io/github/license/rmcrkd/time-monotone-odes?label=licence&color=00A3AB"></a>
  <a href="https://codespaces.new/rmcrkd/time-monotone-odes"><img alt="open in Codespaces" src="https://img.shields.io/badge/open_in-Codespaces-73787A?logo=github"></a>
</p>

Two main results on the scalar initial value problem

$$x' = f(t, x), \qquad x(\tau) = \xi,$$

for a continuous field $f$ that is non-decreasing in time and has no regularity in $x$. Both are proved and explained in [maths/](maths/), with figures, and proved again in Lean 4 with Mathlib. Each section on the mathematics ends with the same in Lean: the definitions and statements, without the proofs, which are in [lean/](lean/).

To the best of my knowledge, both results are new in this generality; known special cases are in [maths/literature.md](maths/literature.md). Corrections are welcome.

## The objects

- The **zero path** $\zeta(x) := \sup\lbrace t : f(t, x) \le 0 \rbrace$ is the last time at which the level $x$ is not positive. The set $\lbrace f > 0 \rbrace$ is its strict epigraph, where $t > \zeta(x)$: there, solutions rise. The set $\lbrace f \le 0 \rbrace$ is its hypograph (shaded in the figures). More: [maths/1-setting.md](maths/1-setting.md) and [maths/appendices/a-zero-path.md](maths/appendices/a-zero-path.md).
- The **strict zero path** $\zeta^\ast(x) := \sup\lbrace t : f(t, x) < 0 \rbrace$ is the same with $f < 0$ in place of $f \le 0$, so $\zeta^\ast \le \zeta$.
- The **barrier** $\overline{\varphi}(t) := \inf\lbrace x \ge \xi : f(t, x) \le 0 \rbrace$ is the first level at or above the start where the field is not positive (dashed in the figures). It may be infinite.

```lean
variable (f : ℝ → ℝ → ℝ) (τ ξ : ℝ)

structure TimeMonotone : Prop where
  continuous : Continuous (Function.uncurry f)
  monotone : Monotone f

structure IsSolution (T : ℝ) (φ : ℝ → ℝ) : Prop where
  init : φ τ = ξ
  deriv : IsIntegralCurveOn φ f (Ico τ T)

def zeroPath (x : ℝ) : EReal := ⨆ (t : ℝ) (_ : f t x ≤ 0), (t : EReal)

def strictZeroPath (x : ℝ) : EReal := ⨆ (t : ℝ) (_ : f t x < 0), (t : EReal)

def barrier (t : ℝ) : EReal := ⨅ (x : ℝ) (_ : ξ ≤ x ∧ f t x ≤ 0), (x : EReal)
```

## The conditions

At every level $x$, these two inequalities always hold:

$$\limsup_{y \to x} \zeta^\ast(y) \ \le\ \mathrm{ess\ lim\ sup}_{y \to x}\ \zeta(y) \ \le\ \zeta(x).$$

The essential upper limit ignores null sets of levels. The two conditions are that these are equalities, at every level:

- **(Z)**: the second one is an equality. This rules out a level at which $f$ stays non-positive for some time after it has become positive at almost every level nearby, such as a removable discontinuity of $\zeta$.
- **(C)**: the first one is an equality. This rules out that $f$ stays zero for some time, at more than a null set of levels, with no negative values nearby.

(Z) is for uniqueness, and the limit needs (C) as well. Together, they say that $\lbrace f \le 0 \rbrace$ is the closure of $\lbrace f < 0 \rbrace$. Neither gives the other. Both hold if $f$ is strictly increasing in time. In pictures: [maths/1-setting.md](maths/1-setting.md#the-hypotheses-z-and-c) and [maths/appendices/b-ess-lim-sup.md](maths/appendices/b-ess-lim-sup.md).

```lean
def essLimsup (ζ : ℝ → EReal) (x : ℝ) : EReal := limsup ζ (𝓝[≠] x ⊓ ae volume)

def ZeroPathEqEssLimsup : Prop := ∀ x, zeroPath f x = essLimsup (zeroPath f) x

def EssLimsupEqLimsupStrict : Prop :=
  ∀ x, essLimsup (zeroPath f) x = limsup (strictZeroPath f) (𝓝 x)

theorem limsup_le_essLimsup_le (hf : TimeMonotone f) (x : ℝ) :
    limsup (strictZeroPath f) (𝓝 x) ≤ essLimsup (zeroPath f) x ∧
      essLimsup (zeroPath f) x ≤ zeroPath f x
```

## Result 1: forward uniqueness

Assume (Z). **Then solutions are unique from every start where $f > 0$: any two agree wherever both are defined. The same holds at every start where a solution arrives from below.**

A solution *arrives from below* at a start if it comes from an earlier time and a lower level. It rises on its way, and it passes almost every level at a point where $f > 0$: such points are the rule, not the exception. From there the solution is unique, so every solution from the start continues it. With or without (Z), every solution from these starts is [non-decreasing](maths/2-uniqueness.md#solutions-that-stay-at-or-above-the-start). Conversely, every non-decreasing $\mathrm{C}^1$ path is the unique solution for some field with (Z): [maths/appendices/g-solution-space.md](maths/appendices/g-solution-space.md). At which starts one arrives: [maths/appendices/e-arrival-test.md](maths/appendices/e-arrival-test.md).

<p align="center"><img alt="One field: where (Z) holds the solution stays on the barrier for some time; where it fails, a second solution leaves the bounds" src="figures/uniqueness.svg"></p>

(Z) is sharp in this sense: if it fails, some time-monotone field with the same zero path has two solutions from a start where that field is positive. Other starts: [maths/appendices/c-other-starts.md](maths/appendices/c-other-starts.md). [Proof](maths/2-uniqueness.md); [examples and counterexamples](maths/appendices/d-examples.md).

```lean
def UniqueFrom : Prop :=
  ∀ ⦃T₁ T₂ : ℝ⦄ ⦃φ₁ φ₂ : ℝ → ℝ⦄, IsSolution f τ ξ T₁ φ₁ → IsSolution f τ ξ T₂ φ₂ →
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂))

def ArrivesFromBelow : Prop :=
  ∃ (t₀ x₀ T : ℝ) (φ : ℝ → ℝ), IsSolution f t₀ x₀ T φ ∧ τ ∈ Ioo t₀ T ∧ x₀ < ξ ∧ φ τ = ξ

theorem uniqueness_of_pos (hf : TimeMonotone f) (hZ : ZeroPathEqEssLimsup f) (h : 0 < f τ ξ) :
    UniqueFrom f τ ξ

theorem uniqueness_of_arrives (hf : TimeMonotone f) (hZ : ZeroPathEqEssLimsup f)
    (h : ArrivesFromBelow f τ ξ) : UniqueFrom f τ ξ
```

## Result 2: the singular limit

Let $f_\varepsilon$ be time-monotone fields with $f_\varepsilon \to f$ uniformly on compact sets as $\varepsilon \to 0$. Let $\varphi_\varepsilon$ solve $\varepsilon x' = f_\varepsilon(t, x)$, $x(\tau) = \xi$, between $\xi$ and the barrier of $f_\varepsilon$; put $\varphi_\varepsilon = \infty$ after a blow-up. Under the assumptions of Result 1, for each $f_\varepsilon$, this is the unique solution.

Assume (Z) and (C), and let the start be as in Result 1: $f(\tau, \xi) > 0$, or a solution of $x' = f(t, x)$ arrives there from below. **Then $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ at every $t > \tau$ where the barrier is continuous, and the graphs converge in Attouch–Wets distance to the completed graph of the barrier.**

<p align="center"><img alt="Solutions of εx′ = f(t,x) from one start press against the barrier as ε falls" src="figures/singular_limit.svg"></p>

In the figure, $f_\varepsilon = f$ for every $\varepsilon$, and $f$ is strictly increasing in time, so (Z) and (C) hold. (Z) and (C) are jointly sharp in this sense: they hold if and only if, for every family $f_\varepsilon \to f$, each point of the region $\lbrace f \le 0 \rbrace$ is a limit of points of $\lbrace f_\varepsilon \le 0 \rbrace$. This is about the region, not the solutions; [what the limit needs exactly](maths/appendices/i-conditions.md) depends on the starts. Without (Z) and (C), the solutions still lie [between two barriers](maths/3-singular-limit.md#the-bounds-without-z-and-c) in the limit. Attouch–Wets convergence is, broadly, Hausdorff convergence on bounded sets, so the barrier may even be infinite ([definitions](maths/3-singular-limit.md#graphs-and-the-distance-between-them)). For special fields, the limit is the quasistatic limit of rate-independent systems and the fast-reversion limit of square-root diffusions. [Proof](maths/3-singular-limit.md#proof-of-theorem-2); [connections](maths/literature.md#the-singular-limit); [what the derivatives of the solutions do](maths/appendices/h-compositions.md).

```lean
structure SingularFamily (g : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → EReal) : Prop where
  timeMonotone : ∀ ε > 0, TimeMonotone (g ε)
  tendsto : TendstoLocallyUniformly (fun ε ↦ Function.uncurry (g ε)) (Function.uncurry f) (𝓝[>] 0)
  solution : ∀ ε > 0, IsMaximalSolution (fun t x ↦ g ε t x / ε) τ ξ (φ ε)
  bounds : ∀ ε > 0, ∀ t ≥ τ, φ ε t ∈ Icc (ξ : EReal) (barrier (g ε) ξ t)

theorem singularLimit_tendsto (h : SingularFamily f τ ξ g φ) (hZ : ZeroPathEqEssLimsup f)
    (hC : EssLimsupEqLimsupStrict f) (hs : 0 < f τ ξ ∨ ArrivesFromBelow f τ ξ) (ht : τ < t)
    (hc : ContinuousAt (barrier f ξ) t) : Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t))

theorem singularLimit_graph (h : SingularFamily f τ ξ g φ) (hZ : ZeroPathEqEssLimsup f)
    (hC : EssLimsupEqLimsupStrict f) (hs : 0 < f τ ξ ∨ ArrivesFromBelow f τ ξ) :
    TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ)
```

## What Lean checks

Both results are proved in the text and in Lean, and so are the sharpness of (Z), the joint sharpness of (Z) and (C), and the existence of solutions. Every result, with its status and its Lean form: [maths/](maths/README.md).

On every push, CI builds the proofs with warnings as errors, so no step is left unproved (`sorry`). It also checks that they use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which [each run](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml?query=branch%3Amain) lists, and that the Lean shown here is copied exactly from [lean/](lean/). So a reader need not check the proofs, only that the Lean definitions and statements say what the text says. The definitions not shown here are in [Defs.lean](lean/TimeMonotoneODEs/Defs.lean) and [Graph.lean](lean/TimeMonotoneODEs/SingularLimit/Graph.lean).

## Layout

| Folder | Contents |
| --- | --- |
| [`maths/`](maths/README.md) | statements and proofs, in Markdown, with [appendices](maths/appendices/) and a [glossary](maths/notation.md) |
| [`lean/`](lean/) | the Lean 4 proofs, on Mathlib: one file per main result, with its lemmas in a folder of the same name; other results in `Appendices/` |
| [`figures/`](figures/) | one Python script per figure, its output, and the shared style |

## Build

Needs [elan](https://lean-lang.org/install/) and [uv](https://docs.astral.sh/uv/). Versions are pinned (`lean/lean-toolchain`, `lean/lake-manifest.json`, `uv.lock`). Or open a [Codespace](https://codespaces.new/rmcrkd/time-monotone-odes): its set-up installs the tools and downloads the compiled Mathlib. Figures use EB Garamond when TeX Live is installed, and matplotlib's fonts otherwise.

```sh
(cd lean && lake exe cache get && lake build)    # the Lean proofs
uv run figures/singular_limit.py                 # a figure
scripts/check.sh                                 # every check that CI runs
```

## AI assistance

Claude (Anthropic) helped with all aspects of this repository. Notably, Claude helped to bring (Z) to its present sharp form ([details](maths/2-uniqueness.md#where-z-comes-from)). The author is responsible for any errors.

## Licence

Code and Lean proofs: MIT ([`LICENSE`](LICENSE)). The text and figures remain the author's.
