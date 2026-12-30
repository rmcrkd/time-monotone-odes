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

To the best of my knowledge, both results are new in this generality; known special cases are in [maths/6-literature.md](maths/6-literature.md). Corrections are welcome.

## The objects

- The **zero path** $\zeta(x) := \sup\lbrace t : f(t, x) \le 0 \rbrace$ is the last time at which the level $x$ is not positive. The set $\lbrace f > 0 \rbrace$ is its strict epigraph, where $t > \zeta(x)$: there, solutions rise. The set $\lbrace f \le 0 \rbrace$ is its hypograph (shaded in the figures). More: [maths/1-setting.md](maths/1-setting.md) and [maths/a-zero-path.md](maths/a-zero-path.md).
- The **barrier** $\overline{\varphi}(t) := \inf\lbrace x \ge \xi : f(t, x) \le 0 \rbrace$ is the first level at or above the start where the field is not positive (dashed in the figures). The **strict barrier** $\overline\varphi^\ast$ is the same with $f < 0$ in place of $f \le 0$. Both may be infinite.

```lean
variable (f : ℝ → ℝ → ℝ) (τ ξ : ℝ)

structure TimeMonotone : Prop where
  continuous : Continuous (Function.uncurry f)
  monotone : Monotone f

structure IsSolution (T : ℝ) (φ : ℝ → ℝ) : Prop where
  init : φ τ = ξ
  deriv : IsIntegralCurveOn φ f (Ico τ T)

def zeroPath (x : ℝ) : EReal := ⨆ (t : ℝ) (_ : f t x ≤ 0), (t : EReal)

def barrier (t : ℝ) : EReal := ⨅ (x : ℝ) (_ : ξ ≤ x ∧ f t x ≤ 0), (x : EReal)

def strictBarrier (t : ℝ) : EReal := ⨅ (x : ℝ) (_ : ξ ≤ x ∧ f t x < 0), (x : EReal)
```

## The conditions

- **(Z)** $\zeta(x) = \mathrm{ess\ lim\ sup}_{y \to x} \zeta(y)$ at every level $x$. The essential upper limit ignores null sets of levels. So (Z) rules out a level at which $f$ stays non-positive for some time after it has become positive at almost every level nearby, such as a removable discontinuity of $\zeta$. It holds if $f$ is strictly increasing in time, as $\zeta$ is then continuous. What it means, in pictures: [maths/b-ess-lim-sup.md](maths/b-ess-lim-sup.md).
- **(C)** $\overline\varphi^\ast(t) = \overline{\varphi}(t+)$ for every $t \ge \tau$: the strict barrier is the right-continuous version of the barrier. It also holds if $f$ is strictly increasing in time. What happens where it fails, in a picture: [maths/3-singular-limit.md](maths/3-singular-limit.md#c-is-sharp).

```lean
def essLimsup (ζ : ℝ → EReal) (x : ℝ) : EReal := limsup ζ (𝓝[≠] x ⊓ ae volume)

def ZeroPathEqEssLimsup : Prop := ∀ x, zeroPath f x = essLimsup (zeroPath f) x

def StrictBarrierEqRightLim : Prop :=
  ∀ t ≥ τ, strictBarrier f ξ t = Function.rightLim (barrier f ξ) t
```

## Result 1: forward uniqueness

Assume (Z).

**Then solutions are unique from every start where $f > 0$: any two agree wherever both are defined. The same holds at every start where a solution arrives from below.**

A solution *arrives from below* at a start if it comes from an earlier time and a lower level. It rises on its way, and it passes almost every level at a point where $f > 0$: such points are the rule, not the exception. From there the solution is unique, so every solution from the start continues it. With or without (Z), every solution from these starts is [non-decreasing](maths/2-uniqueness.md#solutions-that-stay-at-or-above-the-start). Conversely, every non-decreasing $\mathrm{C}^1$ path, defined for all later times or tending to $\infty$ in finite time, is the unique solution for some field with (Z): [maths/g-solution-space.md](maths/g-solution-space.md). At which starts one arrives: [maths/e-arrival-test.md](maths/e-arrival-test.md).

<p align="center"><img alt="One field: where (Z) holds the solution stays on the barrier for some time; where it fails, a second solution leaves the bounds" src="figures/uniqueness.svg"></p>

(Z) is sharp in this sense: if it fails, some time-monotone field with the same zero path has two solutions from a start where that field is positive. Other starts: [maths/c-other-starts.md](maths/c-other-starts.md). [Proof](maths/2-uniqueness.md); [examples and counterexamples](maths/d-examples.md).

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

**Then $\overline{\varphi}(t) \le \liminf \varphi_\varepsilon(t) \le \limsup \varphi_\varepsilon(t) \le \overline\varphi^\ast(t)$ for every $t > \tau$.**

**Now assume (C). Then $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ at every $t > \tau$ where the barrier is continuous, and the graphs converge in Attouch–Wets distance to the completed graph of the barrier.**

<p align="center"><img alt="Solutions of εx′ = f(t,x) from one start press against the barrier as ε falls" src="figures/singular_limit.svg"></p>

Here $f_\varepsilon = f$ for every $\varepsilon$, and $f$ is strictly increasing in time, so (C) holds.

(C) is sharp in this sense: if it fails, then for $f_\varepsilon = f + \sqrt{\varepsilon}$ there is a time at which the barrier is continuous but the solutions do not tend to it. For $f_\varepsilon = f$ they always do. Attouch–Wets convergence is, broadly, Hausdorff convergence on bounded sets, so the barrier may even be infinite ([definitions](maths/3-singular-limit.md#graphs-and-the-distance-between-them)). For special fields, the limit is the quasistatic limit of rate-independent systems and the fast-reversion limit of square-root diffusions. [Proof](maths/3-singular-limit.md#proof-of-theorem-2); [connections](maths/6-literature.md#the-singular-limit); [what the derivatives of the solutions do](maths/h-scaled-derivative.md).

```lean
structure SingularFamily (g : ℝ → ℝ → ℝ → ℝ) (φ : ℝ → ℝ → EReal) : Prop where
  timeMonotone : ∀ ε > 0, TimeMonotone (g ε)
  tendsto : TendstoLocallyUniformly (fun ε ↦ Function.uncurry (g ε)) (Function.uncurry f) (𝓝[>] 0)
  solution : ∀ ε > 0, IsMaximalSolution (fun t x ↦ g ε t x / ε) τ ξ (φ ε)
  bounds : ∀ ε > 0, ∀ t ≥ τ, φ ε t ∈ Icc (ξ : EReal) (barrier (g ε) ξ t)

theorem singularLimit_bounds (h : SingularFamily f τ ξ g φ) (ht : τ < t) :
    barrier f ξ t ≤ liminf (fun ε ↦ φ ε t) (𝓝[>] 0) ∧
      limsup (fun ε ↦ φ ε t) (𝓝[>] 0) ≤ strictBarrier f ξ t

theorem singularLimit_tendsto (h : SingularFamily f τ ξ g φ) (hC : StrictBarrierEqRightLim f τ ξ)
    (ht : τ < t) (hc : ContinuousAt (barrier f ξ) t) :
    Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t))

theorem singularLimit_graph (h : SingularFamily f τ ξ g φ) (hC : StrictBarrierEqRightLim f τ ξ) :
    TendstoAttouchWets (fun ε ↦ graph (φ ε) τ) (𝓝[>] 0) (completedGraph (barrier f ξ) τ ξ)
```

## What Lean checks

Both results are proved in the text and in Lean, and so are the sharpness of (Z) and (C) and the existence of solutions. Every result, with its status and its Lean form: [maths/](maths/README.md).

On every push, CI builds the proofs with warnings as errors, so no step is left unproved (`sorry`). It also checks that they use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), which [each run](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml?query=branch%3Amain) lists, and that the Lean shown here is copied exactly from [lean/](lean/). So a reader need not check the proofs, only that the Lean definitions and statements say what the text says. The definitions not shown here are in [Defs.lean](lean/TimeMonotoneODEs/Defs.lean) and [Graph.lean](lean/TimeMonotoneODEs/SingularLimit/Graph.lean).

## Layout

| Folder | Contents |
| --- | --- |
| [`maths/`](maths/README.md) | statements and proofs, in Markdown, numbered in reading order, with a [glossary](maths/notation.md) |
| [`lean/`](lean/) | the Lean 4 proofs, on Mathlib: one file per main result, with its lemmas in a folder of the same name; other results in `Further/` |
| [`figures/`](figures/) | one Python script per figure, its output, and the shared style |
| [`literature/`](literature/) | every cited work, with a DOI or other link, in one BibTeX file |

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
