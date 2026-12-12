# Time-monotone ODEs

<p align="center">
  <a href="#what-lean-checks"><img alt="Lean proofs" src="https://img.shields.io/github/actions/workflow/status/rmcrkd/time-monotone-odes/lean.yml?branch=main&label=Lean%20proofs"></a>
  <a href="lean/lakefile.toml"><img alt="Mathlib" src="https://img.shields.io/badge/dynamic/toml?url=https%3A%2F%2Fraw.githubusercontent.com%2Frmcrkd%2Ftime-monotone-odes%2Fmain%2Flean%2Flakefile.toml&query=%24.require%5B0%5D.rev&label=Mathlib&color=4F2683"></a>
  <a href="LICENSE"><img alt="licence" src="https://img.shields.io/github/license/rmcrkd/time-monotone-odes?label=licence&color=00A3AB"></a>
  <a href="https://codespaces.new/rmcrkd/time-monotone-odes"><img alt="open in Codespaces" src="https://img.shields.io/badge/open_in-Codespaces-73787A?logo=github"></a>
</p>

Two results on the scalar initial value problem

$$x' = f(t, x), \qquad x(\tau) = \xi,$$

for a continuous field $f$ that is non-decreasing in time and has no regularity in $x$. Both are proved in Lean 4 with Mathlib, and explained in [maths/](maths/) with proofs on paper and figures.

To the best of my knowledge, both results are new in this generality; known special cases are in [maths/literature.md](maths/literature.md). Corrections are welcome.

## The objects

- The **zero path** $\zeta(x) := \sup\lbrace t : f(t, x) \le 0 \rbrace$ is the last time at which the level $x$ is not positive. The set $\lbrace f \le 0 \rbrace$ is its hypograph, where $t \le \zeta(x)$ (shaded in the figures).
- The **barrier** $\overline{\varphi}(t) := \inf\lbrace x \ge \xi : f(t, x) \le 0 \rbrace$ is the first level at or above the start where the field is not positive (dashed in the figures).

Full definitions: [maths/setting.md](maths/setting.md).

## Result 1: forward uniqueness

Assume (P): $f(\tau, \cdot) > 0$ at almost every level just below $\xi$, as at every start that a solution reaches from below; and (Z): $\zeta(x) = \mathrm{ess\ lim\ sup}_{y \to x} \zeta(y)$ at every level $x \ge \xi$ with $\zeta(x) > \tau$.

**Then any two solutions agree wherever both are defined, and the solution is non-decreasing.**

<p align="center"><img alt="One field: where (Z) holds the solution waits on the barrier; where it fails, a second solution leaves the bounds" src="figures/uniqueness.svg"></p>

The field may vanish along the solution. The hypotheses read only where $f$ vanishes, and (Z) is the sharpest such condition on $\zeta$. [Proof](maths/uniqueness.md); [examples and counterexamples](maths/examples.md).

```lean
theorem uniqueness (hf : TimeMonotone f) (hP : PositiveBelowStart f τ ξ) (hZ : ConditionZ f τ ξ)
    (h₁ : IsSolution f τ ξ T₁ φ₁) (h₂ : IsSolution f τ ξ T₂ φ₂) :
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂))

-- (Z) is sharp: where it fails, a field with the same zero path has two solutions
theorem sharpness (hf : TimeMonotone f) {x : ℝ} (hx : zeroPath f x ≠ essLimsup (zeroPath f) x) :
    ∃ (g : ℝ → ℝ → ℝ) (τ ξ : ℝ), ξ < x ∧ TimeMonotone g ∧ PositiveBelowStart g τ ξ ∧
      zeroPath g = zeroPath f ∧ ∃ (T : ℝ) (φ₁ φ₂ : ℝ → ℝ), IsSolution g τ ξ T φ₁ ∧
        IsSolution g τ ξ T φ₂ ∧ ¬ WithinBounds g τ ξ T φ₁ ∧ ¬ EqOn φ₁ φ₂ (Ico τ T)

def PositiveBelowStart : Prop := ∀ᶠ x in 𝓝[<] ξ ⊓ ae volume, 0 < f τ x

def ConditionZ (f : ℝ → ℝ → ℝ) (τ ξ : ℝ) : Prop :=
  ∀ x, ξ ≤ x → (τ : EReal) < zeroPath f x → zeroPath f x = essLimsup (zeroPath f) x
```

## Result 2: the singular limit

Assume the barrier is finite. Let $\varphi_\varepsilon$ solve $\varepsilon x' = f(t, x)$, $x(\tau) = \xi$, with $\xi \le \varphi_\varepsilon \le \overline{\varphi}$. Under the hypotheses of Result 1, this holds for the unique solution.

**Then, as $\varepsilon \to 0$, $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ for every $t > \tau$, and the graphs converge in Hausdorff distance to the completed graph of the barrier, its jumps filled in.**

<p align="center"><img alt="Solutions of εx′ = f(t,x) from one start press against the barrier as ε falls" src="figures/singular_limit.svg"></p>

Under a sign condition, the same holds away from the jumps of the barrier when the field also moves: $\varepsilon x' = f_\varepsilon(t, x)$ with $f_\varepsilon \to f$ ([Theorem 2′](maths/singular-limit.md#moving-fields), on paper). No uniqueness and no differentiability are used. For special fields, the same limit is the quasistatic limit of rate-independent systems and the fast-reversion limit of square-root diffusions. [Proof](maths/singular-limit.md); [connections](maths/literature.md#the-singular-limit).

```lean
theorem singularLimit_pointwise (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ) {T : ℝ}
    {φ : ℝ → ℝ → ℝ} (hφ : ∀ ε > 0, IsSolution (fun t x ↦ f t x / ε) τ ξ T (φ ε))
    (hW : ∀ ε > 0, WithinBounds f τ ξ T (φ ε)) {t : ℝ} (ht : t ∈ Ioo τ T) :
    Tendsto (fun ε ↦ φ ε t) (𝓝[>] 0) (𝓝 (barrier f ξ t))

theorem singularLimit_hausdorff (hf : TimeMonotone f) (hB : FiniteBarrier f τ ξ)
    (hφ : ∀ ε > 0, IsSolution (fun t x ↦ f t x / ε) τ ξ T (φ ε))
    (hW : ∀ ε > 0, WithinBounds f τ ξ T (φ ε)) (hT₀ : T₀ ∈ Ioo τ T) :
    Tendsto (fun ε ↦ hausdorffEDist ((Icc τ T₀).graphOn (φ ε)) (completedGraph f τ ξ T₀))
      (𝓝[>] 0) (𝓝 0)
```

## Status

| Result | Paper | Lean |
| --- | --- | --- |
| 1. Uniqueness, and the solution is non-decreasing | proved | proved |
| 1. (Z) is sharp | proved | proved |
| 1. (P) holds at every start reached from below | proved | proved |
| 1. Existence (Peano) | classical | waits for Peano's theorem in Mathlib ([PR #42148](https://github.com/leanprover-community/mathlib4/pull/42148)) |
| 2. Pointwise and Hausdorff limit | proved | proved |
| 2. Moving fields | proved | not yet |

Open questions: [maths/open-questions.md](maths/open-questions.md).

## What Lean checks

On every push, CI builds the proofs with warnings as errors, so no step is left unproved (`sorry`), and Lean's kernel checks each proof. CI also checks that the proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and that the Lean shown in the text is copied exactly from [lean/](lean/). The "Lean proofs" badge shows the result of the latest run. The summary of [each run](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml?query=branch%3Amain) lists the axioms of each main result.

So a reader need not check the proofs, only that the Lean definitions and statements say what the text says. Each is shown beside its written form: the statements above and in [maths/](maths/), the definitions in [maths/setting.md](maths/setting.md).

## Layout

| Folder | Contents |
| --- | --- |
| [`maths/`](maths/) | statements and proofs, in Markdown |
| [`lean/`](lean/) | the Lean 4 proofs, on Mathlib: one file per main result, with its lemmas in a folder of the same name |
| [`figures/`](figures/) | one Python script per figure, its output, and the shared style |
| [`literature/references.bib`](literature/references.bib) | every cited work, with a DOI or other link |

## Build

Needs [elan](https://lean-lang.org/install/) and [uv](https://docs.astral.sh/uv/). Versions are pinned (`lean/lean-toolchain`, `lean/lake-manifest.json`, `uv.lock`). Or open a [Codespace](https://codespaces.new/rmcrkd/time-monotone-odes): its set-up installs the tools and downloads the compiled Mathlib. Figures use EB Garamond when TeX Live is installed, and matplotlib's fonts otherwise.

```sh
(cd lean && lake exe cache get && lake build)    # the Lean proofs
uv run figures/singular_limit.py                 # a figure
scripts/check.sh                                 # every check that CI runs
```

## AI assistance

Claude (Anthropic) helped with all aspects of this repository. Notably, Claude helped to bring (Z) to its present sharp form ([details](maths/uniqueness.md#where-z-comes-from)). The author is responsible for any errors.

## Licence

Code and Lean proofs: MIT ([`LICENSE`](LICENSE)). The text and figures remain the author's.
