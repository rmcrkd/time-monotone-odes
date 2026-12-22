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

## The conditions

- **(Z)** $\zeta(x) = \mathrm{ess\ lim\ sup}_{y \to x} \zeta(y)$ at every level $x$: the essential upper limit ignores null sets of levels. It holds if $f$ is strictly increasing in time, as $\zeta$ is then continuous. What it means, in pictures: [maths/ess-lim-sup.md](maths/ess-lim-sup.md).
- **(B)** The barrier is finite.

A solution *arrives* at a start $(\tau, \xi)$ *from below* if it passes through it, coming from an earlier time and a lower level. At every start where $f > 0$, one does; a test for the others is in [maths/arrival-test.md](maths/arrival-test.md). Full statements: [maths/hypotheses.md](maths/hypotheses.md).

## Result 1: forward uniqueness

Assume (Z).

**Then from every start where $f > 0$, any two solutions agree wherever both are defined, and the solution is non-decreasing. The same holds at every start where a solution arrives from below.**

Such a solution rises on its way, so it passes a point where $f > 0$. From there the solution is unique, so every solution from the start continues it.

<p align="center"><img alt="One field: where (Z) holds the solution waits on the barrier; where it fails, a second solution leaves the bounds" src="figures/uniqueness.svg"></p>

The field may vanish along the solution. (Z) reads only the zero path, and it is sharp: where it fails, some field with the same zero path has two solutions from a start where $f > 0$. A start with no past also needs a condition (P) at the start; under (Z) and (P) the same holds, and (P) is sharp too ([maths/starting-points.md](maths/starting-points.md)). [Proof](maths/uniqueness.md); [examples and counterexamples](maths/examples.md).

```lean
theorem uniqueness_of_pos (hf : TimeMonotone f) (hZ : ∀ x, zeroPath f x = essLimsup (zeroPath f) x)
    (h : 0 < f τ ξ) (h₁ : IsSolution f τ ξ T₁ φ₁) (h₂ : IsSolution f τ ξ T₂ φ₂) :
    EqOn φ₁ φ₂ (Ico τ (min T₁ T₂))

theorem uniqueness_of_arrives (hf : TimeMonotone f)
    (hZ : ∀ x, zeroPath f x = essLimsup (zeroPath f) x) {t₀ x₀ : ℝ} (hφ : IsSolution f t₀ x₀ T φ)
    (hτ : τ ∈ Ioo t₀ T) (hx₀ : x₀ < φ τ) (h₁ : IsSolution f τ (φ τ) T₁ φ₁)
    (h₂ : IsSolution f τ (φ τ) T₂ φ₂) : EqOn φ₁ φ₂ (Ico τ (min T₁ T₂))

noncomputable def essLimsup (ζ : ℝ → EReal) (x : ℝ) : EReal :=
  limsup ζ (𝓝[≠] x ⊓ ae volume)
```

## Result 2: the singular limit

Assume (B). Let $\varphi_\varepsilon$ solve $\varepsilon x' = f(t, x)$, $x(\tau) = \xi$, with $\xi \le \varphi_\varepsilon \le \overline{\varphi}$. Under the assumptions of Result 1, this holds for the unique solution.

**Then, as $\varepsilon \to 0$, $\varphi_\varepsilon(t) \to \overline{\varphi}(t)$ for every $t > \tau$, and the graphs converge in Hausdorff distance to the completed graph of the barrier, its jumps filled in.**

<p align="center"><img alt="Solutions of εx′ = f(t,x) from one start press against the barrier as ε falls" src="figures/singular_limit.svg"></p>

No uniqueness and no differentiability are used. For special fields, the same limit is the quasistatic limit of rate-independent systems and the fast-reversion limit of square-root diffusions. [Proof](maths/singular-limit.md); [connections](maths/literature.md#the-singular-limit).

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

Both results are proved on paper and in Lean. Existence of solutions is Peano's theorem, which waits for Mathlib ([PR #42148](https://github.com/leanprover-community/mathlib4/pull/42148)). Every result, with its status, and the open questions: [maths/](maths/README.md).

## What Lean checks

On every push, CI builds the proofs with warnings as errors, so no step is left unproved (`sorry`), and Lean's kernel checks each proof. CI also checks that the proofs use only Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and that the Lean shown in the text is copied exactly from [lean/](lean/). The "Lean proofs" badge shows the result of the latest run. The summary of [each run](https://github.com/rmcrkd/time-monotone-odes/actions/workflows/lean.yml?query=branch%3Amain) lists the axioms of each main result.

So a reader need not check the proofs, only that the Lean definitions and statements say what the text says. The main ones are shown above; [maths/](maths/README.md) links every result and definition to its Lean form.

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
