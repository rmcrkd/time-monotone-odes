# Time-monotone ODEs

Scalar ordinary differential equations $x' = f(t, x)$ whose field $f$ is non-decreasing in time.
Statements and proofs in Markdown, checked in Lean 4, and explained with figures.

Work in progress. Results are marked as proved in Lean, proved on paper, or conjectured.

## Layout

| Folder | Contents |
| --- | --- |
| `maths/` | statements and proofs, in Markdown |
| `lean/` | the Lean 4 proofs, on Mathlib |
| `figures/` | one Python script per figure, and its output |
| `literature/references.bib` | every cited work, with a DOI or other link |

## Build

Needs [elan](https://lean-lang.org/install/) and [uv](https://docs.astral.sh/uv/).
Both read the pinned versions in the repository (`lean/lean-toolchain`, `lean/lake-manifest.json`, `uv.lock`).

```sh
scripts/check.sh   # every check: Lean build, lint, figures, citations
```

To build the Lean files alone: `cd lean && lake exe cache get && lake build`.

## Licence

Code and Lean proofs: MIT (`LICENSE`). The text and figures remain the author's.
