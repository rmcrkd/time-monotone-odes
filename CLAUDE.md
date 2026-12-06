# CLAUDE.md

Mathematics on scalar ODEs that are monotone in time. See `README.md` for the layout.

- `scripts/check.sh` runs every check. CI runs it on each push and pull request; run it locally before pushing.
- Each result in `maths/` is marked as proved in Lean, proved on paper, or conjectured. A Lean statement and its Markdown statement name each other.
- No `sorry` in `lean/`. Open work stays in `maths/`, marked as open.
- Cite with `[@key]`; each key must be in `literature/references.bib`, with a DOI, arXiv id or URL. PDFs stay local in `literature/pdf/` and are never committed.
- Figures: `figures/<name>.py` writes `figures/<name>.svg`. Dependencies through `uv` only.
