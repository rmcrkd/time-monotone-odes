# CLAUDE.md

Mathematics on scalar ODEs that are monotone in time. See `README.md` for the layout.

- CI checks every push and pull request: Lean builds with `--wfail` (so no `sorry`), ruff, figures, citations, file lengths. `scripts/check.sh` runs the same checks locally.
- Each result in `maths/` is marked as proved in Lean, proved on paper, or conjectured. A Lean statement and its Markdown statement name each other.
- No `sorry` in `lean/`. Open work stays in `maths/`, marked as open.
- Cite as a link to the entry: `[Caballero et al. 2013](#caballero2013lamperti)`. Keys follow Google Scholar (surname, year, first main title word); each is in `literature/references.bib` with a DOI, arXiv id or URL. `scripts/references.py` writes each file's reference list and checks the link texts. Local copies (PDFs, extracted text, page images) stay in `local/literature/`; `local/` holds everything that is not committed.
- Figures: `figures/<name>.py` writes `figures/<name>.pdf` and `.svg`, in the style of `src/time_monotone_odes/style.py`: EB Garamond via LuaLaTeX when TeX Live is installed, matplotlib defaults otherwise. Dependencies through `uv` only.
