#!/usr/bin/env bash
# Every check the repository must pass. CI runs the same checks.
# --no-lean skips the Lean checks: CI runs them in their own workflow, lean.yml.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
fail() { echo "check: $*" >&2; exit 1; }

echo "== no large files"
git ls-files -z | xargs -0 -I{} find {} -size +2M -print | grep . && fail "file over 2 MB tracked" || true

if [ "${1:-}" != "--no-lean" ]; then
  echo "== Lean builds with no warnings (so no sorry)"
  (cd lean && lake build --wfail)
  echo "== Lean shown in the Markdown is copied exactly from lean/; the root imports every file"
  python3 scripts/statements.py || fail "Lean blocks differ from lean/, or the root misses a file"
fi

echo "== Python: lint, format, types"
uv run --locked ruff check .
uv run --locked ruff format --check .
uv run --locked ty check

echo "== figures build (into a temporary folder, without TeX, as in CI; the committed figures are not touched)"
out=$(mktemp -d "${TMPDIR:-/tmp}/figures.XXXXXX")
pids=()
for f in figures/*.py; do
  [ "$f" = figures/style.py ] && continue
  FIGURES_TEX=0 FIGURES_OUT="$out" uv run --locked python "$f" & pids+=($!)
done
for pid in "${pids[@]}"; do wait "$pid" || fail "a figure does not build"; done
rm -rf "$out"

echo "== citations: every key is in the registry, and the reference lists are up to date"
uv run --locked python scripts/references.py --check || fail "citations (run: uv run python scripts/references.py)"

echo "== maths renders on GitHub (Markdown eats backslash-punctuation; GitHub forbids some macros)"
bad=$(grep -nE '\\(operatorname|[,;:!{}\\])' ./*.md maths/*.md maths/appendices/*.md || true)
[ -z "$bad" ] || fail "use \\lbrace, \\rbrace, '\\ ', \\mathrm instead, and one line per formula: $bad"
bad=$(grep -nE '"\$|\$"' ./*.md maths/*.md maths/appendices/*.md || true)
[ -z "$bad" ] || fail "GitHub does not render maths inside quotation marks: $bad"

echo "== remarks: each one has a name, as **Remark (name).**"
bad=$(grep -nE '^\*\*Remark' maths/*.md maths/appendices/*.md | grep -vE ':\*\*Remark \(.+\)\.\*\*' || true)
[ -z "$bad" ] || fail "a remark without a name: $bad"

echo "== glossary: every term that maths/ defines (in lower-case italics) is in maths/notation.md"
missing=$(grep -hoE '(^|[^*])\*[a-z][^*$]*[a-z]\*([^*]|$)' maths/*.md maths/appendices/*.md | sed -E 's/.*\*([^*]+)\*.*/\1/' | sort -u |
  while read -r term; do grep -qiF -- "$term" maths/notation.md || echo "$term"; done)
[ -z "$missing" ] || fail "defined, but not in maths/notation.md: $missing"

echo "== file lengths: text stays short (Lean files: the longFile linter, 600 lines)"
over() { local n=$1; shift; for f in "$@"; do [ -f "$f" ] && [ "$(wc -l <"$f")" -gt "$n" ] && echo "$f: $(wc -l <"$f" | tr -d " ") > $n lines"; done; return 0; }
long=$(over 150 ./*.md; over 150 maths/*.md maths/appendices/*.md; over 200 figures/*.py scripts/*.sh scripts/*.py)
[ -z "$long" ] || fail "too long; cut or split: $long"
core=$(cd lean/TimeMonotoneODEs && cat ./*.lean Uniqueness/*.lean SingularLimit/*.lean ForMathlib/Crossing.lean | wc -l)
[ "$core" -le 1500 ] || fail "the Lean of the two main results has $((core)) lines, over 1500"

echo "check: all passed"
