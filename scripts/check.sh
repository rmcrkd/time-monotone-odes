#!/usr/bin/env bash
# Every check the repository must pass. CI runs the same checks.
# --no-lean skips the Lean build (CI builds Lean in its own job).
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
fail() { echo "check: $*" >&2; exit 1; }

echo "== no large files"
git ls-files -z | xargs -0 -I{} find {} -size +2M -print | grep . && fail "file over 2 MB tracked" || true

if [ "${1:-}" != "--no-lean" ]; then
  echo "== Lean builds with no warnings (so no sorry)"
  (cd lean && lake build --wfail)
fi

echo "== Python: lint, format, types"
uv run --locked ruff check .
uv run --locked ruff format --check .
uv run --locked ty check

echo "== figures build (into a temporary folder; the committed figures are not touched)"
out=$(mktemp -d)
for f in figures/*.py; do [ -e "$f" ] && FIGURES_OUT="$out" uv run --locked python "$f"; done
rm -rf "$out"

echo "== citations: every key is in the registry, and the reference lists are up to date"
uv run --locked python scripts/references.py --check || fail "citations (run: uv run python scripts/references.py)"

echo "check: all passed"
