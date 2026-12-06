#!/usr/bin/env bash
# Every check the repository must pass. CI runs this script; run it locally before a push.
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
fail() { echo "check: $*" >&2; exit 1; }

echo "== no large files"
git ls-files -z | xargs -0 -I{} find {} -size +2M -print | grep . && fail "file over 2 MB tracked" || true

echo "== Lean builds, with no sorry"
if grep -rn --include='*.lean' -w 'sorry' lean/TimeMonotoneODEs lean/TimeMonotoneODEs.lean; then
  fail "sorry in Lean source"
fi
(cd lean && lake build)

echo "== Python lint and format"
uv run --locked ruff check .
uv run --locked ruff format --check .

echo "== figures build"
for f in figures/*.py; do [ -e "$f" ] && uv run --locked python "$f"; done

echo "== every citation is in the registry"
keys=$(grep -o '^@[a-z]*{[^,]*' literature/references.bib | sed 's/.*{//' | sort -u)
cited=$(grep -rhoE '@[a-z][a-z0-9_.:-]*[a-z0-9]' --include='*.md' maths 2>/dev/null | sed 's/^@//' | sort -u || true)
missing=$(comm -13 <(echo "$keys") <(echo "$cited") | grep . || true)
[ -z "$missing" ] || fail "cited but not in literature/references.bib: $missing"

echo "check: all passed"
