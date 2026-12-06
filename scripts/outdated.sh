#!/usr/bin/env bash
# Report what is behind the latest releases: tools, Python packages, Mathlib, CI actions.
# Read-only; it changes nothing. Needs uv, elan and gh.
set -uo pipefail
cd "$(git rev-parse --show-toplevel)"

# Latest release of a GitHub repository, or its newest tag when it publishes no releases.
latest() {
  local out
  if out=$(gh api "repos/$1/releases/latest" --jq .tag_name 2>/dev/null) && [ -n "$out" ]; then echo "$out"
  elif out=$(gh api "repos/$1/tags" --jq '.[0].name' 2>/dev/null) && [ -n "$out" ]; then echo "$out"
  else echo "?"; fi
}

echo "== tools (installed / latest)"
printf 'uv     %s / %s\n' "$(uv --version | cut -d' ' -f2)" "$(latest astral-sh/uv)"
printf 'elan   %s / %s\n' "$(elan --version | cut -d' ' -f2)" "$(latest leanprover/elan)"

echo "== Python packages (only those behind)"
uv tree --outdated --depth 1 | grep latest || echo "all current"

echo "== Mathlib (pinned / latest release)"
pinned=$(sed -n 's/^rev = "\(.*\)"/\1/p' lean/lakefile.toml)
newest=$(gh api repos/leanprover-community/mathlib4/tags --jq '.[].name' |
  grep -E '^v[0-9]+\.[0-9]+\.[0-9]+$' | sort -V | tail -1)
printf '%s / %s\n' "$pinned" "$newest"

echo "== GitHub Actions (used / latest)"
grep -ho 'uses: [^ ]*@[^ ]*' .github/workflows/*.yml | sed 's/uses: //' | sort -u |
  while IFS=@ read -r action used; do
    repo=$(echo "$action" | cut -d/ -f1-2)
    printf '%-50s %s / %s\n' "$action" "$used" "$(latest "$repo")"
  done
