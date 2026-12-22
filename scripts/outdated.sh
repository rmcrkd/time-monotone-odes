#!/usr/bin/env bash
# Report what is behind the latest releases: tools, Python packages, Mathlib, CI actions.
# Read-only; it changes nothing. Needs uv, elan, curl and python3 (GitHub's public API, no login).
set -uo pipefail
cd "$(git rev-parse --show-toplevel)"
PATH="$HOME/.elan/bin:$PATH"

gh_get() { curl -sf "https://api.github.com/repos/$1"; }
field() { python3 -c "import json,sys; d=json.load(sys.stdin); print($1)" 2>/dev/null; }

# Latest release of a GitHub repository, or its newest tag when it publishes no releases.
latest() {
  local out
  out=$(gh_get "$1/releases/latest" | field "d['tag_name']") ||
    out=$(gh_get "$1/tags" | field "d[0]['name']") || out="?"
  echo "${out:-?}"
}

echo "== tools (installed / latest)"
printf 'uv     %s / %s\n' "$(uv --version | cut -d' ' -f2)" "$(latest astral-sh/uv)"
printf 'elan   %s / %s\n' "$(elan --version | cut -d' ' -f2)" "$(latest leanprover/elan)"

echo "== Python packages (only those behind)"
uv tree --outdated --depth 1 | grep latest || echo "all current"

echo "== Mathlib (pinned / latest release)"
pinned=$(sed -n 's/^rev = "\(.*\)"/\1/p' lean/lakefile.toml)
newest=$(gh_get "leanprover-community/mathlib4/tags?per_page=100" |
  field "'\n'.join(t['name'] for t in d)" | grep -E '^v[0-9]+\.[0-9]+\.[0-9]+$' | sort -V | tail -1)
printf '%s / %s\n' "$pinned" "$newest"

echo "== GitHub Actions (used / latest; MISSING: the version used does not exist)"
grep -ho 'uses: [^ ]*@[^ ]*' .github/workflows/*.yml | sed 's/uses: //' | sort -u |
  while IFS=@ read -r action used; do
    repo=$(echo "$action" | cut -d/ -f1-2)
    if gh_get "$repo/git/ref/tags/$used" >/dev/null || gh_get "$repo/git/ref/heads/$used" >/dev/null
    then ok=""; else ok="  MISSING"; fi
    printf '%-50s %s / %s%s\n' "$action" "$used" "$(latest "$repo")" "$ok"
  done
