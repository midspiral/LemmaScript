#!/bin/bash
# List the case studies that CI will test on a staging branch.
#
# On a PR from LemmaScript branch <b>, the case-study jobs clone
# <pinned>-<b> in place of the pinned branch when the case-study repo has
# one (see "Clone case study" in .github/workflows/ci.yml). This reports
# which case studies have such a branch.
#
#   .github/scripts/staging-branches.sh                 # for the current branch
#   .github/scripts/staging-branches.sh <branch>        # for the given LemmaScript branch
#   .github/scripts/staging-branches.sh --all           # every staging branch, for any LemmaScript branch
#   .github/scripts/staging-branches.sh --markdown      # emit a Markdown summary
#   .github/scripts/staging-branches.sh --github-check  # emit Markdown and publish a neutral GitHub Check Run
#
# With `gh` installed, each line also shows how far the staging branch is
# ahead of and behind its pinned branch.
set -euo pipefail
cd "$(dirname "$0")/../.."

all=false
markdown=false
github_check=false
branch=""
for arg in "$@"; do
  case "$arg" in
    --all) all=true ;;
    --markdown) markdown=true ;;
    --github-check) markdown=true; github_check=true ;;
    -h|--help)
      sed -n '2,16p' "$0" | sed 's/^# \{0,1\}//'
      exit 0
      ;;
    -*)
      echo "error: unknown option '$arg'" >&2
      exit 2
      ;;
    *)
      if [ -n "$branch" ]; then
        echo "error: unexpected argument '$arg'" >&2
        exit 2
      fi
      branch="$arg"
      ;;
  esac
done

if ! $all; then
  branch="${branch:-$(git branch --show-current)}"
  if [ -z "$branch" ]; then
    echo "error: not on a branch; pass one explicitly" >&2
    exit 2
  fi
  if [ "$branch" = "main" ]; then
    if ! $markdown; then
      echo "main always uses the pinned case-study branches."
    fi
    exit 0
  fi
fi

# The CI matrices are the source of truth: "<repo> <pinned branch> <backend>".
# Skip dynamic `self: true` entries whose branch is a GitHub Actions expression.
matrix=$(awk '
  /^  case-studies-dafny:/ { backend = "dafny" }
  /^  case-studies-lean:/  { backend = "lean" }
  /^  [a-z]/ && !/^  case-studies-/ { backend = "" }
  backend && /- repo:/  { repo = $3 }
  backend && /branch:/ && $2 !~ /^\$\{\{/ { print repo, $2, backend }
' .github/workflows/ci.yml)

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

# One ls-remote per repository, in parallel.
while read -r repo; do
  ( if heads=$(GIT_TERMINAL_PROMPT=0 git ls-remote --heads "https://github.com/$repo.git" 2>/dev/null); then
      echo "$heads" | sed 's#.*refs/heads/##' > "$tmp/$(echo "$repo" | tr / _)"
    else
      echo "$repo" >> "$tmp/unreachable"
    fi ) &
done < <(echo "$matrix" | awk '{ print $1 }' | sort -u)
wait

compare() {  # repo pinned staging -> "<ahead> <behind>"
  command -v gh >/dev/null || return 0
  gh api "repos/$1/compare/$2...$3" --jq '"\(.ahead_by) \(.behind_by)"' 2>/dev/null || true
}

publish_check_run() {  # title summary
  local title="$1" summary="$2"
  local token="${GITHUB_TOKEN:-${GH_TOKEN:-}}"
  local sha="${STAGING_CHECK_SHA:-${GITHUB_SHA:-}}"
  [ -n "$token" ] && [ -n "${GITHUB_REPOSITORY:-}" ] && [ -n "$sha" ] || return 0
  command -v gh >/dev/null || return 0
  if ! GH_TOKEN="$token" gh api --method POST "repos/$GITHUB_REPOSITORY/check-runs" \
    -f name="Staging branches" \
    -f head_sha="$sha" \
    -f status="completed" \
    -f conclusion="neutral" \
    -f "output[title]=$title" \
    -f "output[summary]=$summary" >/dev/null; then
    echo "Note: skipped publishing Staging branches check run" >&2
  fi
}

found=0
rows=()
short_names=()
# Group the backends of one (repo, pinned) pair onto one line.
while read -r repo pinned backends; do
  heads="$tmp/$(echo "$repo" | tr / _)"
  [ -s "$heads" ] || continue
  if $all; then
    candidates=$(grep "^$pinned-" "$heads" || true)
  else
    candidates=$(grep -Fx "$pinned-$branch" "$heads" || true)
  fi
  for staging in $candidates; do
    found=$((found + 1))
    diff_counts=$(compare "$repo" "$pinned" "$staging")
    if $markdown; then
      diff_cell="—"
      if [ -n "$diff_counts" ]; then
        read -r ahead behind <<< "$diff_counts"
        diff_cell="\`+$ahead / -$behind\`"
      fi
      rows+=("| [\`$repo\`](https://github.com/$repo) | \`$pinned\` | [\`$staging\`](https://github.com/$repo/compare/$pinned...$staging) | \`$backends\` | $diff_cell |")
      short_names+=("${repo#*/}")
    else
      diff_suffix=""
      if [ -n "$diff_counts" ]; then
        read -r ahead behind <<< "$diff_counts"
        diff_suffix="  (+$ahead / -$behind vs $pinned)"
      fi
      printf '%-45s %s -> %s  [%s]%s\n' "$repo" "$pinned" "$staging" "$backends" "$diff_suffix"
    fi
  done
done < <(echo "$matrix" | sort -u | awk '
  { key = $1 " " $2; if (key in b) b[key] = b[key] "," $3; else { b[key] = $3; order[++n] = key } }
  END { for (i = 1; i <= n; i++) print order[i], b[order[i]] }')

unreachable_count=0
if [ -s "$tmp/unreachable" ]; then
  unreachable_count=$(wc -l < "$tmp/unreachable" | tr -d ' ')
fi

if $markdown; then
  if $all; then
    heading="## Case-study staging branches (all)"
  else
    heading="## Case-study staging branches (\`$branch\`)"
  fi

  if [ "$found" -eq 0 ]; then
    title="No staging branches (all pinned)"
    if $all; then
      body="No staging branches."
    else
      body="No case study has a staging branch for \`$branch\`; CI uses the pinned branches."
    fi
  else
    noun="staging branches"
    [ "$found" -eq 1 ] && noun="staging branch"
    preview=""
    limit=4
    for i in "${!short_names[@]}"; do
      if [ "$i" -lt "$limit" ]; then
        preview="${preview:+$preview, }${short_names[$i]}"
      fi
    done
    if [ "$found" -gt "$limit" ]; then
      preview="$preview, +$((found - limit)) more"
    fi
    title="$found $noun: $preview"
    body=$(printf '%s\n' \
      "| Case study | Pinned | Staging branch | Backends | Diff |" \
      "|---|---|---|---|---|" \
      "${rows[@]}")
  fi

  summary=$(printf '%s\n\n%s\n' "$heading" "$body")
  if [ "$unreachable_count" -gt 0 ]; then
    title="$title ($unreachable_count unreachable)"
    unreach_list=$(sort "$tmp/unreachable" | sed 's/^/- `/' | sed 's/$/`/')
    summary=$(printf '%s\n\n<details><summary>Unreachable or private (%s)</summary>\n\n%s\n\n</details>\n' "$summary" "$unreachable_count" "$unreach_list")
  fi

  if $github_check; then
    publish_check_run "$title" "$summary"
  fi
  printf '%s\n' "$summary"
else
  if [ "$found" -eq 0 ]; then
    if $all; then echo "No staging branches."
    else echo "No case study has a staging branch for '$branch'; CI uses the pinned branches."
    fi
  fi
  if [ "$unreachable_count" -gt 0 ]; then
    echo
    echo "Could not list branches (private or unreachable):" >&2
    sed 's/^/  /' "$tmp/unreachable" >&2
  fi
fi
