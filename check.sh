#!/bin/sh
# Copyright (c) 2026 dIHlHIb. MIT.
set -eu
cd "$(dirname "$0")"
LC_ALL=C
CC=cc
export LC_ALL CC
# LEAN can name a wrapper which takes the same arguments as lean.
run() { "${LEAN:-lean}" -j1 "$@"; }
tmp=./.check-$$
mkdir "$tmp"
trap 'rm -f "$tmp/out" "$tmp/Mutant.lean" "$tmp/clean.lean"; rmdir "$tmp"' EXIT
trap 'exit 1' HUP INT TERM
fail() { echo "$*" >&2; exit 1; }
run --version > "$tmp/out"
grep -F 'version 4.19.0,' "$tmp/out" || fail 'Expected Lean 4.19.0'
for src in lean/*.lean; do
  if grep -En '(^|[^[:alnum:]_])(sorry|sorryAx|admit|axiom|unsafe|implemented_by|native_decide|extern|macro|notation|syntax|elab|opaque|partial|run_tac)([^[:alnum:]_]|$)' "$src"; then
    fail "Forbidden token in $src"
  fi
  test "$(grep -c '^import ' "$src")" = 1 && grep -qx 'import Std' "$src" || fail "Import in $src"
  cp "$src" "$tmp/clean.lean"
  run "$tmp/clean.lean" > "$tmp/out" 2>&1 || { cat "$tmp/out"; fail "$src"; }
  cat "$tmp/out"
  # Check the expected number of reports and every name in every list.
  awk -v n="$(grep -c '^#print axioms ' "$src")" '
    /does not depend on any axioms$/ { count++; next }
    /depends on axioms:/ {
      count++
      if ($0 !~ /depends on axioms: \[[^]]+\]$/) exit 1
      sub(/^.*\[/,""); sub(/\]$/,"")
      k = split($0,a,", ")
      for (i=1;i<=k;i++)
        if (a[i]!="propext" && a[i]!="Quot.sound" && a[i]!="Classical.choice") exit 1
      next
    }
    /error:|warning:|axiom/ {exit 1}
    END {if (!n || count!=n) exit 1}
  ' "$tmp/out" || fail "Unexpected diagnostics in $src"
done

# Replace one statement line. Require a proof error in the specified lines.
mutate() {
  file=lean/$1.lean
  pattern=$2
  change=$3
  span=$4
  first=$(sed -n "/$pattern/=" "$file")
  test -n "$first" || fail "Missing statement $pattern"
  sed "${first}s/$pattern/$change/" "$file" > "$tmp/Mutant.lean"
  if cmp -s "$file" "$tmp/Mutant.lean"; then fail 'Unchanged mutant'; fi
  if run "$tmp/Mutant.lean" > "$tmp/out" 2>&1; then fail "Accepted $change"; fi
  awk -F: -v a="$first" -v b="$((first+span))" '
    /Mutant.lean:[0-9]+:[0-9]+: error:/ && $2>=a && $2<=b { found=1 }
    END {exit !found}
  ' "$tmp/out" || { cat "$tmp/out"; fail "No local proof failure for $change"; }
  echo "Rejected $change"
}
mutate Cap '(s\*t))+4\*(t\*t))\*peak xs := by' '(s*t))+3*(t*t))*peak xs := by' 34
mutate Witness 'Result 12 359878116' 'Result 12 359878117' 4
mutate Cap 'RowDigits 65 444444438' 'RowDigits 65 444444439' 2
echo PASS
