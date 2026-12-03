#!/bin/sh
# Run the compiled command-line tool on every example event graph and compare
# with examples/expected.txt. Run from the Lake project root:
#   lake build egwalker-validate && sh examples/run_examples.sh [mode ...]
# Modes default to: basic optmemo fast (see validation/native/ValidationDriver.lean).
set -u
cd "$(dirname "$0")/.."
BIN=.lake/build/bin/egwalker-validate
[ -x "$BIN" ] || { echo "missing $BIN: run 'lake build egwalker-validate' first" >&2; exit 2; }
MODES=${*:-basic optmemo fast}
TMP=$(mktemp -d) || exit 2
trap 'rm -rf "$TMP"' EXIT
pass=0; fail=0
while read -r file expect; do
  case "$file" in ''|'#'*) continue;; esac
  for mode in $MODES; do
    rm -f "$TMP/out.txt"
    "$BIN" "$mode" "examples/$file" "$TMP/out.txt" 2>/dev/null; rc=$?
    case "$expect" in
      reject) if [ $rc -eq 1 ] && [ ! -e "$TMP/out.txt" ]; then ok=1; got="rejected"; else ok=0; got="exit $rc"; fi ;;
      ok:*)   want=${expect#ok:}   # 'read' puts the rest of the line, spaces included, in $expect
              if [ $rc -eq 0 ] && [ "$(cat "$TMP/out.txt")" = "$want" ]; then ok=1; else ok=0; fi
              got="\"$(cat "$TMP/out.txt" 2>/dev/null)\" (exit $rc)" ;;
    esac
    if [ $ok -eq 1 ]; then pass=$((pass+1)); printf 'PASS %-34s %-8s %s\n' "$file" "$mode" "$got"
    else fail=$((fail+1)); printf 'FAIL %-34s %-8s got %s, expected %s\n' "$file" "$mode" "$got" "$expect"; fi
  done
done < examples/expected.txt
echo "$pass passed, $fail failed"
[ $fail -eq 0 ]
