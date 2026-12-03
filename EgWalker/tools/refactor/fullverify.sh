#!/bin/sh
# usage: fullverify.sh <tag>   (run from the Lake project dir; logs go to $LOGDIR)
# Deletes .lake/build first, so the build is from scratch.
L=${LOGDIR:-${TMPDIR:-/tmp}/egwalker-verify-logs}; mkdir -p "$L"
T=$1
rm -rf .lake/build
s=$(date +%s); lake build > $L/${T}_build.log 2>&1; echo "lake build exit $? ($(( $(date +%s)-s ))s) $(tail -1 $L/${T}_build.log)"
echo "warnings: $(grep -c '^warning' $L/${T}_build.log)"
lake build EgWalker > $L/${T}_buildlib.log 2>&1; echo "lake build EgWalker exit $? $(tail -1 $L/${T}_buildlib.log)"
lake build egwalker-validate > $L/${T}_buildval.log 2>&1; echo "lake build egwalker-validate exit $? $(tail -1 $L/${T}_buildval.log)"
lake exe egwalker > $L/${T}_exe.log 2>&1; echo "lake exe egwalker exit $? PASS=$(grep -c '^PASS' $L/${T}_exe.log) FAIL=$(grep -c 'FAIL' $L/${T}_exe.log)"
lake env lean validation/AxiomCheck.lean > $L/${T}_axiom.log 2>&1; echo "AxiomCheck exit $? theorems=$(grep -c 'depends on axioms' $L/${T}_axiom.log) sorryAx=$(grep -c sorryAx $L/${T}_axiom.log) nonstd=$(tr '\n' ' ' < $L/${T}_axiom.log | grep -o 'axioms: \[[^]]*\]' | tr -d ' ' | sort -u | tr '\n' ' ')"
sh verify_refactor.sh > $L/${T}_verify.log 2>&1; echo "verify_refactor.sh exit $? $(tail -1 $L/${T}_verify.log)"
n=0; ok=0; for f in validation/spec_check/*.lean validation/optimization/*.lean validation/native/ValidationDriver.lean; do n=$((n+1)); lake env lean $f >/dev/null 2>&1 && ok=$((ok+1)) || echo "  validation FAIL $f"; done; echo "validation programs elaborate: $ok/$n"
