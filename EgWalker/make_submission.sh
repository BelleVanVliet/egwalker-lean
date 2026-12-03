#!/bin/sh
# Build the submission archive dist/EgWalker-submission.zip from the committed tree (HEAD).
# Only tracked files are archived, so build artifacts (.lake/, dist/) and logs are
# never included. The two exclusions below are a safeguard: those large files from
# the interpreted validation driver are no longer tracked (they were removed from
# history). `MAX_EVENTS=n sh validation/run_validation.sh C2` regenerates the
# equivalent files under validation/generated/C2_<n>/.
# Check the result with: unzip dist/EgWalker-submission.zip && cd EgWalker && lake build
set -e
cd "$(dirname "$0")"
mkdir -p dist
root=$(git rev-parse --show-toplevel)
prefix=$(git rev-parse --show-prefix)
( cd "$root" && git archive --format=zip --prefix=EgWalker/ -o "$OLDPWD/dist/EgWalker-submission.zip" \
    "HEAD:${prefix%/}" -- . \
    ':(exclude)validation/generated/normalized.json' \
    ':(exclude)validation/generated/C2ValidationMain.lean' )
echo "wrote dist/EgWalker-submission.zip ($(git rev-parse --short HEAD))"
