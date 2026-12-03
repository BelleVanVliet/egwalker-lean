#!/bin/sh
# Run the existing Lean implementation without modifying the Lean repository.
set -eu
cd "$(dirname "$0")"

DATASET="${1:-C2}"
MAX_EVENTS="${MAX_EVENTS:-2000}"
case "$DATASET" in C2|S1|A1|A2) ;; *) echo 'Choose C2, S1, A1, A2' >&2; exit 2;; esac
case "$MAX_EVENTS" in ''|*[!0-9]*) echo 'MAX_EVENTS must be a positive integer' >&2; exit 2;; esac
[ "$MAX_EVENTS" -gt 0 ] || { echo 'MAX_EVENTS must be > 0' >&2; exit 2; }

# Explicit override is recommended if the folders are not siblings.
# Examples: EGWALKER_DIR=/absolute/path/EgWalker sh setup_replays.sh A2
if [ -n "${EGWALKER_DIR:-}" ]; then
  LEAN_ROOT="$EGWALKER_DIR"
else
  LEAN_ROOT=''
  for candidate in ../EgWalker ./EgWalker; do
    if [ -f "$candidate/EgWalker/ReplayTrace.lean" ]; then
      LEAN_ROOT="$candidate"
      break
    fi
  done
fi
if [ -z "$LEAN_ROOT" ] || [ ! -f "$LEAN_ROOT/EgWalker/ReplayTrace.lean" ]; then
  echo 'Could not find your EXISTING EgWalker Lean folder (EgWalker/ReplayTrace.lean).' >&2
  echo 'Specify its exact path, for example:' >&2
  echo '  EGWALKER_DIR="/path/to/EgWalker" MAX_EVENTS=2000 sh setup_replays.sh A2' >&2
  echo 'No files in your Lean project have been changed.' >&2
  exit 1
fi
LEAN_ROOT="$(cd "$LEAN_ROOT" && pwd)"
echo "Using existing Lean project (read-only): $LEAN_ROOT"

OUT="$(pwd)/generated/${DATASET}_${MAX_EVENTS}"
DATA="$(pwd)/data/${DATASET}.json"
REFERENCE="$(pwd)/third_party/eg-walker-reference"
mkdir -p "$(pwd)/data" "$OUT" "$(pwd)/third_party"

# Reuse existing files from the Lean project only when present. They are read, not modified.
if [ ! -f "$DATA" ] && [ -f "$LEAN_ROOT/validation/data/$DATASET.json" ]; then
  DATA="$LEAN_ROOT/validation/data/$DATASET.json"
fi
if [ ! -f "$DATA" ]; then
  echo "Downloading published $DATASET history into playground/data..."
  curl -fL --retry 2     "https://raw.githubusercontent.com/josephg/egwalker-paper/master/datasets/$DATASET.json"     -o "$DATA"
fi
if [ -d "$LEAN_ROOT/validation/third_party/eg-walker-reference" ]; then
  REFERENCE="$LEAN_ROOT/validation/third_party/eg-walker-reference"
fi
if [ ! -d "$REFERENCE" ]; then
  echo 'Cloning the authors reference into playground/third_party...'
  git clone --depth 1 https://github.com/josephg/eg-walker-reference.git "$REFERENCE"
fi
if [ ! -f "$REFERENCE/dist/index.js" ] && [ ! -f "$REFERENCE/dist/src/index.js" ]; then
  echo 'Compiling the TypeScript reference (in its own checkout)...'
  (cd "$REFERENCE" && npm install && npx tsc -p tsconfig.json)
fi

echo "Preparing up to $MAX_EVENTS events for $DATASET (partial transaction permitted)..."
python3 scripts/prepare_trace.py "$DATA" --max-events "$MAX_EVENTS" --allow-partial-transaction --out-dir "$OUT"

echo 'Running authors TypeScript reference for the final document comparison...'
node scripts/reference_runner.mjs "$OUT/normalized.json" "$OUT/reference.txt" "$REFERENCE"

echo 'Generating animation frames from your EXISTING Lean 4 implementation...'
python3 scripts/export_trace.py "$OUT/normalized.json"   --lean-root "$LEAN_ROOT"   --dataset "$DATASET"   --out "static/$(printf %s "$DATASET" | tr '[:upper:]' '[:lower:]')_replay.json"   --reference "$OUT/reference.txt"

echo "PASS: $DATASET animation generated from Lean and final result matched TypeScript."
echo 'Start python3 server.py, then select the dataset.'
