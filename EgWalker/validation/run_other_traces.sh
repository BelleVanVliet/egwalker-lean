
#!/bin/sh
# Compare a prefix of A1, A2, or S1 against the authors' reference.
set -eu

cd "$(dirname "$0")/.."

DATASET="${1:-}"
case "$DATASET" in
  A1|A2|S1) ;;
  *)
    echo "Usage: MAX_EVENTS=200 sh validation/run_other_traces.sh A1|A2|S1"
    exit 2
    ;;
esac

MAX_EVENTS="${MAX_EVENTS:-200}"

case "$MAX_EVENTS" in
  ''|*[!0-9]*)
    echo "MAX_EVENTS must be a positive integer"
    exit 2
    ;;
esac

if [ "$MAX_EVENTS" -eq 0 ]; then
  echo "Full-trace tests are disabled in this script."
  exit 2
fi

TRACE="validation/data/$DATASET.json"
OUT="validation/generated/${DATASET}_prefix_${MAX_EVENTS}"
REF_DIR="validation/third_party/eg-walker-reference"

mkdir -p validation/data "$OUT"

# Download the selected published editing history.
if [ ! -f "$TRACE" ]; then
  echo "Downloading the authors' $DATASET dataset..."
  curl -fL --retry 2 --connect-timeout 20 \
    "https://raw.githubusercontent.com/josephg/egwalker-paper/master/datasets/$DATASET.json" \
    -o "$TRACE"
fi

# Reuse the official TypeScript implementation.
if [ ! -d "$REF_DIR/.git" ]; then
  echo "Fetching the official TypeScript reference..."
  python3 validation/fetch_sources.py
fi

if [ ! -f "$REF_DIR/dist/index.js" ] && \
   [ ! -f "$REF_DIR/dist/src/index.js" ]; then
  (
    cd "$REF_DIR"
    npm install
    npx tsc -p tsconfig.json
  )
fi

# Convert the dataset into individual events.
python3 validation/prepare_trace.py \
  "$TRACE" \
  --max-events "$MAX_EVENTS" \
  --out-dir "$OUT"

python3 - "$OUT/normalized.json" <<'PY'
import json
import sys

with open(sys.argv[1], encoding="utf-8") as file:
    data = json.load(file)

count = len(data["events"])

if count == 0:
    sys.exit("No complete transactions fit in this prefix.")

print(f"Testing {count} events.")
PY

echo ""
echo "========================================"
echo "[1/3] RUNNING AUTHORS' TYPESCRIPT"
echo "Dataset: $DATASET"
echo "========================================"

node validation/reference_runner.mjs \
  "$OUT/normalized.json" \
  "$OUT/reference.txt" \
  "$REF_DIR"

echo "TypeScript finished."

echo ""
echo "========================================"
echo "[2/3] RUNNING OUR LEAN 4 IMPLEMENTATION"
echo "Dataset: $DATASET"
echo "========================================"

lake env lean --run \
  "$OUT/C2ValidationMain.lean" \
  > "$OUT/lean.txt"

echo "Lean finished."

echo ""
echo "========================================"
echo "[3/3] COMPARING DOCUMENT CONTENTS"
echo "========================================"

python3 validation/compare_documents.py \
  "$OUT/reference.txt" \
  "$OUT/lean.txt"

echo ""
echo "PASS: $DATASET reference and Lean outputs match."
