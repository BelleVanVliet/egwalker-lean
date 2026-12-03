
#!/bin/sh
# Validate our Lean Eg-walker against the authors' TypeScript reference.
# Supported datasets: A1, A2, S1, C2.
# Default: at most 200 events, preserving complete transactions.

set -eu

# Move to the EgWalker project root.
cd "$(dirname "$0")/.."

DATASET="${1:-C2}"
MAX_EVENTS="${MAX_EVENTS:-200}"

# Validate dataset name.
case "$DATASET" in
  A1|A2|S1|C2) ;;
  *)
    echo "ERROR: Unknown dataset '$DATASET'"
    echo "Usage: MAX_EVENTS=200 sh validation/run_validation.sh A1|A2|S1|C2"
    exit 1
    ;;
esac

# Validate event limit.
case "$MAX_EVENTS" in
  ''|*[!0-9]*)
    echo "ERROR: MAX_EVENTS must be a positive integer."
    exit 1
    ;;
esac

if [ "$MAX_EVENTS" -eq 0 ]; then
  echo "ERROR: Full dataset validation is disabled in this script."
  echo "Use a positive event limit to avoid extremely long Lean runs."
  exit 1
fi

DATA_DIR="validation/data"
REF_DIR="validation/third_party/eg-walker-reference"
TRACE="$DATA_DIR/$DATASET.json"
OUT="validation/generated/${DATASET}_${MAX_EVENTS}"

mkdir -p "$DATA_DIR" "$OUT"

echo ""
echo "============================================"
echo "         EG-WALKER VALIDATION"
echo "============================================"
echo "Dataset:        $DATASET"
echo "Maximum events: $MAX_EVENTS"
echo "Reference:      Authors' TypeScript"
echo "Implementation: Our Lean 4"
echo "============================================"
echo ""

# --------------------------------------------
# 1. Obtain published dataset and reference
# --------------------------------------------

if [ ! -f "$TRACE" ]; then
  echo "Downloading official $DATASET dataset..."

  curl -fL --retry 2 \
    "https://raw.githubusercontent.com/josephg/egwalker-paper/master/datasets/$DATASET.json" \
    -o "$TRACE"
fi

if [ ! -f "$REF_DIR/package.json" ]; then
  echo "Downloading authors' TypeScript reference..."
  git clone --depth 1 \
    https://github.com/josephg/eg-walker-reference.git \
    "$REF_DIR"
fi

# Compile TypeScript if it hasn't been built yet.
if [ ! -f "$REF_DIR/dist/index.js" ] && \
   [ ! -f "$REF_DIR/dist/src/index.js" ]; then
  echo "Compiling authors' TypeScript reference..."
  (
    cd "$REF_DIR"
    npm install
    npx tsc -p tsconfig.json
  )
fi

# --------------------------------------------
# 2. Normalize the editing history
# --------------------------------------------

echo ""
echo "============================================"
echo "NORMALIZING $DATASET EDITING HISTORY"
echo "============================================"

python3 validation/prepare_trace.py \
  "$TRACE" \
  --max-events "$MAX_EVENTS" \
  --out-dir "$OUT"

# --------------------------------------------
# 3. Run authors' TypeScript implementation
# --------------------------------------------

echo ""
echo "============================================"
echo "[1/3] AUTHORS' TYPESCRIPT IMPLEMENTATION"
echo "============================================"
echo "Running official Eg-walker reference..."

node validation/reference_runner.mjs \
  "$OUT/normalized.json" \
  "$OUT/reference.txt" \
  "$REF_DIR"

echo "TypeScript reference finished."

# --------------------------------------------
# 4. Run our Lean implementation
# --------------------------------------------

echo ""
echo "============================================"
echo "[2/3] OUR LEAN 4 IMPLEMENTATION"
echo "============================================"
echo "Running executable Eg-walker replay..."

lake env lean --run \
  "$OUT/C2ValidationMain.lean" \
  > "$OUT/lean.txt"

echo "Lean replay finished."

echo "Running optimized (critical-version) Lean replay..."
sed -e 's/^import EgWalker.ReplayEngine$/import EgWalker.Optimized/' \
    -e 's/match replayEgWalker normalizedC2 with/match replayOpt normalizedC2 with/' \
  "$OUT/C2ValidationMain.lean" > "$OUT/OptValidationMain.lean"
lake env lean --run "$OUT/OptValidationMain.lean" > "$OUT/lean_opt.txt"
echo "Optimized Lean replay finished."

# --------------------------------------------
# 5. Compare final documents
# --------------------------------------------

echo ""
echo "============================================"
echo "[3/3] COMPARING TYPESCRIPT VS LEAN"
echo "============================================"

python3 validation/compare_documents.py \
  "$OUT/reference.txt" \
  "$OUT/lean.txt"
python3 validation/compare_documents.py \
  "$OUT/reference.txt" \
  "$OUT/lean_opt.txt"

echo ""
echo "============================================"
echo "PASS: $DATASET VALIDATION"
echo "Reference, basic Lean and optimized Lean produced identical text."
echo "============================================"
echo ""
echo "Results saved to: $OUT"
