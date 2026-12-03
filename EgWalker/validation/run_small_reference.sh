
#!/bin/sh
# Compare the same tiny, concurrent editing trace in the authors' reference and Lean.
# Run from any directory; requires network on first run, Node, npm, Lean/Lake.
set -eu
cd "$(dirname "$0")/.."

REF_DIR=validation/third_party/eg-walker-reference
FIXTURE=validation/fixtures/synthetic_trace.json
OUT=validation/generated/small_reference
mkdir -p "$OUT"

if [ ! -d "$REF_DIR/.git" ]; then
  echo 'Official reference is missing: fetching the reference and C2 data.'
  python3 validation/fetch_sources.py
fi

python3 validation/prepare_trace.py "$FIXTURE" --out-dir "$OUT"

# Install and compile the published TypeScript reference if needed.
if [ ! -f "$REF_DIR/dist/index.js" ] && [ ! -f "$REF_DIR/dist/src/index.js" ]; then
  (cd "$REF_DIR" && npm install && npx tsc -p tsconfig.json)
fi

node validation/reference_runner.mjs "$OUT/normalized.json" "$OUT/reference.txt" "$REF_DIR"
python3 validation/check_expected.py "$FIXTURE" "$OUT/reference.txt"
lake env lean --run "$OUT/C2ValidationMain.lean" > "$OUT/lean.txt"
python3 validation/compare_documents.py "$OUT/reference.txt" "$OUT/lean.txt"
python3 validation/check_expected.py "$FIXTURE" "$OUT/lean.txt"
echo 'PASS small fixture: official reference, Lean replay, and published-style fixture expectation agree.'
