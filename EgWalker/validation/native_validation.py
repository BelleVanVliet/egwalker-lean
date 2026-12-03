#!/usr/bin/env python3
"""Bounded reference validation with the compiled Lean driver.

For each dataset and each event cap (ascending), this script:

1. normalizes the trace with prepare_trace.py, keeping complete transactions
   only. If no complete transaction fits the cap, it raises the cap to the
   smallest one that admits a transaction (binary search);
2. runs the authors' TypeScript reference (reference_runner.mjs);
3. runs the compiled Lean executables `egwalker-validate basic` and
   `egwalker-validate optmemo`, each under a hard time limit;
4. compares the reference with both Lean outputs byte for byte.

It stops increasing the cap for a dataset when a run exceeds the time limit
or the whole trace has been processed. Caps that add no complete
transaction are skipped.

Results are printed and written to validation/generated/native_results.json.
Build the driver first: `lake build egwalker-validate`.

Usage: python3 validation/native_validation.py [--timeout 300] [--caps 180,400,1000,2000] DATASET...
"""

import argparse
import hashlib
import json
import subprocess
import sys
import time
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DRIVER = ROOT / ".lake/build/bin/egwalker-validate"
REF_DIR = ROOT / "validation/third_party/eg-walker-reference"


def normalize(dataset, cap, out):
    r = subprocess.run(
        [sys.executable, "validation/prepare_trace.py", f"validation/data/{dataset}.json",
         "--max-events", str(cap), "--out-dir", str(out)],
        cwd=ROOT, capture_output=True, text=True)
    if r.returncode != 0:
        return None
    return json.loads((out / "normalization_report.json").read_text())


def smallest_cap(dataset, cap, out):
    """Smallest cap >= `cap` at which a complete transaction fits."""
    if normalize(dataset, cap, out):
        return cap
    lo, hi = cap, cap * 2
    while not normalize(dataset, hi, out):
        lo, hi = hi, hi * 2
        if hi > 10_000_000:
            return None
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if normalize(dataset, mid, out):
            hi = mid
        else:
            lo = mid
    normalize(dataset, hi, out)
    return hi


def timed(cmd, timeout):
    start = time.time()
    try:
        r = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, timeout=timeout)
        return r.returncode, time.time() - start
    except subprocess.TimeoutExpired:
        return "timeout", time.time() - start


def digest(path):
    data = path.read_bytes()
    return hashlib.sha256(data).hexdigest()[:16], len(data)


def ensure_reference():
    """Compile the TypeScript reference if needed (as run_validation.sh does)."""
    if (REF_DIR / "dist/index.js").exists() or (REF_DIR / "dist/src/index.js").exists():
        return
    if not (REF_DIR / "node_modules").exists():
        subprocess.run(["npm", "install"], cwd=REF_DIR, check=True)
    subprocess.run(["npx", "tsc", "-p", "tsconfig.json"], cwd=REF_DIR, check=True)


def main():
    ensure_reference()
    ap = argparse.ArgumentParser()
    ap.add_argument("datasets", nargs="+")
    ap.add_argument("--timeout", type=float, default=300)
    ap.add_argument("--caps", default="180,400,1000,2000,5000")
    ap.add_argument("--modes", default="basic,optmemo",
                    help="comma-separated driver modes (basic, opt, optfast, optmemo, fast)")
    args = ap.parse_args()
    caps = [int(c) for c in args.caps.split(",")]
    results = []
    for ds in args.datasets:
        last_events = -1
        for cap in caps:
            out = ROOT / f"validation/generated/native_{ds}_{cap}"
            out.mkdir(parents=True, exist_ok=True)
            eff = smallest_cap(ds, cap, out)
            if eff is None:
                print(f"{ds}: no complete transaction found"); break
            rep = json.loads((out / "normalization_report.json").read_text())
            if rep["events"] == last_events:
                print(f"{ds} cap {cap}: no new complete transaction; skipping"); continue
            last_events = rep["events"]
            ref_rc, ref_t = timed(["node", "validation/reference_runner.mjs", str(out / "normalized.json"),
                                   str(out / "reference.txt"), str(REF_DIR)], args.timeout)
            row = {"dataset": ds, "requestedCap": cap, "effectiveCap": eff,
                   "transactions": rep["transactions"], "events": rep["events"],
                   "truncated": rep["truncated"], "referenceSeconds": round(ref_t, 2)}
            stop = ref_rc != 0
            for mode in args.modes.split(","):
                rc, t = timed([str(DRIVER), mode, str(out / "normalized.json"), str(out / f"lean_{mode}.txt")],
                              args.timeout)
                row[f"{mode}Seconds"] = round(t, 2)
                if rc == 0 and ref_rc == 0:
                    a, b = (out / "reference.txt").read_bytes(), (out / f"lean_{mode}.txt").read_bytes()
                    row[f"{mode}Match"] = a == b
                    row["documentBytes"] = len(a)
                    row["documentSha256"] = digest(out / "reference.txt")[0]
                else:
                    row[f"{mode}Match"] = rc
                    stop = True
            results.append(row)
            print(json.dumps(row))
            if stop or not rep["truncated"]:
                break
    path = ROOT / "validation/generated/native_results.json"
    old = json.loads(path.read_text()) if path.exists() else []
    keys = {(r["dataset"], r["requestedCap"]) for r in results}
    merged = [r for r in old if (r["dataset"], r["requestedCap"]) not in keys] + results
    path.write_text(json.dumps(merged, indent=2))


if __name__ == "__main__":
    main()
