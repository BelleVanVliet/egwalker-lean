#!/bin/sh
# Run from the project checkout on a machine with Lean v4.35.0 and Lake.
# Source-level checks first; then exactly one complete incremental Lake build.
set -eu
cd "$(dirname "$0")"
python3 validation/check_project.py
python3 validation/check_refactor.py
python3 -m unittest discover -s validation -p 'test_*.py'
lake build
lake exe egwalker
printf '\nPASS: Lean build and baseline executable regression suite completed.\n'
