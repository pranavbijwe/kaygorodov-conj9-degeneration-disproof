#!/usr/bin/env bash
# One-command exact replay for the disproof of Conjecture 9 (conj:deg).
# Zero floating point: exact SymPy QQ verifier + standalone Lean 4.37.1.
set -euo pipefail
cd "$(dirname "$0")/.."
python3 -B verify/verify_conj9.py
lean lean/KaygorodovConj9Deg.lean
echo "REPLAY OK: exact Python+SymPy verifier and Lean 4.37.1 type-check passed."
