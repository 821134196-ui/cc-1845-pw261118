#!/usr/bin/env bash
# One-command offline verification for CursorDelivery:
#   1. build the library and the cursor_delivery executable;
#   2. run the 46-check acceptance suite (million-event cache, two-reader
#      interleaving, reopen round trip, 200k-action LCG stress).
# The script uses only the pinned Lean 4.19.0 toolchain and core library;
# the package has no external dependencies (see lake-manifest.json).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."

echo "==> lake build"
lake build

echo "==> lake exe cursor_delivery"
lake exe cursor_delivery
