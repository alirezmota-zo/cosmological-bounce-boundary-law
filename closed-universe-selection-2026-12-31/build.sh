#!/bin/sh
set -eu
cd "$(dirname "$0")"
ROOT="${LEAN_ROOT:-$HOME/Documents/Codex/2026-12-21/i-want-you-to-solve-the/work/lean434}"
ML="${MATHLIB_DIR:-$ROOT/mathlib}"
LEAN="${LEAN_BIN:-$ROOT/lean-4.34.1-darwin_aarch64/bin/lean}"
test -d "$ML/.lake/build/lib/lean/Mathlib"
export LEAN_PATH="$(printf '%s:' "$ML"/.lake/packages/*/.lake/build/lib/lean)"$ML/.lake/build/lib/lean
export LEAN_NUM_THREADS=1
"$LEAN" --version
"$LEAN" Rigidity.lean
