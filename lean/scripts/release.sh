#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
test "$(cat lean-toolchain)" = "leanprover/lean4:v4.28.0"
grep -Fxq 'rev = "v4.28.0"' lakefile.toml
grep -Fxq 'warningAsError = true' lakefile.toml
shopt -s globstar
if grep -nE '\b(sorry|admit|axiom)\b' Speyer/**/*.lean Speyer.lean Checks.lean; then
  exit 1
else
  test "$?" -eq 1
fi
lake build
lake env lean -DwarningAsError=true Checks.lean
