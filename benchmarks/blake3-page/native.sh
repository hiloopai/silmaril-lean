#!/bin/sh
# Build and run the compiled page benchmark; run from the repository root.
#
# The executable is declared in a temporary copy of `lakefile.toml` (passed with `lake -f`), so
# the repository's build configuration is unchanged. It links `Silmaril.Crypto.Blake3.Page.Thms`
# and its imports, including the Mathlib modules that `Silmaril.Crypto.Word` imports.
#
#   sh benchmarks/blake3-page/native.sh [COUNT] [PAGES] [RUNS] > native.csv
set -eu
count=${1:-2000}
pages=${2:-8}
runs=${3:-3}
scratch=$(mktemp -d "${TMPDIR:-/tmp}/blake3-page.XXXXXX")
trap 'rm -rf "$scratch"' EXIT
config="$scratch/lakefile.toml"
cat lakefile.toml - > "$config" <<'TOML'

[[lean_exe]]
name = "blake3-page-bench"
root = "Native"
srcDir = "benchmarks/blake3-page"
TOML
lake -d . -f "$config" build blake3-page-bench >&2
for _ in $(seq "$runs"); do
  .lake/build/bin/blake3-page-bench "$count" "$pages"
done
