#!/usr/bin/env bash
# Run the production and known-bad-runtime regressions against the exact same source.
set -euo pipefail
# The evidence suite builds this same target list together with the exporter.
field_cast_targets=(
  +Silmaril.Compiler.C.Sem.C2Activation.Defs
  +Silmaril.Project.CompilesTo.Probe.Defs
  +Silmaril.Cerberus.Core.Outcome.Defs
)

field_cast_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)

# Isolate scratch files and the EXIT trap from the calling suite.
check_field_cast() (
  here=$field_cast_dir
  capture=benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz
  historical_runtime=Silmaril/Compiler/Core/ParameterCallReturn/Defs.lean
  printf '%s  %s\n' \
    26f18e2163bb58d20af580fb059d2322345d0d355ad76a62eac9df05af6d4254 "$here/source.c" \
    c77bdc3e8b80fb2a7e8da3a4d1812789a0b7d40f7bd358a598182c7c7964e9cd "$here/reference.c" \
    16a5fe65ed7b2eb7c183d06bf6971a9bfc96c4e4bfb4c2db948fb6d9ea53c779 "$historical_runtime" \
    18880c4e09f3e81dbcd4931d0022c5fbd612e4e53bb5079d08d2321e4a9e90f4 "$capture" |
    sha256sum --check --quiet

  out=$(mktemp -d)
  trap 'rm -rf "$out"' EXIT
  inputs=(-1 0 37 255 256 300)

  "${CC:-cc}" -m64 -std=c11 -O0 -Wall -Wextra -Werror "$here/reference.c" -o "$out/reference"
  "$out/reference" "${inputs[@]}" > "$out/reference.tsv"

  "${LAKE:-lake}" env lean -DautoImplicit=false -DwarningAsError=true --run "$here/Probe.lean" \
    "$here/source.c" "$capture" "${inputs[@]}" > "$out/lean.tsv"

  paste "$out/lean.tsv" "$out/reference.tsv" |
    awk -v agreement="$out/agreement.tsv" -v historical="$out/known-bad-runtime.tsv" -v count="${#inputs[@]}" '
      BEGIN { FS = OFS = "\t" }
      NF != 8 || $1 != $7 { exit 1 }
      {
        print $1, $2, $3, $4, $5, $8 > agreement
        print $1, $2, $3, $6, $5, $8 > historical
        print $1, $2, $3, $4, $5, $8, $6
      }
      END { if (NR != count) exit 1 }
    ' > "$out/results.tsv"

  printf 'input\tloaded_i32\tc2\tcore_explorer\tcore_captured\treference_c\tcore_known_bad\n'
  cat "$out/results.tsv"
  status=0
  for table in agreement known-bad-runtime; do
    if diff -u "$here/expected-$table.tsv" "$out/$table.tsv"; then
      printf 'PASS %s regression\n' "$table"
    else
      status=1
    fi
  done
  exit "$status"
)

if [[ ${BASH_SOURCE[0]} == "$0" ]]; then
  if (( $# > 1 )); then
    echo "usage: $0 [silmaril-lean-checkout]" >&2
    exit 2
  fi
  cd -- "${1:-$field_cast_dir/../../..}"
  "${LAKE:-lake}" build --wfail "${field_cast_targets[@]}" >&2
  check_field_cast
fi
