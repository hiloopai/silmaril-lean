#!/usr/bin/env bash
# Run both regression tables against the same source and selected repository checkout.
set -euo pipefail
if (( $# > 1 )); then
  echo "usage: $0 [silmaril-lean-checkout]" >&2
  exit 2
fi
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
cd -- "${1:-$here/../../..}"
capture=benchmarks/cerberus-elaboration/oracle/cast-narrow/core.sexp.gz
printf '%s  %s\n' \
  26f18e2163bb58d20af580fb059d2322345d0d355ad76a62eac9df05af6d4254 "$here/source.c" \
  18880c4e09f3e81dbcd4931d0022c5fbd612e4e53bb5079d08d2321e4a9e90f4 "$capture" |
  sha256sum --check --quiet

out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
inputs=(-1 0 37 255 256 300)

"${CC:-cc}" -m64 -std=c11 -O0 -Wall -Wextra -Werror "$here/reference.c" -o "$out/reference"
"$out/reference" "${inputs[@]}" > "$out/reference.tsv"

"${LAKE:-lake}" build --wfail +Silmaril.Compiler.C.Sem.C2Activation.Defs \
  +Silmaril.Project.CompilesTo.Probe.Defs +Silmaril.Cerberus.Core.Outcome.Defs >&2
"${LAKE:-lake}" env lean -DautoImplicit=false -DwarningAsError=true --run "$here/Probe.lean" \
  "$here/source.c" "$capture" "${inputs[@]}" > "$out/lean.tsv"

paste "$out/lean.tsv" "$out/reference.tsv" |
  awk -v agreement="$out/agreement.tsv" -v mismatch="$out/mismatch.tsv" -v count="${#inputs[@]}" '
    BEGIN { FS = OFS = "\t" }
    NF != 7 || $1 != $6 { exit 1 }
    {
      if (0 <= $1 && $1 <= 255)
        print $1, $2, $3, $4, $5, $7 > agreement
      else
        print $1, $2, $3, $4, $5, $7 > mismatch
      print $1, $2, $3, $4, $5, $7
    }
    END { if (NR != count) exit 1 }
  ' > "$out/results.tsv"

printf 'input\tloaded_i32\tc2\tcore_explorer\tcore_captured\treference_c\n'
cat "$out/results.tsv"
status=0
for table in agreement mismatch; do
  if diff -u "$here/expected-$table.tsv" "$out/$table.tsv"; then
    printf 'PASS %s regression\n' "$table"
  else
    status=1
  fi
done
exit "$status"
