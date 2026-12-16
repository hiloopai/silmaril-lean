#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

if (( $# )); then
  echo "Set ARCHIVE_REFLECTION or ARCHIVE_BSDTAR in the environment. No arguments are accepted." >&2
  exit 2
fi
reflection=${ARCHIVE_REFLECTION-0}
bsdtar=${ARCHIVE_BSDTAR-0}
if [[ ! $reflection =~ ^[01]$ || ! $bsdtar =~ ^[01]$ ]]; then
  echo "ARCHIVE_REFLECTION and ARCHIVE_BSDTAR each accept only 0 or 1." >&2
  exit 2
fi

targets=(+Silmaril.Formats.Compression.Gzip.Wire.Examples +Silmaril.Formats.Zip.Examples)
if [[ $reflection == 1 ]]; then
  targets+=(+Silmaril.Prelude.PointerMeta.Full +Silmaril.Prelude.CReflect.Projection
            +Silmaril.Prelude.CUnion.Thms)
fi
args=()
if [[ $bsdtar == 1 ]]; then
  args+=(--bsdtar)
fi

echo "Archive suite using ARCHIVE_REFLECTION=$reflection ARCHIVE_BSDTAR=$bsdtar"
pin=$(<lean-toolchain)
version=$(lake env lean --version)
if [[ $version != *"${pin##*:},"* ]]; then
  echo "Expected $pin, found $version" >&2
  exit 1
fi
echo "$version"
python3 -I scripts/archive-wire/fixtures.py "${args[@]}"
lake build --wfail "${targets[@]}"

tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
if [[ $reflection == 1 ]]; then
  python3 -I scripts/archive-wire/reflection.py > "$tmp/ArchiveReflection.lean"
  awk '1; NR == 1 { print "import all ArchiveReflection" }' \
    scripts/archive-wire/Axioms.lean > "$tmp/ArchiveAudit.lean"
else
  cp scripts/archive-wire/Axioms.lean "$tmp/ArchiveAudit.lean"
fi

lake env bash -euc '
  cd "$1"
  export LEAN_PATH="$PWD:$LEAN_PATH"
  if [[ $2 == 1 ]]; then
    lean -DautoImplicit=false -DwarningAsError=true -o ArchiveReflection.olean ArchiveReflection.lean
  fi
  lean -DautoImplicit=false -DwarningAsError=true -o ArchiveAudit.olean ArchiveAudit.lean
  leanchecker --fresh -v ArchiveAudit
' _ "$tmp" "$reflection"

python3 -I scripts/archive-wire/count.py
echo "Archive suite passed"
