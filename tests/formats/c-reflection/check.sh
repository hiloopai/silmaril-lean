#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."
if (( $# != 1 )) || [[ $1 != --lean && $1 != --pinned ]]; then
  echo "usage: $0 --lean | --pinned" >&2
  exit 2
fi

lake build --wfail +Silmaril.Prelude.{ByteStruct,CUnion,CEnum,LibC,CReflect,PointerMeta}.Axioms \
  +Silmaril.Prelude.{LayoutTree.Normal.Family,Pointer.Representation} \
  +Silmaril.Formats.Sqlite.{ABI.Reflection.Thms,ExtensionABI.Reflection.Thms,File.Header.Reflect.Pointers} \
  +Silmaril.Formats.Sqlite.{Record.Row,File.Image.Blob,PageTree.Blob}.Axioms \
  +Silmaril.Elf.CAbi.Header.Reflect.Pointers \
  +Silmaril.Formats.{Compression.Gzip.Wire.Defs,Compression.Zlib.Native.Defs,Tar.Wire.Defs,Zip.Defs}

tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
src=tests/formats/c-reflection
(
  export LEAN_PATH="$tmp${LEAN_PATH:+:$LEAN_PATH}"
  for m in ReflectFixture ReflectImports ReflectFormats ReflectAudit; do
    lake env lean -DwarningAsError=true -R "$src" -o "$tmp/$m.olean" "$src/$m.lean"
    SILMARIL_REPLAY_MODULE="$m" lake env lean -DwarningAsError=true tools/compiler-explorer/Replay.lean
  done
  if [[ $1 == --pinned ]]; then
    lake env leanchecker --fresh ReflectAudit
  fi
)

if [[ $1 == --pinned ]]; then
  tests/formats/object-layout/check.sh --pinned
  tests/formats/c-struct/check.sh
  scripts/libc-layout/check-reflection.sh
  tests/formats/header-reflection/check.sh "$(gcc -print-file-name=libsqlite3.so)"
  tests/formats/tar/check.sh
  tests/zlib/check.sh
  ARCHIVE_REFLECTION=1 scripts/archive-wire/check.sh
  python3 -I tests/formats/sqlite-record-images/check.py
fi
