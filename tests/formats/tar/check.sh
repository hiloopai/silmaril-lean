#!/usr/bin/env bash
set -euo pipefail

if (( $# != 0 )); then
  echo "usage: $0 (optional TAR_FIXTURES_DIR)" >&2
  exit 2
fi
export LC_ALL=C
unset TAR_OPTIONS
fixtures=${TAR_FIXTURES_DIR:-}
if [[ -n "$fixtures" ]]; then
  fixtures=$(realpath -e -- "$fixtures")
fi
dir=$(mktemp -d)
dir=$(realpath -- "$dir")
trap 'rm -rf -- "$dir"' EXIT
cd "$(dirname "$0")/../../.."

(
  cd "$dir"
  fetch() {
    if [[ -n "$fixtures" ]]; then
      cp -- "$fixtures/$1" "$1"
    else
      curl -fsSL --proto '=https' --proto-redir '=https' --retry 3 "$2/$1" -o "$1"
    fi
  }
  go=https://raw.githubusercontent.com/golang/go/go1.23.0/src/archive/tar/testdata
  fetch tar-1.35.tar.xz https://ftp.gnu.org/gnu/tar
  fetch sparse-formats.tar "$go"
  fetch star.tar "$go"
  sha256sum --check --strict <<'PINS'
4d62ff37342ec7aed748535323930c7cf94acf71c3591882b26a7ea50f3edc16  tar-1.35.tar.xz
3dfc8596ba248ba48e18fc2c635753d033bfe8987d34121cea69a4a3a8e2ef40  sparse-formats.tar
a178aeda2cd08b0f738b53120ebd9c27767546736e03ca47516c80ceec1d299c  star.tar
PINS
  tar -xJOf tar-1.35.tar.xz tar-1.35/src/tar.h > src.h
  echo "3b726348044f4abd16efdc6fc492160fbfe1a263d1add46edb4fd52c2f767037  src.h" | sha256sum --check --strict
  sed '/^enum archive_format$/,/^union block$/ { /^union block$/!d; }' src.h > tar.h

  mkdir dir
  ustar=dir/$(printf 'a%.0s' {1..100})
  pax=$(printf 'b%.0s' {1..120})
  printf data > file
  cp file "$ustar"
  cp file "$pax"
  make_tar() {
    tar -cb 1 --numeric-owner --group=0 --mtime=@0 "$@"
  }
  make_tar --format=v7 --owner=0 --mode=0000 -f v7.tar file
  make_tar --format=ustar --owner=0 --mode=7777 -f ustar.tar "$ustar"
  make_tar --format=gnu --owner=2097410 -f gnu.tar file
  make_tar --format=gnu --owner=0 -f long.tar "$pax"
  make_tar --format=pax --owner=0 --pax-option=delete=atime,delete=ctime -f pax.tar "$pax"
)

lake build --wfail +Silmaril.Formats.Tar.Wire.Examples +Silmaril.Formats.Tar.Thms
lake env lean -DwarningAsError=true tests/formats/tar/Axioms.lean
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/formats/tar/Archives.lean "$dir"

clang="$(lean --print-prefix)/bin/clang"
for target in 64 32 win; do
  c="$dir/$target.c"
  lake env lean -DwarningAsError=true --run tests/formats/tar/Compare.lean "$target" > "$c"
  test "$(grep -c '^_Static_assert' "$c")" -eq 172
  opts=(-std=c11 -Werror -fsyntax-only -include "$dir/tar.h" "$c")
  if [[ $target == win ]]; then
    "$clang" --target=x86_64-w64-windows-gnu "${opts[@]}"
  else
    gcc -m"$target" "${opts[@]}"
    "$clang" -m"$target" "${opts[@]}"
  fi
done
echo "172 checks passed on each of five compiler/target combinations"

lake env leanchecker --fresh Silmaril.Formats.Tar.Wire.Examples
echo "Tar checks and fresh kernel replay passed"
