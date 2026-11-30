#!/usr/bin/env bash
# Rebuild the pre-matrix Clang ELF from the native compiler manifest.
set -euo pipefail
out=$(realpath -- "$1")
cd "$(dirname "$0")/../.."
source_dir="$PWD/corpus/sqlite/upstream/sqlite-amalgamation-3540100"
mkdir -p "$out"
scratch=$(mktemp -d)
trap 'rm -r "$scratch"' EXIT
cp "$source_dir"/sqlite3.{c,h} "$scratch"
cd "$scratch"
sha256sum -c <<'HASHES'
0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52  sqlite3.c
d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c  sqlite3.h
HASHES
export SOURCE_DATE_EPOCH=1762128000 LC_ALL=C TZ=UTC
clang-19 -O2 -g0 "-ffile-prefix-map=$scratch=." -DSQLITE_THREADSAFE=1 -MMD -fPIC \
  -c sqlite3.c -o sqlite3.o
clang-19 -shared -Wl,-soname,libsqlite3.so.0 -o "$out/libsqlite3-clang-19.so" sqlite3.o -lm
(
  cd "$out"
  printf '%s  %s\n' 449086f493bd3058fdcefbf4319f00e386b73b269e00e72c3ec4d8a1a3b82ff1 \
    libsqlite3-clang-19.so | sha256sum -c -
)
