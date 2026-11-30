#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --clang ) ]]; then
  printf 'usage: %s [--clang]\n' "$0" >&2
  exit 2
fi

corpus=corpus/variants/sqlite/3.54.1/default/x86_64
sha256sum -c <<EOF_HASH
fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8  $corpus/O2/unstripped/libsqlite3.so
2b814a220b3efbee1e00954ff6dc8e932e49297aeca0b9edce95d7bc5d7517a6  $corpus/Og/unstripped/libsqlite3.so
0b067388f3f4f5c644dbebd9b832ec18b16fcfa0e857b0b7fa558fb3549bd4f4  $corpus/O0/unstripped/libsqlite3.so
EOF_HASH

readelf -Ws "$corpus/O2/unstripped/libsqlite3.so" | awk '
  $NF == "sqlite3Get4byte" || $NF == "sqlite3Put4byte" {print; found = 1}
  END {if (found) exit 1; print "Pinned GCC -O2: neither target has a standalone symbol"}
'
lake build --wfail +Silmaril.Elf.Corpus.SqliteBufferLeaves.Audit

if [[ $# -eq 1 ]]; then
  source=corpus/sqlite/upstream/sqlite-amalgamation-3540100
  sha256sum -c <<EOF_HASH
0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52  $source/sqlite3.c
d6c84557261893439b341d2e6c35187ae3ea24fbfd843ad94616f72d89242b8c  $source/sqlite3.h
EOF_HASH
  work="$PWD/.lake/sqlite-buffer-leaves"
  mkdir -p "$work/source" "$work/clang-O2-no-inline"
  cp "$source"/sqlite3.{c,h} "$work/source/"
  (
    cd "$work/clang-O2-no-inline"
    export LC_ALL=C TZ=UTC SOURCE_DATE_EPOCH=0
    clang-19 -O2 -fno-inline -m64 -march=x86-64 -mtune=generic -fPIC -fno-lto -pthread \
      -g -gdwarf-4 "-ffile-prefix-map=$work=." "-fdebug-prefix-map=$work=." \
      -DSQLITE_THREADSAFE=1 -DSQLITE_OMIT_LOAD_EXTENSION=1 -DSQLITE_MAX_MMAP_SIZE=0 \
      -DSQLITE_DEFAULT_MMAP_SIZE=0 -c ../source/sqlite3.c -o sqlite3.o
    clang-19 -m64 -fno-lto -pthread -fuse-ld=bfd -shared \
      -Wl,--as-needed,--build-id=sha1,-soname,libsqlite3.so.0 -o libsqlite3.so sqlite3.o -lm
    sha256sum -c <<'EOF_HASH'
e5493c5b92878fda924f3ef0c2fb9b10c19941aa2721f887388857e7894035b4  libsqlite3.so
EOF_HASH
  )
  lake env lean -DwarningAsError=true examples/sqlite-buffer-leaves/ClangReplay.lean
fi
