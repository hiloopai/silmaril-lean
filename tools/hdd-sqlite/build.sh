#!/usr/bin/env bash
# Build the SQLite HDD pilot in the pinned Linux amd64 compiler image.
set -euo pipefail

if [[ $# != 1 ]]; then
    echo "Usage: $0 NEW_OUTPUT_DIR" >&2
    exit 2
fi

repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../.." && pwd -P)
source_file="$repo/corpus/sqlite/upstream/sqlite-amalgamation-3540100/sqlite3.c"
image=docker.io/library/gcc:14.2.0-bookworm@sha256:82549aa8f90ada3236a8be70c74543132a76662ef33f0c3271ed802b81584a82
mkdir -p -- "$(dirname -- "$1")"
mkdir -- "$1"
out=$(cd -- "$1" && pwd -P)

docker run --rm -i --network host --platform linux/amd64 \
    --user "$(id -u):$(id -g)" \
    --mount "type=bind,src=$source_file,dst=/sqlite3.c,readonly" \
    --mount "type=bind,src=$out,dst=/out" \
    "$image" bash -euo pipefail -s <<'BUILD'
export LC_ALL=C TZ=UTC SOURCE_DATE_EPOCH=1792161920
umask 022
work=$(mktemp -d /tmp/sqlite-hdd.XXXXXXXX)
cd "$work"
cp /sqlite3.c sqlite3.c
sha256sum -c <<'HASHES'
0c657666d819f261cc4007526ad57e1669de9949df7a8ea847aa284a2bf0ee52  sqlite3.c
HASHES

{
    gcc --version | sed -n '1p'
    gcc -dumpmachine
    ld.bfd --version | sed -n '1p'
    readelf --version | sed -n '1p'
    dpkg-query -W binutils libc6 libc6-dev linux-libc-dev
} > /out/toolchain.txt

gcc -O2 -g0 -march=x86-64 -mtune=generic -ffile-prefix-map="$work"=. \
    -frandom-seed=sqlite3 -Werror -Werror=date-time \
    -DSQLITE_THREADSAFE=1 -fPIC -c sqlite3.c -o sqlite3.o
gcc -fuse-ld=bfd -shared -Wl,--build-id=none,-soname,libsqlite3.so.0 \
    -o libsqlite3.so sqlite3.o -lm
readelf --wide --file-header libsqlite3.so > /out/elf-header.readelf.txt
readelf --wide --program-headers --section-headers --notes --dynamic \
    libsqlite3.so > /out/elf-tables.readelf.txt
cp libsqlite3.so /out/libsqlite3.so
sha256sum libsqlite3.so
BUILD
