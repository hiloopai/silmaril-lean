#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."

test_dir=tests/formats/sqlite-datetime
upstream=corpus/sqlite/upstream/sqlite-amalgamation-3540100
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

(
    cd corpus/sqlite
    awk '/sqlite3\.[ch]$/ { print; n++ } END { if (n != 2) exit 1 }' upstream.sha256 |
        sha256sum --check
)

cflags=(-std=gnu11 -O2 -ffp-contract=off -fno-fast-math)
"${CC:-gcc}" "${cflags[@]}" \
    -DHAVE_LOCALTIME_R=1 -DSQLITE_THREADSAFE=1 -DSQLITE_OMIT_LOAD_EXTENSION=1 \
    -c "$upstream/sqlite3.c" -o "$scratch/sqlite3.o"
"${CC:-gcc}" "${cflags[@]}" -Wall -Wextra -Werror -I "$upstream" \
    "$test_dir/native.c" "$scratch/sqlite3.o" -lm -pthread -o "$scratch/probe"
env -i LC_ALL=C TZ=UTC0 "$scratch/probe" > "$scratch/actual.txt"
diff -u "$test_dir/expected.txt" "$scratch/actual.txt"
echo "SQLite 3.54.1 datetime oracle matches the fixed-context transcript"
