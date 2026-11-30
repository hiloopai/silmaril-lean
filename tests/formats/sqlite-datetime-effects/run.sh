#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../../.."

test_dir=tests/formats/sqlite-datetime-effects
upstream=corpus/sqlite/upstream/sqlite-amalgamation-3540100
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

(
    cd corpus/sqlite
    awk '/sqlite3\.[ch]$/ { print; n++ } END { if (n != 2) exit 1 }' upstream.sha256 |
        sha256sum --check
)

common=(-std=gnu11 -O0 -ffp-contract=off -fno-fast-math)
for profile in 1 2 3; do
    flags=()
    case "$profile" in
        1) flags=(-DHAVE_LOCALTIME_R=1) ;;
        2) flags=(-DHAVE_LOCALTIME_R=0 -DHAVE_LOCALTIME_S=0) ;;
        3) flags=(-DSQLITE_OMIT_LOCALTIME=1) ;;
    esac
    "${CC:-gcc}" "${common[@]}" "${flags[@]}" -DSQLITE_THREADSAFE=1 -DSQLITE_OMIT_LOAD_EXTENSION=1 \
        -c "$upstream/sqlite3.c" -o "$scratch/sqlite3.o"
    "${CC:-gcc}" "${common[@]}" -Wall -Wextra -Werror -I "$upstream" -DTEST_PROFILE="$profile" \
        "$test_dir/native.c" "$scratch/sqlite3.o" -Wl,--wrap=localtime -Wl,--wrap=localtime_r \
        -lm -pthread -o "$scratch/probe"
    env -i LC_ALL=C TZ=UTC0 "$scratch/probe"
done
