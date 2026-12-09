#!/usr/bin/env bash
# Compile the tracked 3.54.1 amalgamation, never the host libsqlite3.
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
(cd corpus/sqlite && sha256sum -c upstream.sha256)
src=corpus/sqlite/upstream/sqlite-amalgamation-3540100
"${CC:-cc}" -DSQLITE_THREADSAFE=1 -c "$src/sqlite3.c" -o "$tmp/sqlite3.o"
"${CC:-cc}" -std=c11 -Wall -Wextra -Werror -I"$src" tests/sqlite-readonly/profile.c \
  "$tmp/sqlite3.o" -lm -ldl -pthread -o "$tmp/profile"
"$tmp/profile" "$tmp/fixture.db"
