#!/usr/bin/env bash
# Run in the pinned Debian image. The output directory is a host mount.
set -euo pipefail
export LC_ALL=C TZ=UTC SOURCE_DATE_EPOCH=1762128000
mkdir -p "/build/sqlite/$1"
cd "/build/sqlite/$1"
cp /source/{sqlite3.c,sqlite3.h} .
common=(-O2 -ffile-prefix-map=/build/sqlite=. -DSQLITE_THREADSAFE=1 -fPIC)
clang_flags=(--target=x86_64-linux-gnu "-resource-dir=$(clang-19 -print-resource-dir)" "${common[@]}")

sha256sum sqlite3.c sqlite3.h > /output/source.sha256
dpkg-query -W -f='${Package}\t${Version}\n' \
    gcc-14 clang-19 libclang1-19 libc6-dev linux-libc-dev binutils > /output/packages.tsv
printf '%s\n' "${common[@]}" > /output/common-argv.txt
printf '%s\n' "${clang_flags[@]}" > /output/clang-frontend-argv.txt

record_frontend() {
    local label=$1 driver=$2
    shift 2
    "$driver" --version > "/output/$label.version"
    "$driver" "$@" -E sqlite3.c -o "/output/$label.i"
    "$driver" "$@" -dM -E sqlite3.c | sort > "/output/$label.macros"
    "$driver" "$@" -E -v sqlite3.c -o /dev/null 2> "/output/$label.include-search.txt"
    "$driver" "$@" -M -MT dependencies sqlite3.c |
        tr ' \\' '\n' | sed '/^$/d; /^dependencies:$/d; /^sqlite3\.c$/d' |
        sort -u | xargs -r sha256sum > "/output/$label.includes.sha256"
}

compile() {
    local driver=$1 destination=$2
    shift 2
    "$driver" "$@" -MMD -c sqlite3.c -o sqlite3.o
    "$driver" -shared -Wl,-soname,libsqlite3.so.0 -o "/output/$destination" sqlite3.o -lm
}

record_frontend gcc gcc "${common[@]}" -g0
record_frontend clang clang-19 "${clang_flags[@]}"
compile gcc gcc-rebuilt.so "${common[@]}" -g0
cmp /pinned/libsqlite3.so /output/gcc-rebuilt.so
compile gcc gcc-dwarf.so "${common[@]}" -g
if [[ $1 == sqlite-amalgamation-3540100 ]]; then
    compile clang-19 clang.so "${clang_flags[@]}" -g
fi
/atlas/sqlite-atlas-extract inventory "${clang_flags[@]}" > /output/atlas-raw.json

if [[ $1 == sqlite-amalgamation-3540100 ]]; then
    # #5509's capture adds its target/standard switches. Check equality with the
    # controlled Clang compiler's actual preprocessing despite those spellings.
    capture_flags=()
    for flag in "${clang_flags[@]:1}"; do capture_flags+=("--flag=$flag"); done
    python3 -B /c-exporter/export.py capture sqlite3.c /output/c-capture \
        --standard=gnu17 --amalgamation-sections "${capture_flags[@]}"
    cmp /output/clang.i /output/c-capture/translation-unit.i
    python3 -B /c-exporter/export.py export /output/c-capture /output/c-graph \
        --source 'sqlite3\.c' --presets /c-exporter/presets/sqlite.json
    PYTHONPATH=/c-exporter python3 -B /tool/probe_gcc_capture.py /output/gcc.i /output/gcc-libclang-probe.json
fi
