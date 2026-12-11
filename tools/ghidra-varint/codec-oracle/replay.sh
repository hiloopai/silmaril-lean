#!/usr/bin/env bash
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
work=$(realpath "${1:?expected the build.sh output directory}")
oracle=$work/tools/ghidra-varint/oracle
lib=$work/build/sail/share/sail/lib
cd "$work/build/model"
sha256sum -c "$oracle/generated.sha256"
gcc -Wall -Werror -I. -I"$lib" -c "$here/run.c" -o codec.o
gcc oracle.o codec.o "$lib"/*.c -I"$lib" -lgmp -lz \
    -Wl,--wrap=platform_read_mem,--wrap=platform_write_mem_ea,--wrap=platform_write_mem -o codec
python3 "$here/test.py" ./codec
