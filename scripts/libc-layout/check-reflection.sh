#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/../.."
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT

lake build --wfail +Silmaril.Prelude.LibC.Axioms
lake env leanchecker --fresh Silmaril.Prelude.LibC.Reflection.Examples
lake env lean -DautoImplicit=false -DwarningAsError=true --run scripts/libc-layout/Reflect.lean > "$tmp/probe.c"
test "$(grep -c '^_Static_assert' "$tmp/probe.c")" -eq 192

docker build --network host --platform linux/amd64 --iidfile "$tmp/image" scripts/libc-layout
docker run --rm --network host --platform linux/amd64 --user "$(id -u):$(id -g)" \
  --mount "type=bind,src=$tmp,dst=/probe,readonly" "$(cat "$tmp/image")" sh -eu -c '
    dpkg-query -W gcc-14 clang-19 libc6-dev linux-libc-dev
    for cc in gcc-14 clang-19; do
      compile() { "$cc" -m64 -std=c11 -Wall -Wextra -Werror -fsyntax-only "$1"; }
      compile /probe/probe.c
      # Mutate a single expected field type without changing its LP64 width.
      for field in msg_iov uaddr; do
        sed -E "/types_compatible_p.*->$field\)/s/(struct iovec \*|unsigned long long)\)/void *\)/" \
          /probe/probe.c > /tmp/wrong.c
        if compile /tmp/wrong.c > /tmp/errors 2>&1; then
          echo "$cc accepted an incorrect $field type" >&2
          exit 1
        fi
        grep -q "static assertion failed.*$field" /tmp/errors
      done
      echo "$cc passed 192 assertions and rejected both wrong pointer declarations"
    done
  '
