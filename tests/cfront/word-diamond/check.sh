#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"

fixture=tests/cfront/word-diamond
clang=${CLANG:-clang-19}
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

# Pin the exact Debian compiler used for the artifact. The override can locate that binary.
clang_hash=0a3c55936ac43954fbe4914e6e73b577ca9e35e75d89ef13d3e28c187f41ca1a
printf '%s  %s\n' "$clang_hash" "$(command -v "$clang")" | sha256sum --check
flags=(--target=x86_64-unknown-linux-gnu -std=c17 -pedantic-errors -nostdinc)
"$clang" --version | sed -n '1p'
"$clang" "${flags[@]}" -dM -E -x c /dev/null > "$scratch/macros"
rg -Fx '#define __CHAR_BIT__ 8' "$scratch/macros"
rg -Fx '#define __SIZEOF_INT__ 4' "$scratch/macros"
rg -Fx '#define __SIZEOF_LONG__ 8' "$scratch/macros"
rg -Fx '#define __SIZEOF_POINTER__ 8' "$scratch/macros"

dump_ast() {
  "$clang" "${flags[@]}" -E -P "$1" -o "$scratch/input.i"
  "$clang" "${flags[@]}" -x cpp-output -Xclang -ast-dump=json -fsyntax-only \
    "$scratch/input.i" > "$scratch/ast.json"
}

extract() {
  lake env lean --run "$fixture/Extract.lean" "$scratch/ast.json"
}

source_hash=26852e25212bc1e4ebd6b1da40b660e270bbf2d90cf8119e94288df55b161118
dump_ast "$fixture/word_diamond.c"
printf '%s  %s\n' "$source_hash" "$fixture/word_diamond.c" "$source_hash" "$scratch/input.i" |
  sha256sum --check
extract | tee "$scratch/evidence"
rg -qFx 'word_diamond : unsigned long (unsigned long, unsigned long), parameters [x, y], bytes [0, 121)' \
  "$scratch/evidence"

reject() {
  dump_ast "$scratch/reject.c"
  if extract > "$scratch/result" 2>&1; then
    echo "accepted an out-of-fragment input" >&2
    exit 1
  fi
  rg -Fx "$1" "$scratch/result"
}

sed 's/unsigned long x/volatile unsigned long x/' "$fixture/word_diamond.c" > "$scratch/reject.c"
reject 'expected an external unsigned-long binary function'

cat "$fixture/word_diamond.c" > "$scratch/reject.c"
printf '%s\n' 'unsigned long global;' >> "$scratch/reject.c"
reject 'expected exactly one explicit declaration'

sed 's/return x + y/return x * y/' "$fixture/word_diamond.c" > "$scratch/reject.c"
reject 'unsupported binary operator'
