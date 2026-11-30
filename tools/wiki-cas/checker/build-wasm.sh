#!/bin/sh
# Canonical build of a wiki-checker wasm: build-wasm.sh <v1|malicious|successor> <target-dir>.
# Prints the .wasm path. Non-incremental, with CARGO_HOME and the workspace path remapped, so
# the bytes do not depend on where the checkout or the Cargo home live. getrandom (reached via
# covalence-lib-cid's default `rand` feature) gets its `unsupported` backend: the checker uses
# no randomness, and the default wasm_js backend would link wasm-bindgen and its imports.
set -eu
variant=$1
target=$2
ws=$(cd "$(dirname "$0")/.." && pwd)
cargo_home=${CARGO_HOME:-$HOME/.cargo}
case $variant in
  v1) set -- ;;
  malicious | successor) set -- --features "$variant" ;;
  *) echo "unknown variant: $variant" >&2; exit 2 ;;
esac
flags=$(printf '%s\037%s\037%s\037%s' "--remap-path-prefix=$cargo_home=/cargo" \
  "--remap-path-prefix=$ws=/wiki-cas" --cfg 'getrandom_backend="unsupported"')
env -u RUSTFLAGS CARGO_INCREMENTAL=0 CARGO_ENCODED_RUSTFLAGS="$flags" \
  "${CARGO:-cargo}" build --locked --release --target wasm32-unknown-unknown -p wiki-checker "$@" \
  --target-dir "$target" --manifest-path "$ws/Cargo.toml" >&2
echo "$target/wasm32-unknown-unknown/release/wiki_checker.wasm"
