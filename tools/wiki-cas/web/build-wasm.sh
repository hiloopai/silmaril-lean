#!/bin/sh
# Build wiki_web.wasm as checker/build-wasm.sh builds checkers (release, wasm32, no imports, paths
# remapped, getrandom's `unsupported` backend) and print its path. Target dir: $CARGO_TARGET_DIR,
# default tools/wiki-cas/target.
set -eu
ws=$(cd "$(dirname "$0")/.." && pwd)
target=${CARGO_TARGET_DIR:-$ws/target}
cargo_home=${CARGO_HOME:-$HOME/.cargo}
flags=$(printf '%s\037%s\037%s\037%s' "--remap-path-prefix=$cargo_home=/cargo" \
  "--remap-path-prefix=$ws=/wiki-cas" --cfg 'getrandom_backend="unsupported"')
env -u RUSTFLAGS CARGO_INCREMENTAL=0 CARGO_ENCODED_RUSTFLAGS="$flags" \
  "${CARGO:-cargo}" build --locked --release --target wasm32-unknown-unknown -p wiki-web \
  --target-dir "$target" --manifest-path "$ws/Cargo.toml" >&2
echo "$target/wasm32-unknown-unknown/release/wiki_web.wasm"
