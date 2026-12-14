#!/usr/bin/env bash
# Check the shipped Component Model binary using wasm-tools and Wasmtime.
set -euo pipefail
cd "$(dirname "$0")"
wasm-tools validate forth.wasm
wasm-tools component wit forth.wasm | grep -Fx '  export eval: func(a: u32, ax: u32) -> s64;'

check() {
  local code=$(( $1 )) input=$2 expected=$3 got
  got=$(wasmtime run --invoke "eval($code,$input)" forth.wasm)
  if [[ $got != "$expected" ]]; then
    echo "eval($code,$input) returned $got, expected $expected" >&2
    exit 1
  fi
}

check 0 4294967295 4294967295
check 0x41 21 42
check 0x6e 7 42
check 0x539 2 4294967295
check 0x49 4294967295 0
check 0xf0000002 99 7
check 0x41414141 3 48
check 0x47 2 -1
check 0x74 2 -2
check 0x711 2 -3
check 2 2 -4
check 1 2 -4

# Out-of-range u32 arguments must not reach the interpreter.
if wasmtime run --invoke 'eval(0,4294967296)' forth.wasm >/dev/null 2>&1; then
  echo 'Wasmtime accepted a value outside u32' >&2
  exit 1
fi
echo 'Standalone Forth component checks passed.'
