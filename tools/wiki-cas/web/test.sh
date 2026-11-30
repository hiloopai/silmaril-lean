#!/bin/sh
# The page's node tests (web/tests/app.test.mjs) against a fresh wiki_web.wasm: test.sh [node args].
set -eu
web=$(cd "$(dirname "$0")" && pwd)
WIKI_WEB_WASM=$("$web/build-wasm.sh")
export WIKI_WEB_WASM
exec "${NODE:-node}" --test "$@" "$web/tests/app.test.mjs"
