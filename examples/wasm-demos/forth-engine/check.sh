#!/bin/sh
# Use the repository's pinned Lake and Node. No npm packages or WAT tools.
set -eu
cd "$(dirname "$0")/../../.."
lake build --wfail +Silmaril.Wasm.Execution.ForthEngine.Module.Build.Defs \
  +Silmaril.Wasm.Execution.ForthEngine.Source.Defs \
  +Silmaril.Wasm.Execution.ForthEngine.Providers.Defs \
  +Silmaril.Wasm.Execution.ForthEngine.Providers.Bytes \
  +Silmaril.Wasm.Execution.ForthEngine.Device.Bytes.Defs \
  +Silmaril.Wasm.Execution.ForthEngine.Machine.Defs
node examples/wasm-demos/forth-engine/test.mjs
