#!/usr/bin/env bash
# G-prover-3: build Silmaril's successor-transition fixture at the pinned revision with the pinned
# toolchain and Mathlib closure. Copies the four pinned files verbatim (checking their blob IDs)
# from a Silmaril checkout into this project, then builds them and the axiom probes.
#   vectors/lean/successor/run.sh <silmaril-checkout>
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
repo=${1:?usage: run.sh <silmaril checkout>}
rev=${WIKI_VECTOR_SOURCE_REV:?set WIKI_VECTOR_SOURCE_REV to the historical source revision}
base=Silmaril/Prototypes/Covalence/Hydrogen
for path in $base/SelfEdit.lean $base/SelfEditTest.lean $base/SelfEdit/Conservative.lean $base/SelfEdit/ConservativeTest.lean; do
  mkdir -p "$here/$(dirname "$path")"
  git -C "$repo" show "$rev:$path" > "$here/$path"
  [[ $(git hash-object "$here/$path") == $(git -C "$repo" rev-parse "$rev:$path") ]]
done
cp "$here/../SuccessorProbe.lean" "$here/../SuccessorScan.lean" "$here/"
cd "$here"
export LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-4}
lake --keep-toolchain update
lake build Silmaril.Prototypes.Covalence.Hydrogen.SelfEditTest Silmaril.Prototypes.Covalence.Hydrogen.SelfEdit.ConservativeTest
lake env lean SuccessorProbe.lean
lake env lean SuccessorScan.lean
