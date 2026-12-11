#!/usr/bin/env bash
# Optional, isolated module-system replay of the two generated p-code targets.
set -euo pipefail
cd "$(dirname "$0")/../../.."
root=$PWD
base=$root/tools/ghidra-varint
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
unset LEAN_PATH
export ELAN_TOOLCHAIN=$(cat lean-toolchain)
lake build --wfail +Silmaril.Machine.X86.SqliteVarint.Short.Thms \
  +Silmaril.Machine.Ghidra.Backends.Thms +Silmaril.Machine.Ghidra.Backends.Codec.Thms \
  +Silmaril.Machine.Ghidra.Varint.Codec.Trials
rootpath=$(lake env printenv LEAN_PATH)
source "$base/backends/sail/toolchain.sh"
git init -q "$tmp/support"
git -C "$tmp/support" fetch -q --depth=1 https://github.com/rems-project/lean-sail \
  e4745c82fe329f162700020dcd31da6b342473b9
git -C "$tmp/support" checkout -q --detach FETCH_HEAD
stage="$base/native-x86/stage-modules.py"
python3 -B "$stage" "$tmp/support" "$tmp/modules/support" --library Sail

generate() (
  local dir=$tmp/$1 backend=$2 emitter=$3 lib=$4
  mkdir "$dir"
  LEAN_PATH="$rootpath" lean -DwarningAsError=true --run "$backend/Cases.lean" "$dir"
  python3 -B "$backend/sail/$emitter.py" "$dir/$1.json" "$dir"
  cd "$dir"
  echo "$5  model.sail" | sha256sum -c -
  sail --warn-error --lean --lean-lib-path "$tmp/modules/support" -o "$lib" model.sail
  (cd "$lib"; echo "$6  $lib/Model.lean" | sha256sum -c -)
  python3 -B "$stage" "$dir/$lib" "$tmp/modules/$lib" --library "$lib"
  cd "$tmp/modules/$lib"
  lake update --keep-toolchain
  lake build --wfail "+$lib.Model"
)
generate length "$base/backends" emit LengthLift \
  249eb6fa905a1d72c6be1c19209888a988ffcd34ed20ef360ea5a8e3e2823b35 \
  514bab6a6206f8da6498f052ee4f7632fc973308b17ca4753a56661ebf62273e
generate codec "$base/backends/codec" emit_codec Lift \
  09ab82a56ea8b74b775a5b1d3745c050f2e7150cc4e455f6890b6a31ff86dbee \
  a0784641c60c303b0de2ff91bca06c7190bd6ac2ce5ad397dda3fedfa1f68d3e

# Compile the existing target proofs with a separate name for the length
# lift. For the codec retain the input constructors and the target-side
# lemmas through completed_unique, omitting the x86 oracle and its tables.
mkdir "$tmp/proof-inputs"
cd "$tmp/proof-inputs"
{
  echo 'import Silmaril.Machine.Ghidra.Varint.Monotonicity.Thms
namespace GeneratedABI
open Silmaril.Machine.Ghidra.Varint Codec Short
def layout : Codec.Layout := ⟨16,32,72⟩
theorem valid : layout.valid := rfl'
  sed -n '/^inductive Input /,/^$/p' "$root/Silmaril/Machine/Ghidra/Varint/CodecOracle/Defs.lean"
  echo 'end GeneratedABI'
} > ABI.lean
{
  printf 'import %s\n' Silmaril.Machine.Ghidra.Varint.Thms LengthLift.Model Lean
  sed 's/\bLift\b/LengthLift/g' "$base/backends/sail/Check.lean.in"
} > LengthTarget.lean
for unit in Dispatch Paths Packing Slices Memory Calls; do
  sed -e 's/^import Silmaril.Machine.Ghidra.Varint.CodecOracle.Thms$/import ABI/' \
      -e '/^\/-- The independently extracted x86 path/,$d' \
      -e 's/CodecOracle.abi.1/GeneratedABI.valid/g' \
      -e 's/CodecOracle (Input Backing)/GeneratedABI (Input)/g' \
      -e 's/CodecOracle.layout/GeneratedABI.layout/g' \
      "$base/short-sail/$unit.lean.in" > "$unit.lean"
done
echo 'end ShortSail' >> Calls.lean
python3 -B "$stage" "$tmp/proof-inputs" "$tmp/proofs"
export LEAN_PATH="$tmp/proofs:$tmp/modules/Lift/.lake/build/lib/lean:$tmp/modules/LengthLift/.lake/build/lib/lean:$tmp/modules/support/.lake/build/lib/lean:$rootpath"
cd "$tmp/proofs"
for unit in ABI LengthTarget Dispatch Paths Packing Slices Memory Calls; do
  echo "$unit"
  lean -DwarningAsError=true -o "$unit.olean" "$unit.lean"
done
cp "$base/native-x86/Generated.lean.in" NativeTargets.lean
lean -DwarningAsError=true -o NativeTargets.olean NativeTargets.lean
leanchecker --fresh NativeTargets
echo "Generated targets and native behavior inclusion passed fresh replay"
