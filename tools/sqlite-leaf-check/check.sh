#!/usr/bin/env bash
set -euo pipefail

if (( $# > 1 )); then
  echo "usage: $0 [matrix-clang-O2-libsqlite3.so]" >&2
  exit 2
fi
matrix=
if (( $# == 1 )); then
  matrix=$(realpath -- "$1")
fi
cd "$(dirname "$0")/../.."
lake=${LAKE:-lake}
scratch=$(mktemp -d)
trap 'rm -rf -- "$scratch"' EXIT

replay() {
  local profile=$1 artifact=$2 digest=$3
  local version=$4 threadsafe=$5 roundup=$6
  cp -- "$artifact" "$scratch/artifact.so"
  local actual
  actual=$(sha256sum < "$scratch/artifact.so")
  if [[ ${actual%% *} != "$digest" ]]; then
    echo "$profile: full ELF SHA-256 mismatch" >&2
    return 1
  fi
  cp tools/sqlite-leaf-check/Replay.lean "$scratch/Replay.lean"
  cat >> "$scratch/Replay.lean" <<LEAN

namespace SqliteLeafReplay
open Silmaril.Elf.Corpus.SqliteLeaves
open Silmaril.Elf.Staged.Reader (kread)
open Silmaril.X86 (Word MState)
open Silmaril.X86.Ext (Returns)
private def profile : Profile := .$profile
example : profile.sha256 = "$digest" := by decide +kernel
example : (placementReader profile .memRoundup 1).run (kread K) = none := by decide +kernel
example : accepts profile .memRoundup
    { approved profile .memRoundup with artifactDigest := "wrong" } Entry.memRoundup.code = false :=
  by decide +kernel
example : accepts profile .memRoundup
    { approved profile .memRoundup with entryId := "sqlite3AbsInt32" }
      Entry.memRoundup.code = false := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem relocations : FileRelocations file profile :=
  fileRelocations_of_kbytes K.wf_true K.toByteArray_eq (by decide +kernel)
#print axioms relocations
LEAN
  local name off
  for name in versionNumber threadsafe memRoundup; do
    case "$name" in
      versionNumber) off=$version ;;
      threadsafe) off=$threadsafe ;;
      memRoundup) off=$roundup ;;
    esac
    cat >> "$scratch/Replay.lean" <<LEAN

theorem ${name}File : FileEntry file profile .$name 0 $off :=
  fileEntry_of_kbytes K.wf_true K.toByteArray_eq (by decide +kernel) (by decide +kernel)

theorem ${name}Extracted :
    extractFunction file profile .$name 0 = some ($off, elfFunction profile .$name Entry.$name.code) :=
  extract_of_fileEntry ${name}File relocations

theorem ${name}Run {m : MState} {exit : Word}
    (mapped : MappedFromFile file $off (Entry.$name.code.length) m
      (BitVec.ofNat 64 (Entry.$name.address profile)))
    (rip : m.core.rip = BitVec.ofNat 64 (Entry.$name.address profile))
    (call : CallReady m exit) : Returns exit m (Entry.$name.final m exit) :=
  checkedReplay profile .$name $off (by decide +kernel) ${name}File mapped rip call

#print axioms ${name}Run
LEAN
  done
  echo 'end SqliteLeafReplay' >> "$scratch/Replay.lean"
  "$lake" env lean -DwarningAsError=true "$scratch/Replay.lean"
  echo "$profile: $digest, dynamic relocations, three extracted symbols and return proofs checked"
}

"$lake" build --wfail +Silmaril.Elf.Corpus.SqliteLeaves.Corpus.Thms
"$lake" env lean -DwarningAsError=true tools/sqlite-leaf-check/Checks.lean
replay corpusGccO2 corpus/elf/sqlite/x86_64/libsqlite3.so \
  fcdd0cd75ea98cee14f2743832c6ad2ed4dd4229e2b5093f8bce7dc33c9c17f8 0x13820 0x13830 0xff10
if [[ -n $matrix ]]; then
  replay matrixClangO2 "$matrix" \
    9b61e3043068618f03016f856ac61f3ff2a5ecbf029864e6ab38934bf1804d37 0x21b50 0x21b60 0xf8a80
fi
