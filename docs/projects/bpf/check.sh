#!/usr/bin/env bash
# Check both BPF source trees with the toolchain in lean-toolchain.
set -euo pipefail
cd "$(dirname "$0")/../../.."

# Keep proof-side regression modules out of the public headers.
roots=(Silmaril.Machine.BPF.Checks
       Silmaril.Proofs.Machine.BPF.Isolation.Vectors
       Silmaril.Proofs.Machine.BPF.Model.Vectors
       Silmaril.Proofs.Machine.BPF.Semantics.Vectors)
flags=(-DwarningAsError=true -DautoImplicit=false)
runner=()
case ${1:-lean} in
  lean)
    out=$(mktemp -d)
    trap 'rm -rf "$out"' EXIT
    export LEAN_PATH="$out"
    targets=()
    for root in "${roots[@]}"; do targets+=("$out/${root//./\/}.olean"); done
    # The toolchain makefile uses lean --deps to order the build.
    make -s -j"${JOBS:-4}" -f "$(lean --print-prefix)/share/lean/lean.mk" \
      PKG=Silmaril/Machine/BPF EXTRA_SRC_ROOTS=Silmaril/Proofs/Machine/BPF \
      OUT="$out" LEAN_OPTS="${flags[*]}" "${targets[@]}"
    ;;
  lake)
    lake --wfail build "${roots[@]/#/+}"
    runner=(lake env)
    ;;
  *) echo "usage: $0 [lean|lake]" >&2; exit 2 ;;
esac

for root in "${roots[@]}"; do
  echo "Replaying $root"
  "${runner[@]}" leanchecker --fresh "$root"
done

# Use the same private import level as fresh replay. Select declarations by
# owning module so private names and generated auxiliary lemmas are included.
export BPF_ROOTS="${roots[*]}"
"${runner[@]}" lean "${flags[@]}" --stdin <<'LEAN'
module

meta import Lean

open Lean in
run_cmd do
  let runtime ← importModules #[{ module := `Silmaril.Machine.BPF.Defs }] {}
  let excluded := ["Thms", "Tests", "Checks", "Vectors", "Fixtures"]
  for m in runtime.header.moduleNames do
    if (`Silmaril.Proofs).isPrefixOf m || (`Silmaril.Raw).isPrefixOf m ||
        ((`Silmaril).isPrefixOf m && excluded.contains m.getString!) then
      throwError "unexpected runtime dependency: {m}"
  let some roots ← IO.getEnv "BPF_ROOTS" | throwError "missing roots"
  let imports := (roots.splitOn " ").toArray.map fun s => ({ module := s.toName } : Import)
  let env ← importModules imports {} (level := .private)
  let mut files : NameSet := {}
  for dir in ["Silmaril/Machine/BPF", "Silmaril/Proofs/Machine/BPF"] do
    for file in ← System.FilePath.walkDir dir do
      if file.extension == some "lean" then
        let m := ((file.withExtension "").toString.replace "/" ".").toName
        unless env.header.moduleNames.contains m do throwError "missing replay coverage: {m}"
        files := files.insert m
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : NameSet := {}
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`Silmaril.Machine.BPF).isPrefixOf m || (`Silmaril.Proofs.Machine.BPF).isPrefixOf m then
      unless files.contains m do throwError "missing source file: {m}"
      for c in data.constants do
        count := count + 1
        if c.isTheorem then proofs := proofs + 1
        for ax in ← withEnv env (collectAxioms c.name) do
          unless allowed.contains ax do throwError "{c.name} uses forbidden axiom {ax}"
          used := used.insert ax
  unless proofs > 0 do throwError "empty audit"
  logInfo m!"{files.size} modules, {count} declarations ({proofs} theorems), axioms {used.toList}"
LEAN
