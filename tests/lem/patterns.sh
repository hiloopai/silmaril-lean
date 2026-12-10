#!/usr/bin/env bash
# Optional differential test. All upstream sources and generated files stay in a temporary tree.
set -euo pipefail
cd "$(dirname "$0")/../.."
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
pin=3802cb04b53d5f1096a464e51ecbfb2a750a7ccd
lem=$work/lem
git init -q "$lem"
git -C "$lem" fetch -q --depth=1 "${1:-https://github.com/rems-project/lem.git}" "$pin"
git -C "$lem" checkout -q --detach "$pin"
make -s -C "$lem" bin/lem >/dev/null
make -s -C "$lem/library" ocaml-libs >/dev/null
make -s -C "$lem/ocaml-lib" extract_zarith >/dev/null

total='Tag (n + 2) true -> n | Tag input _ -> input | Empty -> 8'
partial='Tag x _ -> x'
cat >"$work/demo.lem" <<LEM
open import Pervasives
type packet = Empty | Tag of nat * bool
val count : packet -> nat
let count input = match input with $total end
val partial : packet -> nat
let partial input = match input with $partial end
LEM

(
  cd "$work"
  LEMLIB="$lem/library" "$lem/bin/lem" -hol -isa -ocaml demo.lem
  test -s demoScript.sml
  test -s Demo.thy
  cat >compare.ml <<'ML'
open Demo
let show x =
  Printf.printf "%d\n" (count x);
  try Printf.printf "%d\n" (partial x) with Match_failure _ -> print_endline "miss"
let () =
  show Empty;
  for n = 0 to 63 do
    show (Tag (n, false));
    show (Tag (n, true))
  done
ML
  lib="$lem/ocaml-lib/_build_zarith"
  ocamlfind ocamlopt -package zarith -linkpkg -I "$lib" -I "$lib/num_impl_zarith" \
    "$lib/extract.cmxa" demo.ml compare.ml -o compare
  ./compare >ocaml.out
)

cat >"$work/Compare.lean" <<'LEAN'
module
import Silmaril.Logic.Lem.Pattern.Examples
meta import Silmaril.Logic.Lem.Pattern.Examples
open Silmaril.Logic.Lem.Pattern.Examples
attribute [local instance] types

public def main (rows : List String) : IO Unit := do
  let inputs : List (Option (Nat × Bool)) :=
    none :: (List.range 64).flatMap fun n => [some (n, false), some (n, true)]
  for x in inputs do
    for clauses in rows do
      match run pkt clauses x with
      | .error e => throw (IO.userError (toString e))
      | .ok none => IO.println "miss"
      | .ok (some y) => IO.println y
LEAN

lake build --wfail +Silmaril.Logic.Lem.Pattern.Examples
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$work/Compare.lean" \
  "$total" "$partial" >"$work/lean.out"
diff -u "$work/ocaml.out" "$work/lean.out"
echo "Both packet matches agree on 129 inputs."
