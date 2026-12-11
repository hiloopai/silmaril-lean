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

# Replay the actual linked examples. The pin emits duplicate OCaml bindings
# for the repeated "and pick" clauses, so replay their packed match in OCaml.
cat >"$work/Expressions.lean" <<'LEAN'
module
import Silmaril.Logic.Lem.Pattern.Expression.Examples.Defs
meta import Silmaril.Logic.Lem.Pattern.Expression.Examples.Defs
open Silmaril.Logic.Lem.Pattern.Expression.Examples

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a temporary directory")
  let root := System.FilePath.mk dir
  for (name, text) in library do IO.FS.writeFile (root / name) text
  IO.FS.writeFile (root / "client.lem") client
  IO.FS.writeFile (root / "ordered.lem") clauses
  match run client with
  | .error e => throw (IO.userError (toString e))
  | .ok bs => for b in bs do IO.println b
  for a in [false, true] do
    for b in [false, true] do
      for c in [false, true] do
        match pick clauses a b c with
        | .error e => throw (IO.userError (toString e))
        | .ok v => IO.println v
LEAN
lake build --wfail +Silmaril.Logic.Lem.Pattern.Expression.Examples.Defs
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$work/Expressions.lean" \
  "$work" >"$work/expressions.out"
(
  cd "$work"
  export LEMLIB="$lem/library"
  "$lem/bin/lem" -hol -isa base.lem client.lem ordered.lem
  test -s clientScript.sml && test -s Client.thy
  test -s orderedScript.sml && test -s Ordered.thy
  cat >packed.lem <<'LEM'
let pick a b = match (a, b) with
  (true, (x, _)) -> x
  | (_, (_, true)) -> true
  | (false, (_, false)) -> false end
LEM
  "$lem/bin/lem" -ocaml base.lem client.lem packed.lem
  cat >expressions.ml <<'ML'
let show = Printf.printf "%b\n"
let both f = List.iter f [false; true]
let () =
  show (Client.select (true, []));
  show (Client.select (Base.zero, [true; false]));
  show (Client.select (true, [false; true]));
  both (fun a -> both (fun b -> both (fun c -> show (Packed.pick a (b, c)))))
ML
  ocamlc -o expressions base.ml client.ml packed.ml expressions.ml
  ./expressions >replay.out
  diff -u replay.out expressions.out
)
echo "Three linked results and all eight packed clause inputs agree."

# Both engines consume the same two source files, including simultaneous
# declarations. One assertion is intentionally false, so compare the values.
mkdir "$work/link"
cat >"$work/Link.lean" <<'LEAN'
module
import Silmaril.Logic.Lem.Pattern.Linker.Examples.Defs
meta import Silmaril.Logic.Lem.Pattern.Linker.Examples.Defs
open Silmaril.Logic.Lem.Pattern.Linker.Examples

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a temporary directory")
  let files := [client, library]
  for (name, text) in files do IO.FS.writeFile (System.FilePath.mk dir / name) text
  match run files with
  | .error e => throw (IO.userError (toString e))
  | .ok results => for (_, b) in results do IO.println b
LEAN
lake build --wfail +Silmaril.Logic.Lem.Pattern.Linker.Examples.Defs
lake env lean -DautoImplicit=false -DwarningAsError=true --run "$work/Link.lean" \
  "$work/link" >"$work/link/lean.out"
(
  cd "$work/link"
  LEMLIB="$lem/library" "$lem/bin/lem" -ocaml -hol -isa base.lem use.lem
  test -s baseScript.sml && test -s Base.thy && test -s useScript.sml && test -s Use.thy
  cat >observe.ml <<'ML'
let () = List.iter (Printf.printf "%b\n") [Use.a; Use.b; Use.c]
ML
  ocamlc -o observe base.ml use.ml observe.ml
  ./observe >ocaml.out
  diff -u ocaml.out lean.out
)
echo "Three simultaneous bindings agree through the standard file linker."

# Replay selected declarations with the complete Bool file. Check the same
# assertions against the complete OCaml library and its own instances.
lake build --wfail +Silmaril.Logic.Lem.Pattern.Linker.TupleTests +Silmaril.Logic.Lem.Pattern.Linker.Keys.Tests \
  +Silmaril.Logic.Lem.Pattern.Linker.Keys.Results.Tests
for client in PatternTuples PatternComparisons PatternOffsets PatternKeys PatternConstructors; do
  mkdir "$work/$client"
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "tests/lem/$client.lean" "$lem/library"
  emit=(--client)
  if [[ $client == PatternOffsets || $client == PatternConstructors ]]; then emit+=("$lem/library"); fi
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "tests/lem/$client.lean" "${emit[@]}" \
    >"$work/$client/use.lem"
  (
    cd "$work/$client"
    LEMLIB="$lem/library" "$lem/bin/lem" -ocaml -hol -isa -wl ign -auxiliary_level all use.lem
    test -s useAuxiliaryScript.sml && test -s UseAuxiliary.thy
    lib="$lem/ocaml-lib/_build_zarith"
    ocamlfind ocamlopt -package zarith -linkpkg -I "$lib" -I "$lib/num_impl_zarith" \
      "$lib/extract.cmxa" use.ml useAuxiliary.ml -o compare
    ./compare >results
    awk '$1 == "assert" {print $2 ": ok"}' use.lem >expected
    diff -u expected results
    echo "All $(wc -l <expected) $client probes agree with the pinned OCaml implementation."
  )
done

# The original test_const2 is partial. Lem warns, and execution on
# precisely the omitted constructor raises Match_failure.
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/lem/PatternConstructors.lean \
  --partial "$lem/library" >"$work/part.lem"
(
  cd "$work"
  LEMLIB="$lem/library" "$lem/bin/lem" -hol -isa -ocaml part.lem >diagnostic 2>&1
  grep -Fq "missing patterns 'Part.CC3 Part.CC1'" diagnostic
  cat >miss.ml <<'ML'
let () =
  match Part.test_const2 (Part.CC3 Part.CC1) with
  | exception Match_failure _ -> print_endline "The original nested case misses CC3 CC1."
  | _ -> failwith "the original partial match returned a value"
ML
  lib="$lem/ocaml-lib/_build_zarith"
  ocamlfind ocamlopt -package zarith -linkpkg -I "$lib" -I "$lib/num_impl_zarith" \
    "$lib/extract.cmxa" part.ml miss.ml -o miss
  ./miss
)

# Check that each negative example parsed and failed during type checking.
for client in PatternTuples PatternKeys; do
  lake env lean -DautoImplicit=false -DwarningAsError=true --run "tests/lem/$client.lean" --conflicts "$work"
done
(
  cd "$work"
  for file in conflict*.lem; do
    if LEMLIB="$lem/library" "$lem/bin/lem" -hol -isa "$file" >diagnostic 2>&1; then
      echo "Lem unexpectedly accepted $file" >&2
      exit 1
    fi
    grep -q 'Type error: type mismatch' diagnostic
  done
)
echo "The pinned type checker rejected all conflicting tuple patterns."

# Keep the import boundary. The client refers to both bare and qualified
# constructors and selects different instances for the same Core carrier.
mkdir "$work/results"
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/lem/PatternKeys.lean --results "$work/results"
(
  cd "$work/results"
  export LEMLIB="$lem/library"
  # Vector concatenation syntax is checked separately from the OCaml replay.
  "$lem/bin/lem" -wl ign defs.lem vectors.lem
  diff -u <(sed -n '27,30p' "$lem/tests/backends/pats-demo.lem") <(sed -n '2,5p' use.lem)
  "$lem/bin/lem" -ocaml -hol -isa -wl ign -auxiliary_level all defs.lem use.lem
  test -s useAuxiliaryScript.sml && test -s UseAuxiliary.thy
  ocamlc -o compare defs.ml use.ml useAuxiliary.ml
  ./compare >results
  awk '$1 == "assert" {print $2 ": ok"}' use.lem >expected
  diff -u expected results
  for file in conflict*.lem; do
    if "$lem/bin/lem" -hol -isa defs.lem "$file" >diagnostic 2>&1; then
      echo "Lem unexpectedly accepted $file" >&2
      exit 1
    fi
    grep -q 'Type error: type mismatch' diagnostic
  done
  echo "All $(wc -l <expected) imported result probes agree with pinned OCaml. Lem rejected every result conflict."
)

# Retain the alias and include in a separate file. Compare the accepted
# programs by execution and each incompatible grouping by type checking.
for suite in inferred members lexical; do
  mkdir "$work/$suite"
  lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/lem/PatternKeys.lean "--$suite" "$work/$suite"
  (
    cd "$work/$suite"
    export LEMLIB="$lem/library"
    "$lem/bin/lem" -ocaml -hol -isa -wl ign -auxiliary_level all start.lem bridge.lem use.lem
    test -s useAuxiliaryScript.sml && test -s UseAuxiliary.thy
    if [[ $suite == lexical ]]; then
      "$lem/bin/lem" -wl ign start.lem pick.lem
      sed 's/open import Start/open import Mixed/' pick.lem > bad.lem
      if "$lem/bin/lem" -wl ign mixed.lem bad.lem >diagnostic 2>&1; then
        echo "Lem unexpectedly accepted conflicting projected domains" >&2
        exit 1
      fi
      grep -q 'Type error: type mismatch' diagnostic
    fi
    ocamlc -o compare start.ml bridge.ml use.ml useAuxiliary.ml
    ./compare >results
    awk '$1 == "assert" {print $2 ": ok"}' use.lem >expected
    diff -u expected results
    for file in conflict*.lem; do
      if "$lem/bin/lem" -hol -isa start.lem bridge.lem "$file" >diagnostic 2>&1; then
        echo "Lem unexpectedly accepted $file" >&2
        exit 1
      fi
      grep -q 'Type error: type mismatch' diagnostic
    done
    echo "All $(wc -l <expected) reexported $suite probes agree with pinned OCaml. Lem rejected each paired conflict."
  )
done

# The pinned backends cannot emit this interleaved numeric profile
# portably. Compare source acceptance and rejection with the front end.
mkdir "$work/indexed"
lake env lean -DautoImplicit=false -DwarningAsError=true --run tests/lem/PatternKeys.lean --indexed "$work/indexed"
(
  cd "$work/indexed"
  export LEMLIB="$lem/library"
  "$lem/bin/lem" -wl ign start.lem bridge.lem use.lem
  for file in conflict*.lem; do
    if "$lem/bin/lem" -wl ign start.lem bridge.lem "$file" >diagnostic 2>&1; then
      echo "Lem unexpectedly accepted indexed $file" >&2
      exit 1
    fi
    grep -q 'Type error: type mismatch' diagnostic
  done
  if "$lem/bin/lem" -wl ign start.lem bridge.lem swapped.lem >diagnostic 2>&1; then
    echo "Lem unexpectedly accepted the swapped field sizes" >&2
    exit 1
  fi
  grep -q 'Type error: Constraints.*inconsistent' diagnostic
  echo "Both Standard targets and pinned Lem agree on indexed field and constructor grouping."
)

# The original Num imports supply the dictionaries. Compare the two
# Standard selections to compiled OCaml, and inspect the prover printers.
lake build --wfail +Silmaril.Logic.Lem.Pattern.Number.Examples.Thms
mkdir -p "$work/tests/lem/library/numbers" "$work/offset"
lake env lean -DwarningAsError=true -o "$work/tests/lem/library/numbers/Logical.olean" \
  tests/lem/library/numbers/Logical.lean
LEAN_PATH="$work:${LEAN_PATH:-}" lake env lean -DwarningAsError=true --run \
  tests/lem/NumberOffsets.lean "$lem/library" "$work/offset"
(
  cd "$work/offset"
  LEMLIB="$lem/library" "$lem/bin/lem" -hol -isa -ocaml -wl ign offset.lem
  for pair in '7 v' '8 y0'; do
    read -r k x <<< "$pair"
    grep -Fq "((n2w $k) : word32) <= $x" offsetScript.sml
    grep -Fq "word_sub $x (((n2w $k) : word32))" offsetScript.sml
    grep -Fq "word_sle (((word_of_int $k) :: 32 word)) $x" Offset.thy
    grep -Fq "$x - ((word_of_int $k) :: 32 word)" Offset.thy
  done
  grep -Fq '(SUC x)' offsetScript.sml
  grep -Fq '(Suc x)' Offset.thy
  cat >observe.ml <<'ML'
open Offset
let show x =
  Printf.printf "%ld %ld %ld %ld %ld\n" x (priority x) (nested (x,false)) (nested (x,true)) (zero x)
let () =
  List.iter show [Int32.min_int; -1l; Int32.max_int];
  for i = 0 to 31 do show (Int32.of_int i) done;
  (* At +1 the OCaml printer excludes only zero, admitting negative inputs. *)
  assert (small (-1l) = -2l)
ML
  lib="$lem/ocaml-lib/_build_zarith"
  ocamlfind ocamlopt -package zarith -linkpkg -I "$lib" -I "$lib/num_impl_zarith" \
    "$lib/extract.cmxa" offset.ml observe.ml -o compare
  ./compare >ocaml
  diff -u ocaml hol
  diff -u ocaml isa
  echo "Both Num selections and OCaml agree on 35 signed inputs. The +1 negative control differs."
)
