module

import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Example
meta import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Example

/-! Replay the exact kernel-checked source bytes and a separate ground specialization. -/

open Silmaril.Logic.Lem Elaboration
open ToIsabelle.Variant.Indexed (exports?)
open ToIsabelle.Variant.Indexed.Example (src g)

private def sources {ss : Sources} (_ : Shallow.Parsed ss) := ss

private def ground := "type vine2 = Leaf of bool | Rise of (bool * knot3)
and knot3 = Load of (bool * bool) | Back of list vine2
"

private def grove := "type tree 'a = Tip of 'a | Fork of list ('a * branch (list 'a))
and branch 'a = Bud | Link of tree 'a
"

private def linked (t : Surface.Target) (ss : Sources) (k : Standard.Linked t ss → IO Unit) : IO Unit :=
  match Standard.linkSources t ss with
  | .ok d => k d
  | .error e => throw (IO.userError e.message)

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a replay directory")
  let root := System.FilePath.mk dir
  let [("vine.lem", decl), ("client.lem", use)] := sources src
    | throw (IO.userError "unexpected example files")
  let useGround := (use.replace "vine 2 bool" "vine2").replace "knot 3 (bool * bool)" "knot3"
  let imported ← IO.FS.readFile (root / "imported.lem")
  for t in [Surface.Target.isabelle, .hol] do
    let check := fun (a b label : String) (want : Bool) => do
      linked t [("vine.lem", a), ("client.lem", b)] fun d => do
        unless d.development.claims.map Claim.run == [true, false] &&
            (exports? d g.schema).isSome == want do
          throw (IO.userError s!"unexpected assertion outcomes or indexed layout for {label}")
    check decl use "original" true
    check (decl.replace "''w + 1" "''w + 2") (use.replace "knot 3" "knot 4") "larger width" false
    check (decl.replace "bool * 'a" "'a * bool") use "swapped arguments" false
    check ground useGround "ground" false
    for (file, body) in [("grove.lem", grove), ("imported.lem", imported)] do
      linked t [(file, body)] fun d => do
        let [f] := d.prepared.groups.indexed | throw (IO.userError s!"unexpected group in {file}")
        unless (exports? d f.schema).isSome do throw (IO.userError s!"missing exports in {file}")
  IO.println "Both Standard selections checked four clients and two additional indexed groups."
  for (file, body) in sources src ++ [("grove.lem", grove),
      ("ground/vine.lem", ground), ("ground/client.lem", useGround)] do
    IO.FS.writeFile (root / file) body
