module

import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Matches
meta import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Matches
import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Refusals
meta import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Refusals
import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Instances
meta import Silmaril.Logic.Lem.ToIsabelle.Variant.Ground.Instances
import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Links
meta import Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed.Uniform.Links

/-! Replay the kernel-checked source bytes, ground specialization and polymorphic clients. -/

open Silmaril.Logic.Lem Elaboration
open ToIsabelle.Variant.Indexed (exports?)
open ToIsabelle.Variant.Indexed.Example (src g)
open ToIsabelle.Variant.Ground.Example (files checked)

private def grove := "type tree 'a = Tip of 'a | Fork of list ('a * branch (list 'a))
and branch 'a = Bud | Link of tree 'a
"

open Datatype.Indexed.Ground (Plan resolve)

private def specialized (s : Datatype.Indexed.Schema) (sites : List (Core.Ty 0))
    (suffix : Bool) : Check Unit := do
  let names := (List.range sites.length).map fun i => "v" ++ toString i
  let found ← resolve s.heads sites.get
  let P : Plan s.heads :=
    ⟨s.header.modulePath, names, fun k => (found (k.cast (by simp [names]))).val,
      fun k => if suffix then toString k.val else ""⟩
  let _ ← Datatype.Indexed.Ground.specialize P s.labels
  return ()

private def rejected (why : String) : Check Unit → IO Unit
  | .ok _ => throw (IO.userError s!"expected rejection: {why}")
  | .error e => do unless e.message.startsWith why do throw (IO.userError s!"expected {why}, got {e.message}")

private def requests : IO Unit := do
  let vine := fun (w : Nat) => Core.Ty.named ⟨["Vine"], "vine", 1, 1⟩ (fun _ => w) (fun _ => .bool)
  let knot := fun (n : Nat) => Core.Ty.named ⟨["Vine"], "knot", 1, 1⟩ (fun _ => n) (fun _ => .prod .bool .bool)
  let four := [vine 2, knot 3, vine 4, knot 5]
  unless (specialized g.schema four true).isOk do throw (IO.userError "expected four distinct instances")
  rejected "invalid ground constructor names" (specialized g.schema four false)
  rejected "duplicate ground instance" (specialized g.schema (four ++ [vine 2]) true)
  rejected "empty specialization" (specialized g.schema [] false)
  let other := Core.Ty.named ⟨["Other"], "vine", 1, 1⟩ (fun _ => 2) (fun _ => .bool)
  rejected "not a group instance" (specialized g.schema [other, knot 3] true)

private def linked (t : Surface.Target) (ss : Sources) (k : Standard.Linked t ss → IO Unit) : IO Unit :=
  match Standard.linkSources t ss with
  | .ok d => k d
  | .error e => throw (IO.userError e.message)

open ToIsabelle.Variant.Ground.Example.Saved in
private def clients : IO Unit := do
  unless bud?.isSome && fallen?.isSome && (garden? "plant").isSome && (garden? "swap").isSome do
    throw (IO.userError "missing saved translation")
  unless crossed? == some false &&
      (check? (constructors .published ++ data) "bud" (.arr .bool root)).isNone &&
      (check? rules "bud" (.arr .bool child)).isNone &&
      reader? == some false && (check? readerRules "read" (.arr root .bool)).isNone do
    throw (IO.userError "unexpected saved translation")
  unless read?.isSome && (claim? true).isSome && (claim? false).isSome &&
      outerOnly? == some false && probe? 0 && !probe? 1 do
    throw (IO.userError "unexpected pattern guard check")
  IO.println "Translated the saved reader and claims. Rejected a missing inner guard and a guard on another variable."

open ToIsabelle.Variant.Ground.Example.Sprout in
private def instances : IO (String × String) := do
  let [("sprout.lem", before)] := files poly | throw (IO.userError "unexpected original scheme client")
  let after := ((before.replace "forall 'a. " "").replace "vine 2 'a" "vine2").replace "'a" "bool"
  unless [("sprout.lem", after)] == files mono &&
      (tip? [.bool]).isSome && (pick? [.bool]).isSome && got?.isSome &&
      (pick? []).isNone && (pick? [.nat]).isNone && (pick? [.bool, .bool]).isNone do
    throw (IO.userError "unexpected specialization of a saved scheme")
  IO.println "Translated tip and pick at bool and their linked use. Rejected wrong type and arity."
  return (before, after)

open ToIsabelle.Variant.Indexed.Uniform in
private def layers (decl ground : String) : IO Sources := do
  let [("vine.lem", vine), ("graft.lem", graft)] := files original
    | throw (IO.userError "unexpected original polymorphic client")
  let [("vine.lem", base), ("layers.lem", shells), ("graft.lem", use)] := files regular
    | throw (IO.userError "unexpected regular polymorphic client")
  unless decl == vine && ground == base && graft == client "Vine" "vine 2" "knot 3" &&
      use == client "Layers" "vine" "knot" do
    throw (IO.userError "mismatched polymorphic client, declaration or generated core")
  let symbolic := "open import Vine
val fetch : forall ''w 'a. 'a -> vine ''w 'a -> 'a
let fetch d t = match t with | Rise (_, (Load (_, x) : knot (''w + 1) (bool * 'a))) -> x | _ -> d end
"
  rejected "unsupported expression in numeric signature" <|
    (Standard.linkSources .isabelle [("vine.lem", vine), ("lookup.lem", symbolic)]).map (fun _ => ())
  IO.println "Checked the polymorphic Graft sources and the symbolic-width reader diagnostic."
  return [("graft.lem", graft), ("lookup.lem", symbolic), ("ground/layers.lem", shells), ("ground/graft.lem", use)]

public def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "expected a replay directory")
  let root := System.FilePath.mk dir
  let [("vine.lem", decl), ("client.lem", use)] := files src
    | throw (IO.userError "unexpected example files")
  let useGround := (use.replace "vine 2 bool" "vine2").replace "knot 3 (bool * bool)" "knot3"
  let some ground := checked.render | throw (IO.userError "cannot render specialization")
  unless [("vine.lem", ground), ("client.lem", useGround)] == files ToIsabelle.Variant.Ground.Example.src do
    throw (IO.userError "generated files differ from the checked specialization")
  let imported ← IO.FS.readFile (root / "imported.lem")
  let uniform ← layers decl ground
  requests
  clients
  let (sprout, specializedSprout) ← instances
  let [("garden.lem", garden)] := files ToIsabelle.Variant.Ground.Example.Saved.garden
    | throw (IO.userError "unexpected client module")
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
    linked t [("wrapped.lem", "type opt 'a = Absent | Present of 'a\ntype tree = Node of opt tree\n")] fun d => do
      let [f] := d.prepared.groups.indexed | throw (IO.userError "expected an indexed wrapper")
      let tree := Core.Ty.named ⟨["Wrapped"], "tree", 0, 0⟩ Fin.elim0 Fin.elim0
      rejected "recursive nominal wrapper opt" (specialized f.schema [tree] false)
    linked t [("vine.lem", ground), ("client.lem", useGround)] fun d => do
      unless (ToIsabelle.Variant.Ground.exports? checked d).isSome do
        throw (IO.userError "changed specialization schema")
    for body in [ground.replace "Leaf of bool | Rise of (bool * knot3)" "Rise of (bool * knot3) | Leaf of bool",
        ground.replace "(bool * knot3)" "bool * knot3", ground.replace "Back" "Return"] do
      linked t [("vine.lem", body)] fun d => do
        if (ToIsabelle.Variant.Ground.exports? checked d).isSome then
          throw (IO.userError "accepted a different specialized declaration")
    for (file, body) in [("grove.lem", grove), ("imported.lem", imported)] do
      linked t [(file, body)] fun d => do
        let [f] := d.prepared.groups.indexed | throw (IO.userError s!"unexpected group in {file}")
        unless (exports? d f.schema).isSome do throw (IO.userError s!"missing exports in {file}")
        if file == "grove.lem" then
          let member := fun (name : String) (a : Core.Ty 0) =>
            Core.Ty.named ⟨["Grove"], name, 1, 0⟩ Fin.elim0 (fun _ => a)
          rejected "missing specialization" (specialized f.schema [member "tree" .bool, member "branch" (.list .bool)] false)
  IO.println "Both Standard selections checked Vine, its specialization, schema mutations, wrappers and two more indexed groups."
  for (file, body) in uniform ++ files src ++ [("grove.lem", grove),
      ("sprout.lem", sprout), ("ground/sprout.lem", specializedSprout),
      ("garden.lem", garden), ("ground/garden.lem", garden), ("ground/vine.lem", ground), ("ground/client.lem", useGround)] do
    IO.FS.writeFile (root / file) body
