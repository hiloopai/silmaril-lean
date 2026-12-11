module

import tests.lem.library.words.Logical
meta import tests.lem.library.words.Logical
import Silmaril.Logic.Lem.Library.Word.Mixed.Defs
meta import Silmaril.Logic.Lem.Library.Word.Mixed.Defs
import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
meta import Silmaril.Logic.Lem.Library.Word.Agreement.Joint.Defs
import Silmaril.Logic.Lem.Library.Word.Bodies.Source
meta import Silmaril.Logic.Lem.Library.Word.Bodies.Source
import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
meta import Silmaril.Logic.Lem.Recursion.Spine.Ordered.Boundary.Examples
import tests.lem.standard.Logical
meta import tests.lem.standard.Logical

/-! Link unchanged Machine_word with or without Word and all nine imports.
The Python runner verifies the source bundle before invoking Lean.
The mathematical supplies are for checking and linking only. -/

open Silmaril.Logic.Lem Elaboration Library.Word

private def must (b : Bool) (msg : String) : Check Unit :=
  if b then .ok () else reject default msg

private def expected (t : Surface.Target) (file : Surface.File) (owner : String) : List Key :=
  file.decls.filterMap fun item => do
    guard (active t item.val)
    let .claim _ _ x _ := item.val | none
    return [owner, x.val]

/-- The inverse lemma binds s, bl and an unused i. Its checked matrix
must keep i at a free type parameter and mention only the first two locals. -/
private def inverseSchema {w} (o : Obligation w) : Bool :=
  match o.body with
  | .concrete _ => false
  | .schema ls ds _ _ c =>
    ls == ["s", "bl", "i"] && ds.params.length == 1 &&
      (match List.ofFn ds.ctx with
       | [.bool, .list .bool, .param k] => k.val == 0
       | _ => false) &&
      readsInput c.term.erase 0 && readsInput c.term.erase 1 && !readsInput c.term.erase 2

open Bodies Recursion.Spine.Ordered.Boundary in
/-- The release infers a polymorphic padding helper. The other three
recursive bindings and the public operations below are monomorphic. -/
private def wordBindings : List (String × Core.Scheme) :=
  let ops : List Operation := [.fromList, .listBits, .clean, .invert, .shift, .left, .right,
    .resize, .readList, .writeList, .read, .write, .unaryOp, .binaryOp]
  let recs : List Recurrence := [.accumulator, .digits]
  let bin := seq.arr (seq.arr seq)
  ops.map (fun o => (o.name, ⟨0, o.ty⟩)) ++ recs.map (fun r => (r.name, ⟨0, r.ty⟩)) ++
    (["bitSeqDiv", "bitSeqMod", "bitSeqAnd", "bitSeqOr", "bitSeqXor"].map fun name => (name, ⟨0, bin⟩)) ++
    [("bitSeqBinop", ⟨0, Examples.opTy.arr bin⟩),
     ("bitSeqBinopAux", ⟨0, Examples.bothTy⟩), (Recurrence.padding.name, ⟨1, Examples.padTy⟩)]

/-- Check the entire release root, all selected claims, and the four
typed clients together. No mathematical operation is evaluated. -/
private def checkMachine (t : Surface.Target) (imports : List Surface.File)
    (m : Surface.File) (word? : Option Surface.File) : Check Nat := do
  let some cls := Mixed.client.val[2]? | reject default "missing mixed client"
  let fs := imports ++ word?.toList ++ [m, cls]
  let profile := {Tests.Standard.mathematical t with words? := some Tests.Words.release}
  (Standard.linkFiles t fs (profile := profile)).bind fun ⟨p, d⟩ => do
    must (widths.all fun n => (Standard.wordProfile p.size).lookup ("ty" ++ toString n) == some n)
      "lost nominal width"
    let owners := if word?.isSome then [["Word"], ["Machine_word"]] else [["Machine_word"]]
    for e in catalogue.filter (fun e => e.enabled t && owners.contains e.owner) do
      must (d.files.jobs.any (Agreement.declares t e)) ("missing primitive job for " ++ e.name)
      must (Shallow.value? d e.key e.scheme).isSome ("missing binding for " ++ e.name)
    for wide in [true, false] do
      for sign in [true, false] do
        must (Shallow.value? d ["Client", Mixed.name wide sign] (Mixed.scheme wide)).isSome "lost typed cast"
    let injection := ["Machine_word", "ocaml_inject"]
    must (d.world.vacant injection &&
      ((publicNames d.exports).unavailableAt injection).map Signature.scheme == some ocamlInjection)
      "lost type-only OCaml injection"
    let obligations := d.obligations
    if let some f := word? then
      must (Representation.discover? p.groups).isSome "lost BitSeq schemas"
      for (name, sch) in wordBindings do
        must (Shallow.value? d ["Word", name] sch).isSome ("missing typed Word export " ++ name)
      let ws := obligations.filter fun c => c.key.head? == some "Word"
      must (ws.length == 216 && ws.map (·.key) == expected t f "Word") "wrong Word obligations"
      let [inverse] := ws.filter fun c => c.key == ["Word","boolListFromInteger_inverse_2"]
        | reject default "missing inverse lemma"
      must (inverseSchema inverse) "wrong scope, types or variable use in the inverse lemma"
    let cs := obligations.filter fun c => c.key.head? == some "Machine_word"
    let claims := cs.map (·.key)
    must (cs.all (·.concrete?.isSome) && claims.length == (if t == .hol then 50 else 51) &&
      claims == expected t m "Machine_word") "wrong selected Machine_word claims"
    return claims.length

public def main (args : List String) : IO Unit := do
  let (path, both) ← match args with
    | [path] => pure (path, false)
    | [path, "--word"] => pure (path, true)
    | _ => throw (IO.userError "expected a pinned Lem checkout and optional --word")
  let names := ["bool", "basic_classes", "function", "maybe", "num", "tuple", "list", "string", "show", "machine_word"]
  let read (mod : String) : IO Surface.File := do
    let name := mod ++ ".lem"
    let path := System.FilePath.mk path / "library" / name
    IO.ofExcept ((Surface.parseFileNamed name (← IO.FS.readFile path)).mapError toString)
  let files ← names.mapM read
  let word? ← if both then some <$> read "word" else pure none
  let m :: tail := files.reverse | throw (IO.userError "missing file")
  for t in ([.hol, .isabelle] : List Surface.Target) do
    let r ← IO.ofExcept ((checkMachine t tail.reverse m word?).mapError toString)
    IO.println s!"{repr t} linked all 312 widths, four clients and {r} original Machine_word claims"
    if both then IO.println s!"Checked {wordBindings.length} Word schemes and all 216 obligations with the original polymorphic inverse lemma"
    (← IO.getStdout).flush
