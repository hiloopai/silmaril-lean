module

import Silmaril.Logic.Lem.Library.Word.SizeTests
meta import Silmaril.Logic.Lem.Library.Word.SizeTests
import Silmaril.Logic.Lem.Library.Word.SequenceTests
meta import Silmaril.Logic.Lem.Library.Word.SequenceTests

/-! Parse the entire pinned files, check every fixed size, then replay the
selected primitives, overloads, comparison assertions and clients on both targets. -/

open Silmaril.Logic.Lem Elaboration Library.Word

private def must (b : Bool) (msg : String) : Check Unit :=
  if b then .ok () else reject default msg

private def sizes (t : Surface.Target) (f : Surface.File) : Check Unit := do
  let names := widths.map fun n => "ty" ++ toString n
  let mut declared := []
  let mut mapped := []
  let mut instances := []
  for d in f.decls do
    match d.val with
    | .types [⟨x, [], none, .opaque⟩] => declared := x.val :: declared
    | .directive (.typeRep dst x [] ⟨_, .backend target []⟩) =>
      if dst == t then
        must (components x == ["ty" ++ target]) "wrong backend width"
        mapped := x.root.val :: mapped
    | .instanceDef false none c ⟨_, .app x []⟩ [.plain .all defn] =>
      if components c == ["Size"] then
        let some (key, e) := bindingRhs defn | reject d.span "missing size"
        let .lit (.num _ n) := e.val | reject d.span "nonliteral size"
        must (key.val == "size" && components x == ["ty" ++ toString n]) "wrong Size body"
        instances := x.root.val :: instances
    | _ => pure ()
  must (declared.reverse == names) "wrong nominal widths"
  must (mapped.reverse == names) "wrong represented widths"
  must (instances.reverse == names) "wrong Size instances"

private def numSlice (f : Surface.File) : Surface.File :=
  { f with decls := f.decls.filter fun d => match d.val with
    | .types [x] => ["int32", "int64", "natural", "integer"].contains x.name.val
    | .spec x .. => ["natFromNumeral", "integerFromNumeral", "int32FromNumeral",
        "int64FromNumeral", "integerFromNatural", "naturalFromNumeral", "int32Less", "int64Less", "natLess", "integerNegate"].contains x.val
    | .classDef _ x .. => ["NumNegate", "Numeral"].contains x.val
    | .instanceDef _ _ cls ⟨_, .app x []⟩ _ =>
      (components cls == ["NumNegate"] && x.root.val == "integer") ||
      components cls == ["Numeral"] && ["nat", "natural", "integer", "int32", "int64"].contains x.root.val
    | _ => false }

private def wrappers := ["wordFromInteger", "wordFromNatural", "wordToHex", "size", "size_itself", "size_test_fn"]

private def slice (b : Backend) (owner : String) (f : Surface.File) : Check Surface.File := do
  let t := b.target
  let ops := catalogue.filter fun e => e.enabled t && e.owner == [owner]
  let names := ops.map Symbol.name
  let mut vals := []
  let mut reps := []
  let mut keep := []
  for d in f.decls do
    if !active t d.val then continue
    match d.val with
    | .modules .openImport paths =>
      let deps := paths.filter (fun p => components p == ["Num"] || components p == ["Bool"])
      must (deps.length == 2) "missing Bool or Num import"
      keep := {d with val := .modules .openImport deps} :: keep
    | .classDef _ x .. =>
      if (owner == "Machine_word" && x.val == "Size") || (owner == "Word" && x.val.startsWith "Word") then
        keep := d :: keep
    | .instanceDef _ _ cls ty _ =>
      let byte := match ty.val with | .app x [] => components x == ["ty8"] | _ => false
      if owner == "Machine_word" && (components cls == ["Numeral"] || (components cls == ["Size"] && byte)) then
        keep := d :: keep
      if owner == "Word" && cls.root.val.startsWith "Word" then
        if let .app x [] := ty.val then
          if ["int32", "int64"].contains x.root.val then keep := d :: keep
    | .types [decl] => if (opaque? Clients.byte decl).isSome then keep := d :: keep
    | .backendModules .. | .directive (.renameModule ..) => keep := d :: keep
    | .directive (.sorts _ id ..) | .directive (.typeRep _ id ..) =>
      if ["mword", "itself", "ty8"].contains id.root.val then keep := d :: keep
    | .spec x .. =>
      if names.contains x.val then
        vals := x.val :: vals
        keep := d :: keep
      else if wrappers.contains x.val then keep := d :: keep
    | .directive (.termRep dst .function id ps rhs) =>
      if dst == t && names.contains id.root.val then
        let some e := find? t [owner, id.root.val] | reject d.span "missing primitive"
        must (Template.read ps rhs == some (e.template t)) ("wrong template for " ++ e.name)
        reps := id.root.val :: reps
        keep := d :: keep
    | .claim _ _ x _ =>
      if owner == "Machine_word" && (x.val.startsWith "signedLess" || x.val.startsWith "unsignedLess") then
        keep := d :: keep
    | .value _ =>
      let some keys := inactiveBindings d.val | reject d.span "unclassified definition"
      must (!keys.any names.contains) "catalogue overlaps selected source body"
      if keys.any wrappers.contains then keep := d :: keep
    | _ => pure ()
  for xs in [vals, reps] do
    must (xs.length == names.length && names.all xs.contains) ("missing or repeated site in " ++ owner)
  return {f with decls := keep.reverse}

private def fixedClient := "
open import Word Num
let x : int32 = 2147483648
let y : int64 = 9223372036854775808
assert signed32 : int32Less (x asr 32) (x lsr 32)
assert signed64 : int64Less (y asr 64) (y lsr 64)
assert bits32 : int32Less (x land (lnot x)) ((x lxor x) lor ((1 : int32) lsl 1))
assert bits64 : int64Less (y land (lnot y)) ((y lxor y) lor ((1 : int64) lsl 1))"

private def audit (b : Backend) (word mw num boolFile : Surface.File) : Check Unit := do
  sizes b.target mw
  let a ← slice b "Word" word
  let m ← slice b "Machine_word" mw
  let clients ← parseSources [("client.lem", Clients.client), ("fixed.lem", fixedClient),
    ("sized.lem", SizeTests.client ++ "
let signed : mword ty8 = wordFromInteger 129
let naturalVal : mword ty8 = wordFromNatural 2
assert casts : signedLess signed naturalVal")]
  let boolSlice := { boolFile with decls := boolFile.decls.filter fun d => match d.val with
    | .spec x .. => x.val == "not"
    | .value _ => inactiveBindings d.val == some ["not"]
    | _ => false }
  let out ← Clients.run b (boolSlice :: numSlice num :: a :: m :: clients)
  let fields := [true, false, true, b.target == .isabelle]
  let fixed := [true, true, true, true]
  let sized := [true, true, false, true, true, true]
  must (out == List.replicate 12 true ++ fields ++ fixed ++ sized) s!"unexpected results {out}"

private def sequenceSlice (t : Surface.Target) (maybeFile word : Surface.File) : Check Unit := do
  let typeOnly (f : Surface.File) (name : String) : Surface.File :=
    { f with decls := f.decls.filterMap fun d => match d.val with
      | .types [x] => if x.name.val == name then some d else none
      | .modules .openImport paths =>
        let keep := paths.filter fun p => components p == ["Maybe"]
        if keep.isEmpty then none else some {d with val := .modules .openImport keep}
      | _ => none }
  must (← SequenceTests.run t [typeOnly maybeFile "maybe", typeOnly word "bitSequence"])
    "wrong BitSeq constructor or pattern value"

private def source (dir name hash : String) : IO Surface.File := do
  let path := System.FilePath.mk dir / "library" / name
  let result ← IO.Process.run {cmd := "sha256sum", args := #[path.toString]}
  unless result.startsWith (hash ++ " ") do throw (IO.userError ("wrong pin for " ++ name))
  IO.ofExcept ((Surface.parseFileNamed name (← IO.FS.readFile path)).mapError toString)

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a pinned Lem checkout")
  let boolFile ← source path "bool.lem" "f24f9e77794238ec8c37323348810fdb1c5e6aa87a9131e8f5912320af7e35db"
  let num ← source path "num.lem" "68851771fe0e3bf06d3bae64d73da1d69af1ed09753239e428246284df926b22"
  let w ← source path "word.lem" "b6a39bdffa03da1e32ca4b9e74fec97bbeee36049dd7bf356872ce4c09fd415a"
  let m ← source path "machine_word.lem" "26b102c08b60002a26aa6443024a39aab900c23b5b02f7a26d00105cd8a730dd"
  let maybeFile ← source path "maybe.lem" "c77455792cf7a2f999809105126e886b3b79847ece2e6b9b7c069f11ec0e3340"
  IO.println s!"Parsed {w.decls.length} Word and {m.decls.length} Machine_word declarations"
  for b in [Clients.hol, .isabelle] do
    IO.ofExcept ((audit b w m num boolFile).mapError toString)
    IO.ofExcept ((sequenceSlice b.target maybeFile w).mapError toString)
    IO.println s!"{repr b.target} checked BitSeq, 312 widths, {(catalogue.filter (·.enabled b.target)).length} externals, twelve release assertions and fourteen client assertions"
