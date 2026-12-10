module

import Silmaril.Logic.Lem.Library.Word.Bodies.Examples
meta import Silmaril.Logic.Lem.Library.Word.Bodies.Examples
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Library.Word.Canonical
meta import Silmaril.Logic.Lem.Library.Word.Canonical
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
      let deps := paths.filter (fun p => ["Num", "Bool", "Maybe"].contains p.root.val)
      must (deps.length == if owner == "Word" then 3 else 2) "missing slice import"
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
    | .types [decl] =>
      if (opaque? Clients.byte decl).isSome || decl.name.val == "bitSequence" then keep := d :: keep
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

private def audit (b : Backend) (word mw num boolFile maybeFile : Surface.File) : Check Unit := do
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
  let maybeFile := {maybeFile with decls := maybeFile.decls.filter fun d => match d.val with
    | .types [x] => x.name.val == "maybe"
    | _ => false }
  let files := boolSlice :: numSlice num :: maybeFile :: a :: m :: clients
  let out ← (Standard.linkFiles b.target files).bind fun ⟨p, dev⟩ => do
    let some shape := Representation.discover? p.groups | reject default "missing BitSeq schemas"
    let some x := Shallow.value? dev ["Client", "x"] ⟨0, mword (indexTy "ty8")⟩
      | reject default "missing nominal word"
    if width : (Standard.wordProfile p.size).lookup "ty8" = some 8 then
      let e := shape.toShapes.machine p.machine width
      let y := shape.iso.symm (e.symm (x.apply Fin.elim0)).val
      must (y == ⟨some 8, true, []⟩) "wrong canonical representation of the linked byte 255"
      return dev.claims.map Claim.run
    else reject default "wrong prepared width"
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

/-- Keep the original bindings and narrow the imports. The recursive
list checker needs a signature for dest_init_aux. -/
private def bodySlice (f : Surface.File) (uses names carriers : List String) : Surface.File :=
  { f with decls := f.decls.filterMap fun d => match d.val with
    | .modules .openImport paths =>
      let kept := paths.filter fun p => uses.contains p.root.val
      if kept.isEmpty then none else some {d with val := .modules .openImport kept}
    | .types [decl] => if names.contains decl.name.val then some d else none
    | .spec x .. => if names.contains x.val then some d else none
    | .classDef flag x p methods =>
      if !names.contains x.val then none else if x.val == "Ord" then
        some {d with val := .classDef flag x p (methods.filter (·.name.val != "compare"))}
      else some d
    | .instanceDef df q cls ty fields => do
      let .app x [] := ty.val | none
      guard (names.contains cls.root.val && carriers.contains x.root.val)
      -- Drop only the three-way comparison from Basic_classes.Ord and
      -- Num's nat instance. Keep the exact four Boolean comparisons.
      if cls.root.val == "Ord" then
        guard (components x == ["nat"])
        let kept := fields.filter fun v => inactiveBindings (.value v) != some ["compare"]
        return {d with val := .instanceDef df q cls ty kept}
      return d
    | .value (.inline ..) => none
    | .value _ => do
      guard ((inactiveBindings d.val).any (·.any names.contains))
      return d
    | _ => none }

private def bodyFiles (boolFile basic maybeFile tuple num ls word : Surface.File) : Check (List Surface.File) := do
  let boolean := bodySlice boolFile [] ["not", "<->"] []
  let classes := bodySlice basic ["Bool"] ["Eq", "Ord"] ["bool"]
  let maybeFile := bodySlice maybeFile [] ["maybe", "isNothing"] []
  let tuple := bodySlice tuple [] ["fst", "snd"] []
  let num := bodySlice num ["Basic_classes"]
    ["Numeral", "natFromNumeral", "NumAdd", "natAdd", "NumMinus", "natMinus",
     "Ord", "natLess", "natLessEqual", "natGreater", "natGreaterEqual"] ["nat"]
  let ls := bodySlice ls ["Maybe", "Num", "Basic_classes", "Tuple"]
    ["::", "++", "reverseAppend", "reverse", "map_tr", "count_map", "map", "length",
     "dest_init_aux", "dest_init", "splitAtAcc", "splitAt", "take", "drop", "splitWhile_tr", "splitWhile", "dropWhile"] []
  let aux ← Surface.parseFileNamed "list.lem"
    "val dest_init_aux : forall 'a. list 'a -> 'a -> list 'a -> list 'a * 'a"
  let word := bodySlice word ["Maybe", "Bool", "List", "Num", "Basic_classes"]
    ["bitSequence", "bitSeqNot", "WordNot", "bitSeqFromBoolList", "resizeBitSeq", "cleanBitSeq", "bitSeqArithmeticShiftRight",
     "WordAsr"] ["bitSequence"]
  let client ← Surface.parseFileNamed "client.lem" "
open import Word Maybe
val invert : bitSequence -> bitSequence
let invert x = lnot x
val finite : nat -> bitSequence -> bitSequence
let finite n x = resizeBitSeq (Just n) x
val unlimited : bitSequence -> bitSequence
let unlimited x = resizeBitSeq Nothing x
val shift : bitSequence -> nat -> bitSequence
let shift x n = x asr n
val empty : list bool -> bool
let empty xs = isNothing (bitSeqFromBoolList xs)
val fromBits : list bool -> bitSequence
let fromBits xs = match bitSeqFromBoolList xs with
  | Nothing -> BitSeq Nothing false []
  | Just x -> x end"
  return [boolean, classes, maybeFile, tuple, num, {ls with decls := aux.decls ++ ls.decls}, word, client]

private def withWidths (t : Surface.Target) (files : List Surface.File) :
    Check (Σ p : Standard.Prepared t, DevelopmentWith p.rules p.types files) := do
  let p ← Standard.prepare t files
  let hooks := {p.hooks with
    expression := fun w hr hd => Bodies.Site.resizeHint (p.hooks.expression w hr hd)}
  return ⟨p, ← linkFilesWith p.rules p.types hooks files⟩

private def checkBodies (t : Surface.Target) (files : List Surface.File) : Check Unit :=
  (withWidths t files).bind fun ⟨plan, dev⟩ => do
    let some s := Representation.discover? plan.groups | reject default "wrong BitSeq schemas"
    let a := Representation.bitSequence
    let some f := Shallow.value? dev ["Client", "invert"] ⟨0, .arr a a⟩ | reject default "missing invert"
    let some g := Shallow.value? dev ["Client", "fromBits"] ⟨0, .arr (.list .bool) a⟩ | reject default "missing fromBits"
    let some h := Shallow.value? dev ["Word", "cleanBitSeq"] ⟨0, .arr a a⟩ | reject default "missing clean"
    let some r := Shallow.value? dev ["Client", "shift"] ⟨0, .arr a (.arr .nat a)⟩ | reject default "missing shift"
    let some e := Shallow.value? dev ["Client", "empty"] ⟨0, .arr (.list .bool) .bool⟩ | reject default "missing empty"
    let some u := Shallow.value? dev ["Client", "unlimited"] ⟨0, .arr a a⟩ | reject default "missing unlimited"
    let some z := Shallow.value? dev ["Client", "finite"] ⟨0, .arr .nat (.arr a a)⟩ | reject default "missing finite"
    let unlimited := u.apply Fin.elim0
    let finite := z.apply Fin.elim0
    let invert := f.apply Fin.elim0
    let fromBits := g.apply Fin.elim0
    let clean := h.apply Fin.elim0
    let shift := r.apply Fin.elim0
    let empty : List Bool → Bool := e.apply Fin.elim0
    let samples := (List.range 4).flatMap fun n => (List.range (2^n)).map fun k => toBl (BitVec.ofNat n k)
    for bs in samples do
      must (empty bs == bs.isEmpty) "wrong option tag"
      if let some x := BitSeq.fromBoolList bs then
        must (s.iso.symm (fromBits bs) == x) "wrong sign or prefix"
      for n in [none, some 0, some 1, some 3, some 5] do
        for sign in [false, true] do
          let x : BitSeq := ⟨n, sign, bs⟩
          let v := s.iso x
          must (s.iso.symm (invert v) == x.complement) s!"lnot on {repr x}"
          must (s.iso.symm (clean v) == x.clean) s!"cleanBitSeq on {repr x}"
          must (s.iso.symm (unlimited v) == BitSeq.resize none x) s!"unbounded resize on {repr x}"
          for k in ([0, 1, 2, 7] : List Nat) do
            must (s.iso.symm (finite k v) == BitSeq.resize (some k) x) s!"resize to {k} on {repr x}"
            must (s.iso.symm (shift v k) == x.shiftArithmetic k) s!"asr by {k} on {repr x}"

open Core Library.Word.Bodies in
/-- Read the actual function bodies from the complete, hash-checked
file. The specialized sites carry the certified import implementations. -/
private def checkConversions (t : Surface.Target) (file : Surface.File) : Check Unit := do
  let s := Examples.shapes
  let binding (name : String) := do
    let found := file.decls.filterMap fun d => match d.val with
      | .value (.plain .all b) | .value (.recursive .all [b]) =>
        if Recursion.Source.name b == name then some b else none
      | _ => none
    let [b] := found | reject default ("missing or repeated Word." ++ name)
    return b
  let r := integerSite s t
  let w := naturalSite s t
  let readStep : (Int → List Bool → Int) → Int → List Bool → Int :=
    r.eval (← functional r (visible true) (← binding "integerFromBoolListAux") auxTy)
  let writeStep : Digits → Digits :=
    w.eval (← functional w (writeNames false) (← binding "boolListFromNatural") digitsTy)
  let op (d : Operation) (ns : Namespace) : Check (Den Examples.base d.ty) := do
    let v := d.parent s t
    return v.eval (← v.check (← binding d.name) d.ty true ns)
  let readList : Bool × List Bool → Int ← op .readList (visible true)
  let writeList : Int → Bool × List Bool ← op .writeList (writeNames true)
  let read : Den Examples.base seq → Int ← op .read (visible true)
  let write : Den Examples.base (opt .nat) → Int → Den Examples.base seq ← op .write (writeNames true)
  let f (i : Int) (l : List Bool) := i - l.length
  must (readStep f (-3) [] == -3 && readStep f (-3) [true,false] == -6 &&
    readStep f (-3) [false,true] == -7) "wrong accumulator clause"
  let g (a : List Bool) (n : Nat) := (n == 3) :: a
  must (writeStep g [true,false] 0 == [false,true] && writeStep g [] 6 == [true,false] &&
    writeStep g [] 7 == [true,true]) "wrong digit recursion"
  for i in ([-1932, -257, -6, -5, -1, 0, 1, 5, 128, 343] : List Int) do
    let bs := writeList i
    must (bs == ((BitSeq.infinite i).sign,(BitSeq.infinite i).low) && readList bs == i)
      s!"wrong signed list for {i}"
    for l in ([none, some 0, some 1, some 3, some 8, some 64] : List (Option Nat)) do
      let x := write (option s .nat l) i
      let y := BitSeq.fromInteger l i
      must ((iso s).symm x == y && read x == y.toInteger) s!"wrong signed word for {i}"

private def source (dir name hash : String) : IO Surface.File := do
  let path := System.FilePath.mk dir / "library" / name
  let result ← IO.Process.run {cmd := "sha256sum", args := #[path.toString]}
  unless result.startsWith (hash ++ " ") do throw (IO.userError ("wrong pin for " ++ name))
  let input ← IO.FS.readFile path
  for (file, literal) in Bodies.Text.excerpts do
    if file == name && !input.contains literal then
      throw (IO.userError s!"missing literal in {name}: {literal.take 64}")
  IO.ofExcept ((Surface.parseFileNamed name input).mapError toString)

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a pinned Lem checkout")
  let boolFile ← source path "bool.lem" "f24f9e77794238ec8c37323348810fdb1c5e6aa87a9131e8f5912320af7e35db"
  let num ← source path "num.lem" "68851771fe0e3bf06d3bae64d73da1d69af1ed09753239e428246284df926b22"
  let w ← source path "word.lem" "b6a39bdffa03da1e32ca4b9e74fec97bbeee36049dd7bf356872ce4c09fd415a"
  let m ← source path "machine_word.lem" "26b102c08b60002a26aa6443024a39aab900c23b5b02f7a26d00105cd8a730dd"
  let maybeFile ← source path "maybe.lem" "c77455792cf7a2f999809105126e886b3b79847ece2e6b9b7c069f11ec0e3340"
  let basic ← source path "basic_classes.lem" "5a0f9abe297be8ea1b7922014cacba9754ea9d7e32e3347d208be671e7bc6c79"
  let tuple ← source path "tuple.lem" "fe6161fbc2c10a93e14a6cc2fd88270fd491cd95a17d743cb746bbdd2df19ad3"
  let ls ← source path "list.lem" "93ef11dbc89df5fb7fec9e598b743b93691179a5c5548c7d6e70fafa758fc04e"
  let files ← IO.ofExcept ((bodyFiles boolFile basic maybeFile tuple num ls w).mapError toString)
  IO.println s!"Parsed {w.decls.length} Word and {m.decls.length} Machine_word declarations"
  for b in [Clients.hol, .isabelle] do
    IO.ofExcept ((audit b w m num boolFile maybeFile).mapError toString)
    IO.ofExcept ((sequenceSlice b.target maybeFile w).mapError toString)
    IO.println s!"{repr b.target} checked BitSeq, 312 widths, {(catalogue.filter (·.enabled b.target)).length} externals, twelve release assertions and fourteen client assertions"
    IO.ofExcept ((checkConversions b.target w).mapError toString)
    IO.println s!"{repr b.target} checked both recursive equations and ten signed conversions at six lengths"
    IO.ofExcept ((checkBodies b.target files).mapError toString)
    IO.println s!"{repr b.target} compared 15 lists and 150 signed sequences with the linked Word bodies"
