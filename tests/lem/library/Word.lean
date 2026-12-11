module

import Silmaril.Logic.Lem.Library.Word.FromNumbers.Defs
meta import Silmaril.Logic.Lem.Library.Word.FromNumbers.Defs
import tests.lem.library.words.Logical
meta import tests.lem.library.words.Logical
import Silmaril.Logic.Lem.Library.Word.Mixed.Defs
meta import Silmaril.Logic.Lem.Library.Word.Mixed.Defs
import tests.lem.library.numbers.Logical
meta import tests.lem.library.numbers.Logical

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

/-- Link each fixed-size declaration with its actual instance and both
representation sites. The executable Standard profile has one size per run. -/
private def runWidths (t : Surface.Target) (m num : Surface.File) : Check Unit := do
  let num := {num with decls := num.decls.filter fun d => match d.val with
    | .spec x .. => x.val == "natFromNumeral"
    | .classDef _ x .. => x.val == "Numeral"
    | .instanceDef _ _ cls ⟨_, .app x []⟩ _ => components cls == ["Numeral"] && components x == ["nat"]
    | _ => false }
  let methods := ["native_size", "size", "size_itself", "the_value", "wordFromBitlist", "word_length", "lsb"]
  for n in widths do
    let name := "ty" ++ toString n
    let types := ["mword", "itself", name]
    let decls := m.decls.filterMap fun d => match d.val with
      | .modules .openImport paths =>
        some {d with val := .modules .openImport (paths.filter fun x => x.root.val == "Num")}
      | .classDef _ x .. => if x.val == "Size" then some d else none
      | .types [x] => if types.contains x.name.val then some d else none
      | .instanceDef _ _ cls ⟨_, .app x []⟩ _ =>
        if components cls == ["Size"] && components x == [name] then some d else none
      | .directive (.sorts _ id ..) | .directive (.typeRep _ id ..) =>
        if types.contains id.root.val then some d else none
      | .spec x .. => if methods.contains x.val then some d else none
      | .value _ => if (inactiveBindings d.val).any (·.any methods.contains) then some d else none
      | .directive (.termRep _ .function id ..) => if methods.contains id.root.val then some d else none
      | _ => none
    let client ← Surface.parseFileNamed "width.lem" s!"open import Machine_word
let count = size_itself (the_value : itself {name})
let one : mword {name} = wordFromBitlist [true]
let found = word_length one
assert low : lsb one"
    let _ ← (Standard.linkFiles t [num, {m with decls}, client]).bind fun ⟨_,dev⟩ => do
      must (dev.claims.map Claim.run == [true]) ("lost low bit for " ++ name)
      for method in ["count", "found"] do
        let some x := Shallow.value? dev ["Width", method] ⟨0, .nat⟩ | reject default "missing width"
        let value : Nat := x.apply Fin.elim0
        must (value == n) ("wrong width for " ++ name)
    pure ()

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

private def slice (b : Backend) (owner : String) (f : Surface.File) (allWidths := false) : Check Surface.File := do
  let t := b.target
  let profile := if allWidths then Tests.Words.release.profile else Clients.byte
  let ops := catalogue.filter fun e => e.enabled t && e.owner == [owner]
  let wrappers := if allWidths then "mwordEq" :: wrappers else wrappers
  let names := ops.map Symbol.name
  let mut vals := []
  let mut reps := []
  let mut keep := []
  for d in f.decls do
    if !active t d.val then continue
    match d.val with
    | .modules .openImport paths =>
      let deps := paths.filter (fun p => ["Num", "Bool", "Maybe"].contains p.root.val ||
        (allWidths && p.root.val == "Basic_classes"))
      must (deps.length == if owner == "Word" || allWidths then 3 else 2) "missing slice import"
      keep := {d with val := .modules .openImport deps} :: keep
    | .classDef _ x .. =>
      if (owner == "Machine_word" && x.val == "Size") || (owner == "Word" && x.val.startsWith "Word") then
        keep := d :: keep
    | .instanceDef _ _ cls ty _ =>
      let index := match ty.val with
        | .app x [] => (components x).length == 1 && (profile.lookup x.root.val).isSome
        | _ => false
      let keepInstance := (allWidths && components cls == ["Eq"]) ||
        components cls == ["Numeral"] || (components cls == ["Size"] && index)
      if owner == "Machine_word" && keepInstance then
        keep := d :: keep
      if owner == "Word" && cls.root.val.startsWith "Word" then
        if let .app x [] := ty.val then
          if ["int32", "int64"].contains x.root.val then keep := d :: keep
    | .types [decl] =>
      if (opaque? profile decl).isSome || decl.name.val == "bitSequence" then keep := d :: keep
    | .backendModules .. | .directive (.renameModule ..) => keep := d :: keep
    | .directive (.sorts _ id ..) | .directive (.typeRep _ id ..) =>
      if ["mword", "itself"].contains id.root.val || (profile.lookup id.root.val).isSome then
        keep := d :: keep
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
      if allWidths && (x.val.startsWith "zext_test_" || x.val.startsWith "sext_test_") then
        keep := d :: keep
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

/-- Retain every Size instance at once and type-check the original
widening and narrowing assertions. This profile is for linking only. -/
private def checkSimultaneous (b : Backend) (m num boolFile basic : Surface.File) : Check Unit := do
  let m ← slice b "Machine_word" m true
  let some cls := Mixed.client.val[2]? | reject default "missing mixed client"
  let fs := [boolFile, basic, numSlice num, m, cls]
  (Standard.linkFiles b.target fs
    (profile := {words? := some Tests.Words.release, predicates? := some Tests.Numbers.predicates})).bind fun ⟨p, d⟩ => do
    must (widths.all fun n => (Standard.wordProfile p.size).lookup ("ty" ++ toString n) == some n)
      "lost nominal width"
    for wide in [true, false] do
      for sign in [true, false] do
        must (Shallow.value? d ["Client", Mixed.name wide sign] (Mixed.scheme wide)).isSome "lost typed cast"
    must ((d.claims.filter fun x => x.key.head? == some "Machine_word").length == 16) "lost a Machine_word claim"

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

/-- Keep the original bindings and narrow the imports. -/
private def bodySlice (f : Surface.File) (uses names carriers : List String) : Surface.File :=
  { f with decls := f.decls.filterMap fun d => match d.val with
    | .modules .openImport paths =>
      let kept := paths.filter fun p => uses.contains p.root.val
      if kept.isEmpty then none else some {d with val := .modules .openImport kept}
    | .types [decl] => if names.contains decl.name.val then some d else none
    | .spec x .. => if names.contains x.val then some d else none
    | .classDef _ x .. => if names.contains x.val then some d else none
    | .instanceDef _ _ cls ty _ => do
      let .app x [] := ty.val | none
      guard (names.contains cls.root.val && carriers.contains x.root.val)
      if cls.root.val == "Ord" then guard (components x == ["nat"])
      return d
    | .directive (.termRep _ _ id ..) => if id.root.val == "defaultCompare" then some d else none
    | .value (.inline ..) =>
      if (inactiveBindings d.val).any (·.any (["natEq","natCompare"].contains)) then some d else none
    | .value _ => do
      guard ((inactiveBindings d.val).any (·.any names.contains))
      return d
    | _ => none }

private def bodyFiles (boolFile basic maybeFile tuple num ls word : Surface.File) : Check (List Surface.File) := do
  let boolean := bodySlice boolFile [] ["not", "<->"] []
  let classes := bodySlice basic ["Bool"]
    ["unsafe_structural_equality", "ordering", "Eq", "Ord", "genericCompare", "defaultCompare"] ["bool"]
  let maybeFile := bodySlice maybeFile [] ["maybe", "isNothing"] []
  let tuple := bodySlice tuple [] ["fst", "snd"] []
  let num := bodySlice num ["Basic_classes"]
    ["Numeral", "natFromNumeral", "NumAdd", "natAdd", "NumMinus", "natMinus",
     "Ord", "natCompare", "natEq", "natLess", "natLessEqual", "natGreater", "natGreaterEqual"] ["nat"]
  let ls := bodySlice ls ["Maybe", "Num", "Basic_classes", "Tuple"]
    ["::", "++", "reverseAppend", "reverse", "map_tr", "count_map", "map", "length",
     "dest_init_aux", "dest_init", "splitAtAcc", "splitAt", "take", "drop", "splitWhile_tr", "splitWhile", "dropWhile"] []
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
  return [boolean, classes, maybeFile, tuple, num, ls, word, client]

private def checkBodies (t : Surface.Target) (files : List Surface.File) : Check Unit :=
  (Standard.linkFiles t files (some Tests.Numbers.predicates)).bind fun ⟨plan, dev⟩ => do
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

open Core Library.Word.Bodies Library.Word.Bodies.Dependencies in
/-- Compare the compiled terms of every List dependency at the required
Boolean instance, including the successor clauses of replicate. -/
private def checkLists (t : Surface.Target) (file : Surface.File) : Check Unit := do
  let s := Examples.shapes
  let simple (name : String) (v : Site s t) {a : Ty 0} (u : Body v.world.frag ⟨0,a⟩) := do
    let _ ← inspect [file] (name == "splitAt") name v.world.symbolEq (fun b => v.check b a) u
    pure ()
  let loop {v : Site s t} {a : Ty 0} (c : Loop v a) := do
    let lower (b : Recursion.Source.Binding) :=
      if h : (v.recur b a c.signed).toOption.isSome then .ok (v.folded b a c.signed h)
      else reject b.body.span "could not compile list recursion"
    let _ ← inspect [file] true (Recursion.Source.name c.binding) v.world.symbolEq lower c.term
    pure ()
  loop (reverseAppendLoop s t)
  simple "reverse" (withReverseAppend s t) (reverseBody s t)
  loop (appendLoop s t)
  loop (lengthLoop s t)
  loop (map_trLoop s t)
  loop (count_mapLoop s t)
  simple "map" (withCount_map s t) (mapBody s t)
  simple "reverseMap" (withMap s t) (reverseMapBody s t)
  loop (splitAtAccLoop s t)
  simple "splitAt" (withSplitAtAcc s t) (splitAtBody s t)
  simple "take" (withSplitAt s t) (takeBody s t)
  simple "drop" (withTake s t) (dropBody s t)
  loop (splitWhile_trLoop s t)
  simple "splitWhile" (withSplitWhile_tr s t) (splitWhileBody s t)
  simple "dropWhile" (withSplitWhile s t) (dropWhileBody s t)
  loop (dest_init_auxLoop s t)
  simple "dest_init" (withDest_init_aux s t) (dest_initBody s t)
  let v := Compiled.withCleanBitSeq s t
  let _ ← inspect [file] true "replicate" v.world.symbolEq
    (fun b => functional v (visible false) b replicateTy) (replicateTerm s t)
  pure ()

open Core Library.Word.Bodies in
/-- Compare all twenty-three Word terms before evaluating the original
functional steps and signed conversions. Reject a well-typed mutation. -/
private def checkConversions (t : Surface.Target) (fs : List Surface.File) : Check Unit := do
  let s := Examples.shapes
  let [file] := wordFiles fs | reject default "expected one Word module"
  let op (d : Operation) : Check (Den Examples.base d.ty) := do
    let u ← d.replay s t fs
    return (d.parent s t).eval u.val
  for d in ([.fromList, .clean, .invert, .shift, .resize] : List Operation) do
    let _ ← d.replay s t fs
  let listBits : Nat → Den Examples.base seq → List Bool ← op .listBits
  let left : Den Examples.base seq → Nat → Den Examples.base seq ← op .left
  let right : Den Examples.base seq → Nat → Den Examples.base seq ← op .right
  let uop : (Int → Int) → Den Examples.base seq → Den Examples.base seq ← op .unaryOp
  let bop : (Int → Int → Int) → Den Examples.base seq → Den Examples.base seq → Den Examples.base seq ← op .binaryOp
  let inputs : List BitSeq := [⟨none,true,[]⟩, ⟨some 0,true,[true]⟩, ⟨some 1,false,[true,true]⟩,
    ⟨some 3,true,[false]⟩, ⟨some 8,false,[true,false,true]⟩]
  let [quoted] := wordFiles Recursion.Spine.Ordered.Boundary.Examples.files.val
    | reject default "missing paired-list source"
  let marker := "val bitSeqBinopAux"
  let [_, auxSrc] := quoted.source.splitOn marker | reject default "missing paired-list declaration"
  must (file.source.contains (marker ++ auxSrc)) "paired-list import differs from the release"
  let combineBits : (Bool → Bool → Bool) → Den Examples.base seq → Den Examples.base seq → Den Examples.base seq ←
    op .combine
  let sub (a b : Bool) := a && !b
  for x in inputs do
    for y in inputs do
      must ((iso s).symm (combineBits sub (iso s x) (iso s y)) == BitSeq.combine sub x y)
        "wrong bitwise order or sign padding"
  for o in ([.land, .lor, .lxor] : List LogicOp) do
    let v ← Bitwise.replay s t o fs
    let calcBits := (binaryView s).symm ((Bitwise.parent s t).eval v.val)
    for x in inputs do
      must (calcBits x x == BitSeq.combine (BitSeq.logical o) x x) ("wrong " ++ Bitwise.name o)
  let wrong ← Surface.parseFileNamed "word.lem" "let bitSeqXor = bitSeqBinop (||)"
  let [changed] := occurrences [wrong] false "bitSeqXor" | reject default "missing alias"
  must ((Bitwise.lower s t changed).toOption.isSome && (Bitwise.replay s t .lxor [wrong]).toOption.isNone)
    "accepted OR in place of XOR"
  let u (i : Int) := 4 - i
  let f (i j : Int) := 16 * i - j
  for x in inputs do
    must ((iso s).symm (uop u (iso s x)) == BitSeq.unary u x) "wrong unary width"
    for y in inputs do
      must ((iso s).symm (bop f (iso s x) (iso s y)) == BitSeq.binary f x y) "wrong binary width or order"
  let p : Library.Numbers.Profile := if t == .hol then .hol (fun _ => 7) (fun _ => -4) else .isabelle
  for d in ([.quot, .rem] : List Division) do
    let v ← d.replay s p fs
    let algorithm := Division.decode s ((d.parent s p).eval v.val)
    for n in ([none, some 3, some 8] : List (Option Nat)) do
      for (i,j) in ([(-11,4), (12,-4), (-128,-1), (14,0)] : List (Int × Int)) do
        let a := BitSeq.fromInteger n i
        let b := BitSeq.fromInteger n j
        must (algorithm a b == BitSeq.binary (d.op p) a b) ("wrong " ++ d.name)
  let rpad := Recurrence.padding
  let p : Pad → Pad := (rpad.parent s t).eval (← rpad.replay s t fs).val
  let cb (n : Nat) (b : Bool) (xs : List Bool) := (n == 1) :: b :: xs
  must (p cb 0 true [false] == [] && p cb 3 true [] == [true,true,true] &&
    p cb 2 false [true,false] == [true,true,false,false]) "wrong list recursion"
  for x in ([⟨none,true,[false]⟩, ⟨some 0,true,[false]⟩, ⟨some 4,true,[]⟩,
      ⟨some 4,false,[true,false,true,true]⟩] : List BitSeq) do
    let v := iso s x
    for k in [0,1,2,5] do
      must (listBits k v == BitSeq.boolList k x) "wrong sign padding"
      must ((iso s).symm (left v k) == x.shiftLeft k) "wrong left shift"
      must ((iso s).symm (right v k) == x.shiftLogical k) "wrong logical right shift"
  let other ← Surface.parseFileNamed "word.lem" "val bitSeqNot : bitSequence -> bitSequence\nlet bitSeqNot x = x"
  let d := Operation.invert
  must ((d.replay s t [file, file]).toOption.isNone) "accepted duplicate Word bindings"
  let foreignFile := {file with filename := "foreign.lem"}
  must ((d.replay s t [foreignFile]).toOption.isNone) "accepted a different owner"
  let _ ← d.signature [other]
  let [b] := occurrences [other] false d.name | reject default "missing mutation"
  must ((d.lower s t b).toOption.isSome && (d.replay s t [other]).toOption.isNone)
    "accepted a well-typed change of meaning"
  let r := Recurrence.accumulator
  let w := Recurrence.digits
  let readStep : (Int → List Bool → Int) → Int → List Bool → Int :=
    (r.parent s t).eval (← r.replay s t fs).val
  let writeStep : Digits → Digits := (w.parent s t).eval (← w.replay s t fs).val
  let readList : Bool × List Bool → Int ← op .readList
  let writeList : Int → Bool × List Bool ← op .writeList
  let read : Den Examples.base seq → Int ← op .read
  let write : Den Examples.base (opt .nat) → Int → Den Examples.base seq ← op .write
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
  let extra := Bodies.Text.original Bodies.Division.divSource ++ Bodies.Text.original Bodies.Division.modSource
  for (file, literal) in Bodies.Text.excerpts ++ extra do
    if file == name && !input.contains literal then
      throw (IO.userError s!"missing literal in {name}: {literal.take 64}")
  for (file, text) in Bodies.Text.original Mixed.client ++ Bodies.Text.original FromNumbers.client do
    if file == name then
      for part in text.splitOn "\n\n" do
        if part != "open import Num" && !input.contains part then
          throw (IO.userError s!"missing word declaration in {name}: {part.take 64}")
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
  let fn ← source path "function.lem" "9026f7685c436069388d85d325e280d1c2775232a58d98f9489994c383c787e0"
  let str ← source path "string.lem" "e2fa8c6695b2e9c6f1190a39ae164d76a7a2cd39fffeff7d74bc0866b3483319"
  let showFile ← source path "show.lem" "33a059ead933ce4e0b6e653d2f8e83737bf3bf9b6d385a7d94c5a7b67e14320c"
  let originals := [boolFile, basic, fn, maybeFile, num, tuple, ls, str, showFile, w, m]
  let files ← IO.ofExcept ((bodyFiles boolFile basic maybeFile tuple num ls w).mapError toString)
  IO.println s!"Parsed {originals.length} files with {w.decls.length} Word and {m.decls.length} Machine_word declarations"
  for b in [Clients.hol, .isabelle] do
    IO.ofExcept ((audit b w m num boolFile maybeFile).mapError toString)
    IO.ofExcept ((checkSimultaneous b m num boolFile basic).mapError toString)
    IO.println s!"{repr b.target} linked all 312 widths, 16 Machine_word claims and four typed casts together"
    IO.ofExcept ((runWidths b.target m num).mapError toString)
    IO.ofExcept ((sequenceSlice b.target maybeFile w).mapError toString)
    let count := (catalogue.filter fun e => e.enabled b.target &&
      (e.owner == ["Word"] || e.owner == ["Machine_word"])).length
    IO.println s!"{repr b.target} checked BitSeq, 312 separate width clients, {count} externals, twelve release assertions and fourteen client assertions"
    IO.ofExcept ((checkLists b.target ls).mapError toString)
    IO.println s!"{repr b.target} matched the typed bodies of eighteen List dependencies"
    IO.ofExcept ((checkConversions b.target originals).mapError toString)
    IO.println s!"{repr b.target} matched twenty-three Word terms and checked ten signed conversions at six lengths"
    IO.ofExcept ((checkBodies b.target files).mapError toString)
    IO.println s!"{repr b.target} compared 15 lists and 150 signed sequences with the linked Word bodies"
