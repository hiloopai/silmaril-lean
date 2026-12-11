module

import Silmaril.Logic.Lem.Library.Numbers.WordOrder.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.WordOrder.Defs
import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Library.Numbers.Extra
meta import Silmaril.Logic.Lem.Library.Numbers.Extra
import Silmaril.Logic.Lem.Library.Numbers.Fields.Examples
meta import Silmaril.Logic.Lem.Library.Numbers.Fields.Examples
import Silmaril.Logic.Lem.Library.Numbers.Fields.Fractions
meta import Silmaril.Logic.Lem.Library.Numbers.Fields.Fractions
import Silmaril.Logic.Lem.Library.Numbers.Powers.Examples
meta import Silmaril.Logic.Lem.Library.Numbers.Powers.Examples
import Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.Powers.HOL4.Defs
import Silmaril.Logic.Lem.Library.Numbers.Division.Literals
meta import Silmaril.Logic.Lem.Library.Numbers.Division.Literals
import Silmaril.Logic.Lem.Library.Numbers.Conversions.Source.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.Conversions.Source.Defs
import Silmaril.Logic.Lem.Library.Numbers.Decimal.Isabelle.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.Decimal.Isabelle.Defs

/-! # Replay the integer, word and rational specifications from the original source files -/

open Silmaril.Logic.Lem Core Elaboration Library.Numbers

-- Match the real keys to the separate kernel replay without evaluating ℝ.
private def realKeys := Fields.Examples.roots.val.flatMap fun f => f.decls.filterMap fun d =>
  match d.val with
  | .spec x .. => if x.val.startsWith "real" && x.val != "realFromFrac" then some x.val else none
  | _ => none

-- Compare complete declarations, including foreign expressions and
-- ordinary bodies, without compiling the mathematical real model.
private def declarationText (f : Surface.File) (d : Surface.Decl) : String :=
  String.Pos.Raw.extract f.source ⟨d.span.start.offset⟩ ⟨d.span.stop.offset⟩

private def checkReal (f : Surface.File) : Check Unit := do
  let [checked] := Fields.Examples.roots.val | reject default "missing real replay"
  let heads := ["integer", "real"]
  let ordinary := ["integerSqrt", "realFromFrac"]
  let sites := f.decls.filter fun d => match d.val with
    | .types [x] => heads.contains x.name.val
    | .directive (.typeRep dst x ..) => (dst matches .hol | .isabelle) && heads.contains x.root.val
    | .spec x .. => realKeys.contains x.val || ordinary.contains x.val
    | .directive (.termRep dst .function x ..) => (dst matches .hol | .isabelle) && realKeys.contains x.root.val
    | .value .. => (inactiveBindings d.val).any (·.any ordinary.contains)
    | _ => false
  unless realKeys.length == 13 && sites.map (declarationText f) == checked.decls.map (declarationText checked) do
    reject default "kernel replay differs from the original real declarations"

private def checkRational (f : Surface.File) : Check Unit := do
  let [checked] := Rational.Examples.source.val | reject default "missing fraction replay"
  let keys := ["rationalFromInt", "rationalDiv", "rationalFromFrac",
    "rationalNumerator", "rationalDenominator"]
  let sites := f.decls.filter fun d => match d.val with
    | .classDef _ x .. => x.val == "NumDivision"
    | .types [x] => ["int", "integer", "rational"].contains x.name.val
    | .spec x .. => keys.contains x.val
    | .instanceDef _ _ cls ⟨_, .app a []⟩ _ =>
      cls.root.val == "NumDivision" && a.root.val == "rational"
    | .directive (.termRep dst .function x ..) => (dst matches .hol | .isabelle) && keys.contains x.root.val
    | .value .. => inactiveBindings d.val == some ["rationalFromFrac"]
    | _ => false
  unless sites.map (declarationText f) == checked.decls.map (declarationText checked) do
    reject default "kernel replay differs from the original fraction declarations"

private def checkPower (f : Surface.File) (word : String) (files : List Surface.File) : Check Unit := do
  let [checked, _] := files | reject default "missing power replay"
  let key := word ++ "Pow"
  let sites := f.decls.filter fun d => match d.val with
    | .classDef _ x .. => x.val == "NumPow"
    | .types [x] => x.name.val == word
    | .spec x .. => x.val == key
    | .instanceDef _ _ cls ⟨_, .app a []⟩ _ => cls.root.val == "NumPow" && a.root.val == word
    | .directive (.termRep .isabelle .function x ..) => x.root.val == key
    | .value .. => inactiveBindings d.val == some [key]
    | _ => false
  unless sites.map (declarationText f) == checked.decls.map (declarationText checked) do
    reject default ("kernel replay differs from the original " ++ key ++ " declarations")

private def checkDivision (f : Surface.File) (files : List Surface.File)
    (classes types keys : List String) : Check Unit := do
  let [checked, _] := files | reject default "missing division replay"
  let sites := f.decls.filter fun d => match d.val with
    | .classDef _ x .. => classes.contains x.val
    | .types [x] => types.contains x.name.val
    | .spec x .. => keys.contains x.val
    | .instanceDef _ _ cls ⟨_, .app a []⟩ _ =>
      classes.contains cls.root.val && types.contains a.root.val
    | .directive (.termRep dst .function x ..) => (dst matches .hol | .isabelle) && keys.contains x.root.val
    | _ => false
  unless sites.map (declarationText f) == checked.decls.map (declarationText checked) do
    reject default ("kernel replay differs from the original division declarations for " ++ reprStr keys)

private def slice (p : Profile) (z : p.choice Rat) (owner : String) (f : Surface.File) : Check Surface.File := do
  let C := (Rational.catalogue p z .unit).withFloatHeads
  let ops := C.operations.filter fun e => e.owner == owner
  let keys := ops.map Op.key
  let scalarKeys := Library.Scalar.externals.map Library.Scalar.External.key
  unless keys.eraseDups == keys && keys.all (fun k => !scalarKeys.contains k) do
    reject default "overlapping catalogue entries"
  let wanted := ops.map Op.name
  let typeNames := ["numeral", "nat", "natural", "int", "integer"] ++ C.opaqueNames
  let mut printers := []
  let mut unimplemented := []
  let mut bodies := []
  let mut seen := []
  let mut keep := []
  for d in f.decls do
    match d.val with
    | .classDef _ x .. => if x.val == "NumDivision" then keep := d :: keep
    | .instanceDef _ _ cls ⟨_, .app a []⟩ _ =>
      if cls.root.val == "NumDivision" && a.root.val == "rational" then keep := d :: keep
    | .types [x] =>
      if typeNames.contains x.name.val then
        keep := d :: keep
    | .spec x .. =>
      if wanted.contains x.val then
        if seen.contains x.val then reject d.span "duplicate specification"
        seen := x.val :: seen
        keep := d :: keep
      else if !scalarKeys.contains [owner, x.val] then
        unimplemented := x.val :: unimplemented
        if x.val == "rationalFromFrac" || (Sites.unavailable p.target [owner, x.val]).isSome then keep := d :: keep
    | .directive (.termRep _ .function id ..) =>
      if active p.target d.val && wanted.contains id.root.val then
        keep := d :: keep
        printers := id.root.val :: printers
      else if active p.target d.val && id.root.val == "rationalFromFrac" then keep := d :: keep
    | .directive (.typeRep _ id ..) =>
      if active p.target d.val && typeNames.contains id.root.val then
        keep := d :: keep
    | .directive (.compileMessage _ id _) =>
      if (Sites.unavailable p.target [owner, id.root.val]).isSome then keep := d :: keep
    | .backendModules .. => keep := d :: keep
    | .modules _ ps =>
      if ps.map components == [["Num"]] then keep := d :: keep
    | .value _ =>
      if active p.target d.val then
        let some names := inactiveBindings d.val | reject d.span "unclassified source binding"
        bodies := names ++ bodies
        if names.any wanted.contains then reject d.span "catalogue would replace an ordinary definition"
        if names == ["rationalFromFrac"] then keep := d :: keep
    | _ => pure ()
  unless seen.length == wanted.length do reject default "missing primitive specification"
  unless wanted.all printers.contains && printers.length == wanted.length do
    reject default "missing or duplicate primitive printer"
  unimplemented := unimplemented.reverse.filter (!bodies.contains ·)
  let remaining := if owner == "Num" then realKeys else if p.target == .isabelle then
    ["naturalOfString", "integerDiv_t", "integerRem_t", "integerRem_f"] else []
  unless unimplemented == remaining do
    reject default ("unexpected specifications without a selected body in " ++ owner)
  return {f with decls := keep.reverse}

private def checkFraction (p : Profile) (z : p.choice Rat) {r files}
    (linked : DevelopmentWith r (Rational.types .unit) files) : Check Unit := do
  let some ctor := Shallow.value? linked ["Num", "rationalFromFrac"]
      ⟨0, .arr Library.Scalar.int (.arr Library.Scalar.int Rational.ty)⟩
    | reject default "missing ordinary fraction constructor"
  let fraction : Int → Int → Rat := ctor.apply Fin.elim0
  unless fraction 9 (-6) == -3 / 2 && fraction 5 0 == Rational.divide p z 5 0 do
    reject default "incorrect ordinary fraction constructor"

private def audit (p : Profile) (z : p.choice Rat) (num extraFile : Surface.File) : Check Nat := do
  let a ← slice p z "Num" num
  let b ← slice p z "Num_extra" extraFile
  if p.target == .hol then
    let [_, checked] := Extra.files.val | reject default "missing Num_extra replay"
    unless b.decls.map (declarationText b) == checked.decls.map (declarationText checked) do
      reject default "kernel replay differs from the original Num_extra declarations"
  let C := (Rational.catalogue p z .unit).withFloatHeads
  let lib := Library.Adapter.adapter p.target (FixedTypes.extend (Rational.extend .unit))
  let sites := Sites.adapter C (Rational.types .unit)
  let cls := Classes.Adapter.adapter p.target (Rational.types .unit)
  let hooks := ((sites.combine C.adapter rfl).combine (cls.combine lib rfl) rfl).hooks
  (linkFilesWith _ (Rational.types .unit) hooks [a, b]).bind fun linked => do
    let numbers := C.operations.filter fun e => e.owner == "Num" || e.owner == "Num_extra"
    for e in numbers do
      unless (linked.world.lookup e.key).map Sigma.fst == some e.scheme do
        reject default ("missing or mistyped export " ++ e.name)
    checkFraction p z linked
    return numbers.length

private def executableSlice (t : Surface.Target) (f : Surface.File) : Surface.File :=
  let C := if t == .hol then Rational.catalogue Standard.holNumbers (0 : Rat) .unit
           else Rational.catalogue .isabelle () .unit
  let kinds := ["nat", "natural", "int", "integer", "int32", "int64", "rational"]
  let ops := C.operations.map Op.key ++
    Library.Scalar.externals.map Library.Scalar.External.key
  let ordinary := kinds.flatMap (fun k => [k ++ "Succ", k ++ "Pred"]) ++
    ["rationalNegate", "rationalFromFrac", "naturalFromInt", "naturalFromInt32", "naturalFromInt64",
     "intFromNatural", "intFromInt32", "intFromInt64", "natFromInteger", "natFromInt32", "natFromInt64",
     "int32Greater", "int32GreaterEqual", "int64Greater", "int64GreaterEqual"]
  let wanted x := ops.contains ["Num", x] || ordinary.contains x
  let decls := f.decls.filter fun d => match d.val with
    | .classDef .. | .backendModules .. => true
    | .types [x] => kinds.contains x.name.val
    | .directive (.typeRep _ id ..) => ("numeral" :: kinds).contains id.root.val
    | .spec x .. => wanted x.val
    | .directive (.termRep _ .function id ..) | .directive (.compileMessage _ id _) =>
      wanted id.root.val
    | .value .. => (inactiveBindings d.val).any (·.any wanted)
    | .instanceDef _ _ cls ⟨_, .app a []⟩ _ =>
      let kind := a.root.val
      let word := kind == "int32" || kind == "int64"
      kinds.contains kind && cls.root.val.startsWith "Num" &&
        !((word || kind == "rational") && cls.root.val == "NumAbs") &&
        !(cls.root.val == "NumPow" && (kind == "rational" || word && t == .hol))
    | _ => false
  {f with decls}

private def consumer := "
open import Num Num_extra
assert magnitude : naturalGreater (naturalFromInteger (~7)) 6
assert quotient : integerLess ((~7) div 3) (~2)
assert remainder : integerGreater ((~7) mod 3) 0
assert sign : int64Less 9223372036854775808 0
assert upper : int32Less (succ 2147483647) 0
assert positive : int64Greater ((~1) div 2) 0
assert negative : int64Less ((~1) div 2) 0
assert fraction : rationalGreater (rationalFromFrac (~9) (~6)) (1 : rational)
assert reduced : integerLess (rationalDenominator (rationalFromFrac 12 9)) 4
assert fractionSign : rationalLess (rationalFromFrac 9 (~6)) (~1)
assert zero : rationalGreater (rationalFromFrac 5 0) 0
assert {isabelle} power32 : int32Greater ((2 : int32) ** 32) 0
assert {isabelle} power64 : int64Greater ((2 : int64) ** 32) 0
assert {hol} decimal : naturalGreater (naturalOfString \"f?A1\") 5000
assert {hol} floor : integerLess (integerDiv_t (~7) 3) (~2)
assert {hol} truncation : integerLess (integerRem_t (~7) 3) 0"

private def standard (t : Surface.Target) (num ext : Surface.File) : Check (Nat × Nat) :=
  (Surface.parseFileNamed "consumer.lem" consumer).bind fun client =>
  let f := executableSlice t num
  let keys := ["naturalOfString", "integerDiv_t", "integerRem_t", "integerRem_f"]
  let g := {ext with decls := ext.decls.filter fun d => match d.val with
    | .backendModules .. | .directive (.renameModule ..) => true
    | .modules _ ps => ps.map components == [["Num"]]
    | .spec x .. => keys.contains x.val
    | .directive (.termRep _ .function id ..) | .directive (.compileMessage _ id _) =>
      keys.contains id.root.val
    | _ => false}
  (Standard.linkFiles t [f, g, client]).bind fun ⟨_, linked⟩ => do
    let result := linked.claims.map Claim.run
    for key in keys do
      unless (linked.world.lookup ["Num_extra", key]).isSome == (t == .hol) do
        reject default ("unexpected availability of " ++ key)
    let expected := [true, true, true, true, true, true, false, true, true, true, false]
    unless result == expected ++ (if t == .hol then [true, true, false] else [false, true]) do
      reject default ("bad answers under the standard policy: " ++ reprStr result)
    return (f.decls.length, g.decls.length)

-- Check the prelude aliases and narrowed imports as well as the
-- complete original bodies recorded in the kernel excerpts.
private def checkExcerpt (originals excerpt : List Surface.File) : Check Unit := do
  for f in excerpt do
    let some original := originals.find? fun o => moduleName o == moduleName f
      | reject default s!"missing original {f.filename}"
    let lines := original.decls.map (declarationText original)
    for d in f.decls do
      let s := declarationText f d
      let field (kind : String) := lines.any fun block =>
        block.startsWith ("instance (Ord " ++ kind ++ ")\n") && (block.splitOn "\n").contains ("  " ++ s)
      let found := match moduleName f, s with
        | some "String", "open import List" => lines.contains "open import Bool Basic_classes List"
        | some "Num", "open import Basic_classes" => lines.contains "open import Bool Basic_classes"
        | some "Num", "let (<) = natLess" => field "nat"
        | some "Num", "let (<) = integerLess" => field "integer"
        | some "Num", "let (<=) = int32LessEqual" => field "int32"
        | some "Num", "let (<=) = int64LessEqual" => field "int64"
        | _, _ => lines.contains s
      unless found do reject d.span ("unexpected numerical declaration: " ++ s)

private def keep (f : Surface.File) (lines : List Nat) :=
  { f with decls := f.decls.filter fun d => lines.contains d.span.start.line }

private def signedReplay (t : Surface.Target) (num extra err bool classes lists strings : Surface.File) :
    Check Nat := do
  let str := keep strings [11,50,52,53,59,61,62,116,118,124,125,127,128,133,134,140,141,144]
  let ls := keep lists [34,228,229,233,235,241,242,244,246]
  -- The two equality assertions use the mathematical interpretation.
  let ext := {extra with decls := extra.decls.filter fun d => !(d.val matches .claim ..)}
  let fs := [bool, keep classes [5,7,22], executableSlice t num, err, ls, str, ext]
  (Standard.linkFiles t fs).bind fun ⟨p, result⟩ => do
    let rt := result.world.runtimeAt (result.files.extension.types_eq.trans p.scalars.eq_types.symm)
    let path := fun x => Surface.Path.mk ⟨default, "Num_extra"⟩ [⟨default, x⟩]
    let digit ← result.exported (path "integerOfChar") (.arr Library.Scalar.char Library.Scalar.integer)
    let f : UInt8 → Int := @Term.value _ (Library.Scalar.types p.types) _ _ rt digit.term Fin.elim0
    for n in List.range 256 do
      unless f n.toUInt8 == Decimal.ofChar 0 n.toUInt8 do reject default "wrong integerOfChar"
    let signed ← result.exported (path "integerOfString") (.arr Library.Scalar.string Library.Scalar.integer)
    let g : List UInt8 → Int := @Term.value _ (Library.Scalar.types p.types) _ _ rt signed.term Fin.elim0
    for text in ["", "-", "--4", "4096", "-4096", "f?A1", "-f?A1", "12345678901234567890123456789"] do
      let bytes := text.toUTF8.data.toList
      let expected := if t == .hol then Decimal.hol bytes else Decimal.isabelle 0 bytes
      unless g bytes == expected do reject default "wrong signed conversion"
    return ext.decls.length

private def source (dir name hash : String) : IO Surface.File := do
  let path := System.FilePath.mk dir / "library" / name
  let result ← IO.Process.run {cmd := "sha256sum", args := #[path.toString]}
  unless result.startsWith (hash ++ " ") do throw (IO.userError ("wrong pin for " ++ name))
  IO.ofExcept ((Surface.parseFileNamed name (← IO.FS.readFile path)).mapError toString)

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a pinned Lem checkout")
  let num ← source path "num.lem" "68851771fe0e3bf06d3bae64d73da1d69af1ed09753239e428246284df926b22"
  let ext ← source path "num_extra.lem" "ceae0f3ab2d04641c9b97ca276328f33c0774e71c6db63f4f2fea82519ea1c89"
  let err ← source path "assert_extra.lem" "8754afc0467bbafd3130e58a32ec41613f9cd5353791cc58bcacbbfd5e79e428"
  let bool ← source path "bool.lem" "f24f9e77794238ec8c37323348810fdb1c5e6aa87a9131e8f5912320af7e35db"
  let classes ← source path "basic_classes.lem" "5a0f9abe297be8ea1b7922014cacba9754ea9d7e32e3347d208be671e7bc6c79"
  let lists ← source path "list.lem" "93ef11dbc89df5fb7fec9e598b743b93691179a5c5548c7d6e70fafa758fc04e"
  let strings ← source path "string.lem" "e2fa8c6695b2e9c6f1190a39ae164d76a7a2cd39fffeff7d74bc0866b3483319"
  for fs in [Decimal.Source.Digits.files.val, Decimal.Source.HOL4.files.val, Decimal.Source.Isabelle.files.val,
      Conversions.Source.files.val, Powers.HOL4.files.val] do
    IO.ofExcept ((checkExcerpt [classes, num, ext, err, lists, strings] fs).mapError toString)
  for fs in [WordOrder.files32.val, WordOrder.files64.val] do
    IO.ofExcept ((checkExcerpt [num] fs).mapError toString)
  IO.ofExcept ((checkReal num).mapError toString)
  IO.ofExcept ((checkRational num).mapError toString)
  IO.ofExcept ((checkPower num "int32" Powers.Examples.files32.val).mapError toString)
  IO.ofExcept ((checkPower num "int64" Powers.Examples.files64.val).mapError toString)
  IO.ofExcept ((checkDivision num Division.Examples.files32.val ["NumIntegerDivision"]
    ["integer", "int32"] ["int32Div", "integerDiv", "integerFromInt32"]).mapError toString)
  IO.ofExcept ((checkDivision num Division.Examples.files64.val ["NumRemainder"]
    ["integer", "int64"] ["int64Mod", "integerMod", "integerFromInt64"]).mapError toString)
  IO.ofExcept ((checkDivision num Division.Literals.files.val ["Numeral", "NumNegate", "NumIntegerDivision"]
    ["int32"] ["int32FromNumeral", "int32Less", "int32Negate", "int32Div"]).mapError toString)
  let run (p : Profile) (z : p.choice Rat) (n : Nat) := do
    let installed ← IO.ofExcept ((audit p z num ext).mapError toString)
    unless installed == n do throw (IO.userError "catalogue size changed")
    IO.println s!"{repr p.target} installed {installed} specifications"
  run (.hol id id) 3 68
  run .isabelle () 62
  for t in [Surface.Target.hol, .isabelle] do
    let count ← IO.ofExcept ((standard t num ext).mapError toString)
    IO.println s!"{repr t} checked {count.1} Num and {count.2} Num_extra declarations with the standard linker"
    let n ← IO.ofExcept ((signedReplay t num ext err bool classes lists strings).mapError toString)
    IO.println s!"{repr t} replayed {n} Num_extra nodes with the original digit cases"
