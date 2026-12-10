module

import Silmaril.Logic.Lem.Standard.Defs
meta import Silmaril.Logic.Lem.Standard.Defs
import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.Sites.Defs
import Silmaril.Logic.Lem.Library.Numbers.Fields.Examples
meta import Silmaril.Logic.Lem.Library.Numbers.Fields.Examples

/-! # Replay the integer, word and rational specifications from the original source files -/

open Silmaril.Logic.Lem Core Elaboration Library.Numbers

-- Match the real keys to the separate kernel replay without evaluating ℝ.
private def realKeys := Fields.Examples.roots.val.flatMap fun f => f.decls.filterMap fun d =>
  match d.val with
  | .spec x .. => if x.val.startsWith "real" && x.val != "realFromFrac" then some x.val else none
  | _ => none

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
        if (Sites.unavailable p.target [owner, x.val]).isSome then keep := d :: keep
    | .directive (.termRep _ .function id ..) =>
      if active p.target d.val && wanted.contains id.root.val then
        keep := d :: keep
        printers := id.root.val :: printers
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

private def audit (p : Profile) (z : p.choice Rat) (num extraFile : Surface.File) : Check Nat := do
  let a ← slice p z "Num" num
  let b ← slice p z "Num_extra" extraFile
  let C := (Rational.catalogue p z .unit).withFloatHeads
  let lib := Library.Adapter.adapter p.target (FixedTypes.extend (Rational.extend .unit))
  let sites := Sites.adapter C (Rational.types .unit)
  let hooks := ((sites.combine C.adapter rfl).combine lib rfl).hooks
  (linkFilesWith _ (Rational.types .unit) hooks [a, b]).bind fun linked => do
    for e in C.operations do
      unless (linked.world.lookup e.key).map Sigma.fst == some e.scheme do
        reject default ("missing or mistyped export " ++ e.name)
    return C.operations.length

private def integralSlice (t : Surface.Target) (f : Surface.File) : Surface.File :=
  let p := if t == .hol then Standard.holNumbers else .isabelle
  let kinds := ["nat", "natural", "int", "integer", "int32", "int64"]
  let ops := (catalogue p .unit).operations.map Op.key ++
    Library.Scalar.externals.map Library.Scalar.External.key
  let ordinary := kinds.flatMap (fun k => [k ++ "Succ", k ++ "Pred"]) ++
    ["naturalFromInt", "naturalFromInt32", "naturalFromInt64",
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
        !(word && (cls.root.val == "NumAbs" || cls.root.val == "NumPow" && t == .hol))
    | _ => false
  {f with decls}

private def consumer := "
open import Num
assert magnitude : naturalGreater (naturalFromInteger (~7)) 6
assert quotient : integerLess ((~7) div 3) (~2)
assert remainder : integerGreater ((~7) mod 3) 0
assert sign : int64Less 9223372036854775808 0
assert upper : int32Less (succ 2147483647) 0
assert positive : int64Greater ((~1) div 2) 0
assert negative : int64Less ((~1) div 2) 0"

private def standard (t : Surface.Target) (f : Surface.File) : Check Nat :=
  (Surface.parseFileNamed "consumer.lem" consumer).bind fun client =>
  let files := [integralSlice t f, client]
  (Standard.prepare t files).bind fun p =>
  let extra := Sites.adapter p.numbers p.types
  (linkFilesWith _ p.types (extra.combine p.adapter rfl).hooks files).bind fun linked => do
    let result := linked.claims.map Claim.run
    unless result == [true, true, true, true, true, true, false] do
      reject default ("bad answers under the standard policy: " ++ reprStr result)
    return (integralSlice t f).decls.length

private def source (dir name hash : String) : IO Surface.File := do
  let path := System.FilePath.mk dir / "library" / name
  let result ← IO.Process.run {cmd := "sha256sum", args := #[path.toString]}
  unless result.startsWith (hash ++ " ") do throw (IO.userError ("wrong pin for " ++ name))
  IO.ofExcept ((Surface.parseFileNamed name (← IO.FS.readFile path)).mapError toString)

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a pinned Lem checkout")
  let num ← source path "num.lem" "68851771fe0e3bf06d3bae64d73da1d69af1ed09753239e428246284df926b22"
  let ext ← source path "num_extra.lem" "ceae0f3ab2d04641c9b97ca276328f33c0774e71c6db63f4f2fea82519ea1c89"
  let run (p : Profile) (z : p.choice Rat) (n : Nat) := do
    let installed ← IO.ofExcept ((audit p z num ext).mapError toString)
    unless installed == n do throw (IO.userError "catalogue size changed")
    IO.println s!"{repr p.target} installed {installed} specifications"
  run (.hol id id) 3 68
  run .isabelle () 62
  for t in [Surface.Target.hol, .isabelle] do
    let count ← IO.ofExcept ((standard t num).mapError toString)
    IO.println s!"{repr t} checked a {count}-declaration Num slice with the standard linker"
