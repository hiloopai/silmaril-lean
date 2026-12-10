module

import Silmaril.Logic.Lem.Library.Numbers.Defs
meta import Silmaril.Logic.Lem.Library.Numbers.Defs

/-! # Replay the integer and word specifications from the original source files -/

open Silmaril.Logic.Lem Core Elaboration Library.Numbers

private def slice (p : Profile) (owner : String) (f : Surface.File) : Check Surface.File := do
  let C := catalogue p .unit
  let ops := C.operations.filter fun e => e.owner == owner
  let keys := ops.map Op.key
  let scalarKeys := Library.Scalar.externals.map Library.Scalar.External.key
  unless keys.eraseDups == keys && keys.all (fun k => !scalarKeys.contains k) do
    reject default "overlapping catalogue entries"
  let wanted := ops.map Op.name
  let mut seen := []
  let mut keep := []
  for d in f.decls do
    match d.val with
    | .types [x] =>
      if (["natural", "int", "integer"] ++ C.opaqueNames).contains x.name.val then
        keep := d :: keep
    | .spec x .. =>
      if wanted.contains x.val then
        if seen.contains x.val then reject d.span "duplicate specification"
        seen := x.val :: seen
        keep := d :: keep
    | .backendModules .. => keep := d :: keep
    | .modules _ ps =>
      if ps.map components == [["Num"]] then keep := d :: keep
    | .value _ =>
      if active p.target d.val then
        let some names := inactiveBindings d.val | reject d.span "unclassified source binding"
        if names.any wanted.contains then reject d.span "catalogue would replace an ordinary definition"
    | _ => pure ()
  unless seen.length == wanted.length do reject default "missing primitive specification"
  return {f with decls := keep.reverse}

private def audit (p : Profile) (num extraFile : Surface.File) : Check Nat := do
  let a ← slice p "Num" num
  let b ← slice p "Num_extra" extraFile
  let C := catalogue p .unit
  let lib := Library.Adapter.adapter p.target (FixedTypes.extend .unit)
  let hooks := (C.adapter.combine lib rfl).hooks
  (linkFilesWith _ (types .unit) hooks [a, b]).bind fun linked => do
    for e in C.operations do
      unless (linked.world.lookup e.key).map Sigma.fst == some e.scheme do
        reject default ("missing or mistyped export " ++ e.name)
    return C.operations.length

private def source (dir name hash : String) : IO Surface.File := do
  let path := System.FilePath.mk dir / "library" / name
  let result ← IO.Process.run {cmd := "sha256sum", args := #[path.toString]}
  unless result.startsWith (hash ++ " ") do throw (IO.userError ("wrong pin for " ++ name))
  IO.ofExcept ((Surface.parseFileNamed name (← IO.FS.readFile path)).mapError toString)

public def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected a pinned Lem checkout")
  let num ← source path "num.lem" "68851771fe0e3bf06d3bae64d73da1d69af1ed09753239e428246284df926b22"
  let ext ← source path "num_extra.lem" "ceae0f3ab2d04641c9b97ca276328f33c0774e71c6db63f4f2fea82519ea1c89"
  for (p, n) in [(Profile.hol id id, 55), (.isabelle, 49)] do
    let installed ← IO.ofExcept ((audit p num ext).mapError toString)
    unless installed == n do throw (IO.userError "catalogue size changed")
    IO.println s!"{repr p.target} installed {installed} specifications"
