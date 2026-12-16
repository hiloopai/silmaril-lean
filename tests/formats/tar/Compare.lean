module

import Silmaril.Formats.Tar.Wire.Records
meta import Silmaril.Formats.Tar.Wire.Records

open Silmaril Silmaril.Formats.Tar.Wire

private def emit (expr : String) (n : Nat) : IO Unit :=
  IO.println s!"_Static_assert({expr} == {n}, \"{expr}\");"

private def compare (name : String) (t : LayoutTree.Tree ScalarABI.CScalar)
    (v7 := false) : IO Unit := do
  let .record kind packed n fields := t | throw (IO.userError "expected aggregate")
  let layout := CLayout.aggregate kind packed fun i => (fields i).layout
  emit (if v7 then s!"__builtin_offsetof({name}, magic)" else s!"sizeof({name})") layout.size
  emit s!"_Alignof({name})" layout.alignment
  for i in List.finRange n do
    let .named label _ := fields i | throw (IO.userError "missing field label")
    emit s!"__builtin_offsetof({name}, {label})" (layout.offset i)
    emit s!"sizeof((({name} *)0)->{label})" (layout.member i).size

public def main (args : List String) : IO Unit := do
  let abi : ScalarABI.Target ← match args with
    | ["64"] => pure .x86_64SysV
    | ["32"] => pure .i386SysV
    | ["win"] => pure .win64
    | _ => throw (IO.userError "expected 64, 32 or win")
  compare "struct posix_header" (treeIn abi V7) true
  compare "struct posix_header" (treeIn abi Ustar)
  compare "struct sparse" (treeIn abi Sparse)
  compare "struct oldgnu_header" (treeIn abi OldGNU)
  compare "struct sparse_header" (treeIn abi SparseHeader)
  compare "struct star_header" (treeIn abi Star)
  compare "struct star_in_header" (treeIn abi StarIn)
  compare "struct star_ext_header" (treeIn abi StarExt)
  compare "union block" (treeIn abi Block)
