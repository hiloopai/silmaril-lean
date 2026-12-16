module

import Silmaril.Dwarf.Types.Thms
meta import Silmaril.Dwarf.Types.Defs

/-! # Recursive LP64 node and visitor prototype -/

open Silmaril.Dwarf.Types

deriving instance DecidableEq for Except

/-- IDs stand for resolved DIEs. A compiler need not emit them in dependency order. -/
def debugNode (nextByte : Nat := 8) : Graph where
  types := #[
    .record .structureType 16 [
      ⟨some "kind", 1, 0, 3, true⟩,
      ⟨some "flags", 1, 3, 5, true⟩,
      ⟨some "next", 2, 8 * nextByte, 64, false⟩],
    .base .unsigned 4,
    .pointer 8 (some 0),
    .subroutine ⟨none, [2, 1], false⟩]
  rank := fun i => if i = 0 then 1 else 0

/-- Independent observations for the record in docs/ssa/dwarf/types.c and a void visitor. -/
def compiler : ABI
  | 40 => some (.record .structureType 16 [
      ⟨some "kind", 41, 0, 3, true⟩,
      ⟨some "flags", 41, 3, 5, true⟩,
      ⟨some "next", 42, 64, 64, false⟩])
  | 41 => some (.base .unsigned 4)
  | 42 => some (.pointer 8 (some 40))
  | 43 => some (.subroutine ⟨none, [42, 41], false⟩)
  | _ => none

def key (i : Nat) : Nat := 40 + i

theorem node_ok : (debugNode 8).validate 0 key compiler 40 = .ok () := by decide +kernel

example : (Graph.ofTypes (debugNode 8).types).Valid := by decide +kernel
example : ¬(Graph.ofTypes #[.modified .const none 1, .modified .volatile none 0]).Valid :=
  by decide +kernel

example (path : List Nat) :
    follow compiler 40 path = (follow (debugNode 8).lookup 0 path).map key :=
  (Graph.validate_iff.mp node_ok).follow_eq path

example : follow compiler 40 [2, 0, 2, 0, 1] = some 41 := by decide +kernel

-- A plausible but wrong offset: separate from both bit fields and still in bounds.
example : (debugNode 4).Valid := by decide +kernel
example : (debugNode 4).validate 0 key compiler 40 = .error .mismatch := by decide +kernel
example : (debugNode 9).validate 0 key compiler 40 = .error .invalidGraph := by decide +kernel
example : (debugNode 0).validate 0 key compiler 40 = .error .invalidGraph := by decide +kernel
example : (debugNode 8).validate 0 key (fun _ => none) 40 = .error .missingABI := by decide +kernel
example : (debugNode 8).validate 0 key compiler 43 = .error .wrongRoot := by decide +kernel
example : (debugNode 8).validate 4 key compiler 44 = .error .missingRoot := by decide +kernel

def swapped : ABI
  | 43 => some (.subroutine ⟨none, [41, 42], false⟩)
  | i => compiler i

example : (debugNode 8).validate 3 key swapped 43 = .error .mismatch := by decide +kernel

-- Two encodings of the same fields. GCC 14 emits the legacy form with -gdwarf-4.
example : (Legacy.mk 0 4 29 3).start? .low = some 0 := by decide
example : (Legacy.mk 0 4 24 5).start? .low = some 3 := by decide
example : (Legacy.mk 4 2 3 5).start? .high = some 35 := by decide
example : (Legacy.mk 4 2 3 5).start? .low = some 40 := by decide
example : (Legacy.mk 0 4 30 3).start? .low = none := by decide

def valid (types : Array Shape) : Bool := decide (Graph.Valid { types })

example : valid #[.pointer 8 (some 1)] = false := by decide +kernel
example : valid #[.modified .typedef (some 4) 0] = false := by decide +kernel
example : valid #[.declaration .structureType, .arrayType 4 1 0] = false := by decide +kernel
example : valid #[.declaration .structureType, .pointer 8 (some 0)] = true := by decide +kernel
example : valid #[.base .unsigned 4, .enumeration 4 0 [("one", 1)],
    .modified .const (some 4) 1, .arrayType 12 3 2] = true := by decide +kernel
example : valid #[.base .unsigned 4, .arrayType 11 3 0] = false := by decide +kernel
example : valid #[.base .unsigned 4, .record .unionType 4 [
    ⟨some "x", 0, 0, 32, false⟩, ⟨some "y", 0, 0, 32, false⟩]] = true := by decide +kernel

-- Select flags in the second element of a typedef for a two-node array.
def batch : Graph := Graph.ofTypes <|
  (debugNode 8).types ++ #[.arrayType 32 2 0, .modified .typedef (some 32) 4]

def batchIR : ABI
  | 44 => some (.arrayType 32 2 40)
  | 45 => some (.modified .typedef (some 32) 44)
  | i => compiler i

theorem batch_ok : batch.validate 5 key batchIR 45 = .ok () := by decide +kernel

example (path : List Selector) :
    project? batchIR 45 path = (project? batch.lookup 5 path).map (Span.rename key) :=
  (Graph.validate_iff.mp batch_ok).project_eq path

example : project? batch.lookup 5 [.unmodify, .element 1, .field 1] =
    some ⟨1, 131, 5, true⟩ := by decide +kernel
example : project? batch.lookup 5 [.unmodify, .element 2] = none := by decide +kernel
example : project? batch.lookup 0 [.field 2, .field 0] = none := by decide +kernel
example : project? batch.lookup 3 [] = none := by decide +kernel

-- Even a bare query refuses to return a span for a dangling member type.
example : project? (Graph.ofTypes #[.record .structureType 4 [
    ⟨none, 5, 0, 32, false⟩]]).lookup 0 [.field 0] = none := by decide +kernel

-- The independent probe's observed attributes, after resolving names and type IDs.
def attrs4 : List MemberAttrs := [
  { name := some "kind", typeId := 1, dataMemberLocation := some 0, byteSize := some 4,
    bitOffset := some 29, bitSize := some 3 },
  { name := some "flags", typeId := 1, dataMemberLocation := some 0, byteSize := some 4,
    bitOffset := some 24, bitSize := some 5 },
  { name := some "next", typeId := 2, dataMemberLocation := some 8 }]

def attrs5 : List MemberAttrs := [
  { name := some "kind", typeId := 1, dataBitOffset := some 0, bitSize := some 3 },
  { name := some "flags", typeId := 1, dataBitOffset := some 3, bitSize := some 5 },
  { name := some "next", typeId := 2, dataMemberLocation := some 8 }]

def layout (v : Nat) (members : List MemberAttrs) : Option Shape := do
  let ms ← members.mapM fun a => do
    let n ← (debugNode 8).bytes a.typeId
    a.normalize? v .low 16 n
  return .record .structureType 16 ms

example : layout 4 attrs4 = (debugNode 8).lookup 0 := by decide +kernel
example : layout 4 attrs5 = (debugNode 8).lookup 0 := by decide +kernel
example : layout 5 attrs5 = (debugNode 8).lookup 0 := by decide +kernel
example : layout 5 attrs4 = none := by decide +kernel
example : layout 3 attrs5 = none := by decide +kernel
example : layout 5 [
  { name := none, typeId := 1, dataMemberLocation := some 0,
    dataBitOffset := some 0 }] = none := by decide +kernel
example : layout 4 [{ name := none, typeId := 1, bitOffset := some 0 }] = none := by decide +kernel

/-- Run the same checks as an ordinary consumer of the API. -/
public def main : IO Unit := do
  match batch.validate 5 key batchIR 45 with
  | .error e => throw (IO.userError (reprStr e))
  | .ok () =>
    let some selected := project? batch.lookup 5 [.unmodify, .element 1, .field 1]
      | throw (IO.userError "missing flags")
    IO.println s!"nodes[1].flags starts at bit {selected.start} and occupies {selected.width} bits"
  match (debugNode 4).validate 0 key compiler 40 with
  | .error .mismatch => IO.println "Rejected the in-bounds pointer at byte 4"
  | _ => throw (IO.userError "expected a layout mismatch")
