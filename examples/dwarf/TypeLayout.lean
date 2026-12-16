module

import Silmaril.Dwarf.Types.Entries.Thms
meta import Silmaril.Dwarf.Types.Entries.Layout.Defs

/-! Validate debug layouts against facts measured by the separately compiled C++ probe. -/

open Silmaril.Dwarf Silmaril.Dwarf.Types Silmaril.Dwarf.Types.Entries.Layout

private def sections (dir : System.FilePath) : IO Info.Sections := do
  let mut files := []
  for k in [Wire.Section.info, .abbrev, .str, .strOffsets] do
    let file := dir / k.name
    if ← file.pathExists then files := (k, ← IO.FS.readBinFile file) :: files
  return fun k => files.lookup k

-- No DIE or proposed graph is available here. Names, order and roles come from the
-- C++ declarations. The executable supplies sizes, alignments and offsets.
private def compiler (facts : List Nat) : Option (Compiler × Nat × Nat) := do
  let [u, au, idx, ai, a, aa, b, ab, arr, ar, recSize, align,
       ba, bb, first, second, z, az, values, last, x, wx, y, wy] := facts | none
  let word := fun name off => Member.mk (some name) 10 (8 * off) (8 * u) false
  let field := fun n => Requirement.mk .field .publicAccess (some n)
  let bit : Requirement := ⟨.field, .publicAccess, none⟩
  let shapes : ABI
    | 10 => some (.base .unsigned u)
    | 11 => some (.base .unsigned idx)
    | 12 => some (.record .structureType a [word "first" first])
    | 13 => some (.record .structureType b [word "second" second])
    | 14 => some (.arrayType arr 3 10)
    | 15 => some (.record .structureType recSize [
        ⟨none, 12, 8 * ba, 8 * a, false⟩, ⟨none, 13, 8 * bb, 8 * b, false⟩,
        ⟨some "x", 10, x, wx, true⟩, ⟨some "y", 10, y, wy, true⟩,
        word "z" z, ⟨some "values", 14, 8 * values, 8 * arr, false⟩])
    | _ => none
  let requirements : Nat → Option (Nat × List Requirement)
    | 10 => some (au, [])
    | 11 => some (ai, [])
    | 12 => some (aa, [field au])
    | 13 => some (ab, [field au])
    | 14 => some (ar, [])
    | 15 => some (align, [⟨.base, .publicAccess, some aa⟩, ⟨.base, .protectedAccess, some ab⟩,
        bit, bit, field az, field ar])
    | _ => none
  return (⟨shapes, requirements⟩, bb + second, last)

private def typeRef (d : Info.Target) : Option Info.Reference :=
  (d.die.attribute 0x49).bind Info.Attribute.reference?

private def select (s : Info.Sections) (v : Nat) :
    Except String (Entries.Context × Info.UnitId × Info.Reference) := do
  let us ← (Info.decode .standard .little s 0 .info).mapError reprStr
  let cat : Info.Catalog := { units := us }
  let c := context ⟨cat, fun _ => s, .little⟩ #[] .low
  let all := us.flatMap fun u => u.entries.map fun d => Info.Target.mk u d
  let [obj] := all.filter fun d => d.die.tag == 0x34 &&
      (d.die.attribute 0x03).bind (c.name? d) == some "object"
    | throw "missing or ambiguous object"
  unless Entries.version obj == v do throw "wrong DWARF edition"
  let some ref := typeRef obj | throw "missing object type"
  let resolve := fun d : Info.Target => do
    let some r := typeRef d | throw "missing reference"
    (cat.resolve d.owner.header.id r).mapError reprStr
  let derived ← resolve obj
  let [a, b, x, _, _, vs] := Entries.children derived | throw "unexpected record children"
  let arr ← resolve vs
  let [r] := Entries.children arr | throw "unexpected array children"
  let ids := #[← resolve x, ← resolve r, ← resolve a, ← resolve b, arr, derived]
  return ({ c with targets := ids }, obj.owner.header.id, ref)

private def check (s : Info.Sections) (v : Nat) (aligned : Bool) (facts : List Nat) :
    Except String String := do
  let some (ir, second, last) := compiler facts | throw "incomplete compiler probe"
  let (c, src, ref) ← select s v
  let key := (10 + ·)
  let result := verify c src ref key ir 15
  if aligned && v == 4 then
    let .error .wrongRequirements := result | throw "missing over-alignment was not detected"
    return "rejected unreported over-alignment"
  let (root, t) ← result.mapError reprStr
  let some n := t.nodes[root]? | throw "missing root"
  let some z := n.slots[4]? | throw "missing z"
  unless n.alignment == (if aligned then .declared 16 else .inferred 4) &&
      z.alignment == some (if aligned then .declared 8 else .inferred 4) do
    throw "incorrect provenance"
  for (path, off) in [([Selector.field 1, .field 0], second), ([.field 5, .element 2], last)] do
    unless project? t.graph.lookup root path == some ⟨0, 8 * off, 32, false⟩ do
      throw "projection disagrees with measured address"
  let .error .missingRequirements := t.compare root key { ir with requirements := fun _ => none } 15
    | throw "accepted missing compiler requirements"
  let wrong := fun i => (ir.requirements i).map fun (a, rs) =>
    (a, rs.map fun r => { r with role := Role.field })
  let .error .wrongRequirements := t.compare root key { ir with requirements := wrong } 15
    | throw "accepted a base as an ordinary member"
  return "verified both bases, bit fields, array and alignment"

public def main (args : List String) : IO Unit := do
  let [dir, ver, mode] := args | throw (IO.userError "expected directory, version and mode")
  let some v := ver.toNat? | throw (IO.userError "invalid version")
  let lines ← IO.FS.lines (System.FilePath.mk dir / "abi")
  let some facts := lines.toList.mapM String.toNat? | throw (IO.userError "invalid probe output")
  match check (← sections dir) v (mode == "aligned") facts with
  | .error e => throw (IO.userError e)
  | .ok msg => IO.println s!"DWARF {v}, {mode}: {msg}"
