module

import Silmaril.Dwarf.Bindings.Slice.Thms
meta import Silmaril.Dwarf.Bindings.Slice.Defs

namespace Silmaril.Dwarf.Bindings.Slice.Examples

deriving instance DecidableEq for Except

-- Two concrete parameters share an abstract parameter. A second subprogram
-- has a different abstract parameter with the same tag and name.
private def sections (ref : UInt8) : Info.Sections
  | .info => some ⟨#[36, 0, 0, 0, 5, 0, 1, 1, 0, 0, 0, 0,
      1, 2, 40, 10, 3, 29, 40, 2, 4, 30, 4, ref, 5, 6, 42, 0, 0,
      7, 8, 120, 0, 0, 7, 8, 120, 0, 0, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0, 0,
      2, 0x2e, 1, 0x11, 1, 0x12, 0x0b, 0, 0,
      3, 0x1d, 1, 0x31, 0x11, 0x11, 1, 0x12, 0x0b, 0, 0,
      4, 5, 0, 0x31, 0x11, 0, 0, 5, 0x34, 0, 0x3c, 0x19, 0, 0,
      6, 0x48, 0, 0x7d, 1, 0, 0, 7, 0x2e, 1, 0, 0, 8, 5, 0, 3, 8, 0, 0, 0]⟩
  | _ => none

private def die (n : Nat) : DieId := ⟨0, n⟩

private def catalog (ref : UInt8) : Result Info.Catalog := do
  let units ← (Info.decode .standard .little (sections ref) 0 .info).mapError Projection.problem
  return { units }

private def inventory (ref : UInt8) : Result (List (List DieId)) := do
  let cat ← catalog ref
  let pin ← Projection.target cat (die 13)
  let rows ← collect cat .standard {} pin
  return [rows.ids .definition, rows.ids .declaration, rows.ids .call]

#guard inventory 30 = .ok [[die 20, die 22], [die 24], [die 25]]
#guard inventory 35 = .error .conflict
#guard inventory 31 = .error .unavailable

private def search (key : Key) : Result DieId := do
  let cat ← catalog 30
  let pin ← Projection.target cat (die 13)
  return (← findLocal cat .standard {} pin 41 key).entity.die

#guard search (.source (die 30)) = .error .ambiguous
#guard search (.instanceId (die 22)) = .ok (die 22)

private def stale : Result (List Info.Die) := do
  let pin ← Projection.target (← catalog 30) (die 13)
  Graph.subtree (← catalog 35) .standard pin

#guard stale = .error .conflict

-- Completeness entails that a specific descendant cannot disappear during projection.
example {cat : Info.Catalog} {p : Info.Profile} {tables : LocalTables}
    {pin : Info.Target} {id : DieId} {rows : Rows}
    (ok : collect cat p tables pin = .ok rows) (h : Graph.Candidate pin .definition id) :
    ∃ b ∈ rows.locals, b.entity.die = id :=
  List.mem_map.mp (((collect_complete ok).candidates .definition).2 id |>.mpr h)

end Silmaril.Dwarf.Bindings.Slice.Examples
