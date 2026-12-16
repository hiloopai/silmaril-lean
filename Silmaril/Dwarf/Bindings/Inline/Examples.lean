module

import Silmaril.Dwarf.Bindings.Inline.Thms
meta import Silmaril.Dwarf.Bindings.Inline.Defs

namespace Silmaril.Dwarf.Bindings.Inline.Examples

deriving instance DecidableEq for Except

-- Two inline boundaries followed by one unlinked lexical block.
-- Two concrete objects refer to one abstract object with no storage.
private def input : Info.Sections
  | .info => some ⟨#[38, 0, 0, 0, 5, 0, 1, 1, 0, 0, 0, 0,
      1, 2, 40, 6, 3, 35, 40, 5, 3, 36, 40, 3, 4, 40, 3,
      5, 38, 5, 38, 0, 0, 0, 0, 6, 7, 8, 9, 0, 0, 0]⟩
  | .abbrev => some ⟨#[
      1, 0x11, 1, 0, 0, 2, 0x2e, 1, 0x11, 1, 0x12, 0x0b, 0, 0,
      3, 0x1d, 1, 0x31, 0x11, 0x11, 1, 0x12, 0x0b, 0, 0,
      4, 0x0b, 1, 0x11, 1, 0x12, 0x0b, 0, 0,
      5, 0x34, 0, 0x31, 0x11, 0, 0, 6, 0x2e, 0, 0, 0, 7, 0x2e, 1, 0, 0,
      8, 0x0b, 1, 0, 0, 9, 0x34, 0, 0, 0, 0]⟩
  | _ => none

private def idAt (pos : Nat) : DieId := ⟨0, pos⟩
private def cu : Info.UnitId := ⟨0, .info, 0⟩

private def evidence (allow : Bool) (sourceCU : Info.UnitId) (hi : Nat) : Evidence :=
  fun id => match id.offset with
    | 13 => .ok ⟨cu, none, cu, idAt 13, [⟨40, 46⟩], false⟩
    | 16 => .ok ⟨cu, some (idAt 13), cu, idAt 35, [⟨40, 45⟩], false⟩
    | 20 => .ok ⟨cu, some (idAt 16), cu, idAt 36, [⟨40, 43⟩], false⟩
    | 24 => .ok ⟨cu, some (idAt 20), sourceCU, idAt 37, [⟨40, hi⟩], allow⟩
    | _ => .error .unavailable

private def query (map : Evidence) (pc : Nat) (key : Key) : Result (List DieId) := do
  let units ← (Info.decode .standard .little input 0 .info).mapError Projection.problem
  let cat : Info.Catalog := { units }
  let pin ← Projection.target cat (idAt 13)
  let b ← lookup (collect cat .standard {} pin map) pc key
  return b.owner.frames.map Entity.source

private def specific : Key := .instanceId (idAt 27)
private def valid := evidence true cu 43

#guard query valid 42 specific = .ok [idAt 36, idAt 35, idAt 13]
#guard query valid 43 specific = .error .absent
#guard query valid 42 (.source (idAt 38)) = .error .ambiguous
#guard query (evidence false cu 43) 42 specific = .error .incomplete
#guard query (evidence true ⟨0, .info, 60⟩ 43) 42 specific = .error .conflict
#guard query (evidence true cu 44) 42 specific = .error .mismatch

example {cat : Info.Catalog} {e : Evidence} {s : Scope} {a : Info.Target}
    (ok : align cat e s = .ok a) (pc : Nat) : s.Active pc ↔ Live e s pc :=
  active_iff (align_sound ok) pc

end Silmaril.Dwarf.Bindings.Inline.Examples
