module

public import Silmaril.Dwarf.Info.Framing.Defs
import Silmaril.Proofs.Dwarf.Info.Framing.Path
import Silmaril.Proofs.Dwarf.Info.Framing.Bridge

/-! # Checked prefixes in the original section coordinates -/

public section
namespace Silmaril.Dwarf.Info.Framing

variable {s : Session} {st last : State} {xs : List Mark} {n g : Nat}
variable {p : Profile} {e : Wire.Endian} {sec : Sections} {obj : Nat} {sp : Space}

theorem start_sound (ok : start p e sec obj sp = .ok s) :
    s.endian = e ∧ s.objectId = obj ∧ s.space = sp ∧ sec sp.sectionId = some s.data ∧
      ∃ abbr, sec .abbrev = some abbr ∧ Traversal.Run (.ofBytes abbr) s.tables :=
  Proofs.Dwarf.Info.Framing.start_sound ok

/-- Exhaustion of the record budget alone says nothing about the suffix. -/
theorem chunk_path (ok : s.chunk st n g = .ok (xs, last)) :
    Path s st xs last ∧ xs.length ≤ n ∧ (xs.length = n ∨ s.finished last ∨ g < last.pos) :=
  Proofs.Dwarf.Info.Framing.chunk_path ok

theorem prefix_path (h : Reached s st) : ∃ xs, Path s initial xs st :=
  Proofs.Dwarf.Info.Framing.prefix_path h

theorem tiling (h : Path s st xs last) : Tables.Tiling st.pos last.pos (xs.map Mark.extent) :=
  Proofs.Dwarf.Info.Framing.tiling h

/-- Splitting a record budget at any restart point preserves the marks,
the final state and errors. Both segments use the same stopping goal. -/
theorem chunk_add (s : Session) (st : State) (n k g : Nat) :
    s.chunk st (n + k) g = (s.chunk st n g).bind fun (xs, mid) =>
      (s.chunk mid k g).map fun (ys, last) => (xs ++ ys, last) :=
  Proofs.Dwarf.Info.Framing.chunk_add s st n k g

theorem scan_path (ok : s.scan = .ok (xs, last)) : Path s initial xs last ∧ s.finished last :=
  Proofs.Dwarf.Info.Framing.scan_path ok

/-- Every successful strict traversal can be framed. No second success
premise is needed, including for DWARF 4 partial units. -/
theorem strict_scan {idx : Traversal.Index} (ok : Traversal.decode p e sec obj sp = .ok idx) :
    ∃ s, start p e sec obj sp = .ok s ∧
      s.scan = .ok (idx.records.map project, ⟨s.data.size, none⟩) :=
  Proofs.Dwarf.Info.Framing.strict_scan ok

theorem lookup_map (idx : Traversal.Index) (n : Nat) :
    atStart (idx.records.map project) n = (idx.atStart n).map project :=
  Proofs.Dwarf.Info.Framing.lookup_map idx n

end Silmaril.Dwarf.Info.Framing
