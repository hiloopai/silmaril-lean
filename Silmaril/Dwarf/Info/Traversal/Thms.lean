module

public import Silmaril.Dwarf.Info.Traversal.Defs
import Silmaril.Proofs.Dwarf.Info.Traversal.Scan
import Silmaril.Proofs.Dwarf.Info.Traversal.Section

/-! # Whole-section boundary contracts -/

public section
namespace Silmaril.Dwarf.Info.Traversal

variable {p : Profile} {data : ByteArray} {ts : List Table}
variable {e : Wire.Endian} {sections : Sections} {obj : Nat} {space : Space} {idx : Index}

/-- Includes unused tables and both levels of terminator. -/
theorem scan_sound (ok : scan p data = .ok ts) : Run (.ofBytes data) ts :=
  Proofs.Dwarf.Info.Traversal.scan_sound ok

theorem run_tiling (a : Run (.ofBytes data) ts) :
    Tables.Tiling 0 data.size (ts.map Table.extent) :=
  Proofs.Dwarf.Info.Traversal.run_tiling a

/-- No alternative segmentation of the same section satisfies the grammar. -/
theorem run_unique {other : List Table} (a : Run (.ofBytes data) ts)
    (b : Run (.ofBytes data) other) : ts = other :=
  Proofs.Dwarf.Info.Traversal.run_unique a b

/-- Neither the start positions nor a list of expected targets are inputs. -/
theorem decode_complete (ok : decode p e sections obj space = .ok idx) :
    Complete p e sections obj space idx :=
  Proofs.Dwarf.Info.Traversal.decode_complete ok

end Silmaril.Dwarf.Info.Traversal
