module

public import Silmaril.Dwarf.Frame.Eh.Defs
public import Silmaril.Dwarf.Frame.Encoding.Thms
import Silmaril.Proofs.Dwarf.Frame.Eh

/-! # File bytes, signed pointers and the linked ELF unwind catalog -/

public section
namespace Silmaril.Dwarf.Frame.Eh

theorem relative_iff (base raw target : Nat) :
    relative base raw = some target ↔ Relative base raw target :=
  Silmaril.Proofs.Dwarf.Frame.Eh.relative_iff base raw target

/-- Successful decoding accounts for all records in order, through the
end of the file slice, with independent CFI encodings and unique links. -/
theorem decode_sound {src : Source} {s : DebugFrame} (h : decode src = .ok s) :
    src.Describes s :=
  Silmaril.Proofs.Dwarf.Frame.Eh.decode_sound h

end Silmaril.Dwarf.Frame.Eh
