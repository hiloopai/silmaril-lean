module

public import Silmaril.Wasm.Tools.Dwarf.Line.Checked.Defs
public import Silmaril.Dwarf.Line.Thms

/-! # Contract for checked Wasm line-section selection -/

public section

namespace Silmaril.Wasm.Tools.Dwarf
open Silmaril.Dwarf

/-- Successful selection has a complete derivation in the supplied section. -/
theorem StrSecs.lineContext_iff (s : StrSecs) (bs : ByteArray) (size : Nat)
    (dir : Line.Path) (off : Nat) (t : Line.Table) :
    Line.decodeAt (s.lineContext bs size dir) off = .ok t ↔
      ∃ c rest, bs = c.data ∧ c.pos = off ∧ c.limit = c.data.size ∧ off < c.data.size ∧
        Line.Encodes (s.lineContext bs size dir) c t rest := by
  rw [Line.decodeAt_iff]
  simp [lineContext]

end Silmaril.Wasm.Tools.Dwarf
