module

public import Silmaril.Wasm.Tools.Dwarf.Location.Defs

/-! # Lossless conversion of resolved Wasm addr2line ranges -/

public section

namespace Silmaril.Wasm.Tools.Dwarf

theorem Range.ofSpan_toSpan (r : Range) : ofSpan r.toSpan = r := rfl

theorem Range.toSpan_ofSpan (s : Silmaril.Dwarf.Location.Span) :
    (ofSpan s).toSpan = s := rfl

theorem Range.toSpan_contains (r : Range) (pc : Nat) :
    r.toSpan.Contains pc ↔ r.begin ≤ pc ∧ pc < r.stop := Iff.rfl

end Silmaril.Wasm.Tools.Dwarf
