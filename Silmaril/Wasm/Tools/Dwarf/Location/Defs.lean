module

public import Silmaril.Wasm.Tools.Dwarf.Info.Defs
public import Silmaril.Dwarf.Location.Lists.Defs

/-! # Share resolved addresses without changing the Wasm addr2line reader -/

@[expose] public section

namespace Silmaril.Wasm.Tools.Dwarf

def Range.toSpan (r : Range) : Silmaril.Dwarf.Location.Span := ⟨r.begin, r.stop⟩

def Range.ofSpan (s : Silmaril.Dwarf.Location.Span) : Range := ⟨s.lo, s.hi⟩

end Silmaril.Wasm.Tools.Dwarf
