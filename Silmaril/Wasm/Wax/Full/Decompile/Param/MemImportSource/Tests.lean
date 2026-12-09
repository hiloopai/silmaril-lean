module

import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportSource.Thms
import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Thms

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportSource

/-- No lexical or validity premises for the generated name. Spell out the erased AST
independently, including the host, keyword attribute, and all six locations. -/
example (md nm : String) (a : AddrType) (lo : UInt64) (hi : Option UInt64) :
    ∃ p, parseString (text md.toUTF8.toList nm.toUTF8.toList "m_0" a lo hi) = .ok p ∧
      relocModule Loc.dummy p = [⟨.import_ ⟨md.toUTF8.toList, .dummy⟩
        ⟨⟨⟨Convert.memName 0, .dummy⟩, .memory a (some (lo, hi)) none false,
          [⟨"import", some (.ofDesc (.string none nm.toUTF8.toList) .dummy), none, .dummy⟩]⟩,
          .dummy⟩, .dummy⟩] := by
  rw [MemPlain.memName_zero]
  exact parseString_memImport md.toUTF8.toList nm.toUTF8.toList "m_0" a lo hi (by decide)

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportSource
