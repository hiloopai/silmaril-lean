module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportParse

/-- The attribute name is a keyword, not an identifier. -/
def attrToks (nm : List UInt8) : List Token :=
  [.sharp, .lbracket, .import_, .equal, .string nm, .rbracket]

def importAttr (nm : List UInt8) (value span : Loc) : Attribute :=
  ⟨"import", some (.ofDesc (.string none nm) value), none, span⟩

def memImportSeg (md nm : List UInt8) (x : String) (a : AddrType) (lo : UInt64)
    (hi : Option UInt64) : FieldSeqParse.FieldSeg :=
  let d : ImportDecl := ⟨⟨x, .dummy⟩, .memory a (some (lo, hi)) none false,
    [importAttr nm .dummy .dummy]⟩
  ⟨.import_ :: .string md :: (attrToks nm ++ MemPlain.memToks x a lo hi), 6,
    ⟨.import_ ⟨md, .dummy⟩ ⟨d, .dummy⟩, .dummy⟩⟩

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportParse
