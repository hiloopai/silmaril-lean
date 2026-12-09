module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemPlain.Defs
public import Silmaril.Wasm.Wax.Full.Render.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly

/-- One plain memory at index zero. All other sections, including exports, are empty. -/
def core (md nm : String) (mt : Wasm.MemoryType) : Wasm.Module :=
  { imports := [⟨md, nm, .memory mt⟩] }

/-- Independent source locations; the decompiler uses the default throughout. -/
structure Spans where
  field : Loc := Loc.dummy
  host : Loc := Loc.dummy
  decl : Loc := Loc.dummy
  id : Loc := Loc.dummy
  attr : Loc := Loc.dummy
  value : Loc := Loc.dummy

def ast (md nm : String) (mt : Wasm.MemoryType) (s : Spans) : Module Loc :=
  let attr : Attribute := ⟨"import", some (.ofDesc (.string none nm.toUTF8.toList) s.value),
    none, s.attr⟩
  let d : ImportDecl := ⟨⟨Convert.memName 0, s.id⟩, .memory (MemPlain.waxAddr mt.address)
    (some (UInt64.ofNat mt.limits.min.val, mt.limits.max.map fun x => UInt64.ofNat x.val))
    none false, [attr]⟩
  [⟨.import_ ⟨md.toUTF8.toList, s.host⟩ ⟨d, s.decl⟩, s.field⟩]

/-- Canonical Wax, with the external name separate from the generated memory identifier. -/
def text (md nm : String) (mt : Wasm.MemoryType) : String :=
  "import " ++ Render.stringLit md.toUTF8.toList ++ " #[import = " ++
    Render.stringLit nm.toUTF8.toList ++ "]\n" ++
    MemPlain.memText "m_0" (MemPlain.waxAddr mt.address) (UInt64.ofNat mt.limits.min.val)
      (mt.limits.max.map fun x => UInt64.ofNat x.val)

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportOnly
