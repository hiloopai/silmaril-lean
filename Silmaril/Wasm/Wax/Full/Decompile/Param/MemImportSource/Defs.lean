module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportParse.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportSource

/-- Independent canonical spelling, including both line endings. -/
def text (md nm : List UInt8) (x : String) (a : AddrType) (lo : UInt64)
    (hi : Option UInt64) : String :=
  "import " ++ Render.stringLit md ++ " #[import = " ++ Render.stringLit nm ++ "]\n" ++
    MemPlain.memText x a lo hi

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemImportSource
