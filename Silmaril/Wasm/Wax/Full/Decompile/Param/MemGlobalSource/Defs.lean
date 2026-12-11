module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal.Defs

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal

/-- Core forgets symbolic names. Decompilation numbers the plain memories in order,
then emits `g_0` with the only export attribute and an unascribed initializer. -/
def ast (rs : List Row) (b : BitVec 32) (n : String) : Module Loc :=
  ((rs.map Prod.snd).zipIdx.map fun (mt, i) => Convert.memField {} i mt) ++
    [Convert.L (.global (Convert.ident (Convert.globalName 0)) false (some .i32)
      (Convert.unascribe (Convert.intLit .i32 b)) [Convert.stringAttr "export" n])]

end Silmaril.Wasm.Wax.Full.Decompile.Param.MemGlobal
