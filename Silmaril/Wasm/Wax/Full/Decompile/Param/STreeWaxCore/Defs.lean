module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.PreLayout.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.STreeWaxRender.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.RoundTrip.Defs
public import Silmaril.Wasm.Wax.Full.Relocate.Thms

@[expose] public section

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The production lowering equation needed at the source boundary. Successful lowering must
give the same result at every choice of locations in the canonical two-parameter `i32` shell. -/
def Task.lowerSTree (e : STree) : Prop :=
  ∀ p, SameUpToLoc p (boundModuleAst .i32 [e.wax]) →
    Lower.lowerModule p = .ok (oneFuncLowered .i32 (stTcode e))

end Silmaril.Wasm.Wax.Full.Decompile.Param
