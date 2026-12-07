module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.GlobalConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.ConstWitness.Defs

@[expose] public section

/-! # The immutable `i32` global-read template with explicit locations

`gConstAstAt b ls gl` is `gConstAst b` (#8919) with an independent location at every source
node. It reuses the constant template's `ConstLocs` (eleven slots) and `intLitAt` unchanged.
* The type line and the function header use `ConstLocs`.
* `lo/lop/li` hold the global **initializer** literal.
* `GReadLocs` adds four slots: the global field, its name `g_0`, and the body expression `g_0`
  with its identifier.

`gConstAstAt b .dummy .dummy` is `gConstAst b` (`GlobalConstLocated.Thms`). -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The locations of the global-specific nodes. -/
structure GReadLocs where
  /-- The `const` global field. -/
  gField : Loc
  /-- The name `g_0` there. -/
  gId : Loc
  /-- The body expression `g_0`. -/
  getE : Loc
  /-- The identifier `g_0` inside it. -/
  getId : Loc

/-- Every global-specific location at `Loc.dummy`. -/
def GReadLocs.dummy : GReadLocs := ⟨Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy⟩

/-- `gConstAst b` with the locations `ls` and `gl`. -/
def gConstAstAt (b : BitVec 32) (ls : ConstLocs) (gl : GReadLocs) : Module Loc :=
  [⟨.type_ [⟨(⟨"t_0", ls.tyId⟩, (⟨.func ⟨[], [.i32]⟩, none, true, none, none⟩ : SubType)),
      ls.tyEntry⟩], ls.tyField⟩,
   ⟨.global ⟨"g_0", gl.gId⟩ false (some .i32) (intLitAt b ls.lo ls.lop ls.li) [], gl.gField⟩,
   ⟨.func ⟨"f_0", ls.fnId⟩ (some ⟨"t_0", ls.fnTy⟩) (some ⟨[], [.i32]⟩)
      (none, [.mk (.get ⟨"g_0", gl.getId⟩) gl.getE {}]) [exportRunAt ls.attrVal ls.attrSpan],
      ls.fnField⟩]

end Silmaril.Wasm.Wax.Full.Decompile.Param
