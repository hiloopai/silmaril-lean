module

public import Silmaril.Wasm.Wax.Full.Decompile.Param.BoundBodyParse.Defs
public import Silmaril.Wasm.Wax.Full.Decompile.Param.LowerDriverConst.Defs

@[expose] public section

/-! # The two-parameter `run` module at explicit locations

`boundModuleAstAt t ls ws` is `boundModuleAst t ws` (the shell shared by the operator-tree,
parameter-write and declared-local subprofiles) with every location of the shell given by
`ls : BoundLocs`, and an arbitrary body `ws`. `BoundLocs.dummy` gives back `boundModuleAst`.
`boundSigAt t ls` is its located signature. This follows `constAstAt` (`LowerDriverConst`), and
reuses its `exportRunAt` attribute. -/

namespace Silmaril.Wasm.Wax.Full.Decompile.Param

open Silmaril.Wasm.Wax.Full

/-- The locations of the shell of `boundModuleAst`. -/
structure BoundLocs where
  /-- The `type` field. -/
  tyField : Loc
  /-- The type definition inside it. -/
  tyEntry : Loc
  /-- The name `t_0` there. -/
  tyId : Loc
  /-- The type's first parameter. -/
  tyP0 : Loc
  /-- The type's second parameter. -/
  tyP1 : Loc
  /-- The `fn` field. -/
  fnField : Loc
  /-- The name `f_0`. -/
  fnId : Loc
  /-- The type use `t_0` of `f_0`. -/
  fnTy : Loc
  /-- The signature's first parameter. -/
  sgP0 : Loc
  /-- The signature's second parameter. -/
  sgP1 : Loc
  /-- The name `x_0`. -/
  x0 : Loc
  /-- The name `x_1`. -/
  x1 : Loc
  /-- The value `"run"` of the `export` attribute. -/
  attrVal : Loc
  /-- The `export` attribute. -/
  attrSpan : Loc

/-- Every location `Loc.dummy`, as in `boundModuleAst`. -/
def BoundLocs.dummy : BoundLocs :=
  ⟨Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy,
    Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy, Loc.dummy⟩

/-- The located signature `(x_0: T, x_1: T) -> T`. -/
def boundSigAt (t : Silmaril.Wasm.IntType) (ls : BoundLocs) : FuncType :=
  let vt := Convert.numType (.int t)
  ⟨[⟨(some ⟨Convert.localName 0, ls.x0⟩, vt), ls.sgP0⟩,
    ⟨(some ⟨Convert.localName 1, ls.x1⟩, vt), ls.sgP1⟩], [vt]⟩

/-- The two-parameter `run` module with shell locations `ls` and body `ws`. -/
def boundModuleAstAt (t : Silmaril.Wasm.IntType) (ls : BoundLocs) (ws : List (Instr Loc)) :
    Module Loc :=
  let vt := Convert.numType (.int t)
  [⟨.type_ [⟨(⟨Convert.typeName 0, ls.tyId⟩,
      (⟨.func ⟨[⟨(none, vt), ls.tyP0⟩, ⟨(none, vt), ls.tyP1⟩], [vt]⟩, none, true, none, none⟩ :
        SubType)), ls.tyEntry⟩], ls.tyField⟩,
   ⟨.func ⟨Convert.funcName 0, ls.fnId⟩ (some ⟨Convert.typeName 0, ls.fnTy⟩)
      (some (boundSigAt t ls)) (none, ws) [exportRunAt ls.attrVal ls.attrSpan], ls.fnField⟩]

end Silmaril.Wasm.Wax.Full.Decompile.Param
